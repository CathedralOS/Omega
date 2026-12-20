#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use super::{project, reject_unranked_wait};
use std::{fs, path::Path};

#[test]
fn provider_observations_are_specific_to_one_invocation() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/synchronization/run/independent_scalar_samples");
    let read = |name: &str| fs::read_to_string(fixture.join(name)).unwrap();
    let scratch = project::stage(
        "independent-scalar-samples",
        &[
            ("supplier/main.omg", &read("supplier/main.omg")),
            ("supplier/build.omg", &read("supplier/build.omg")),
            ("application/build.omg", &read("application/build.omg")),
        ],
    );
    let root = scratch.path().join("application");
    let source = read("application/main.omg");
    let clamp = read("clamp.omg");
    for (case, program, run_poll) in [
        ("reuse", source.clone(), true),
        ("clamp two observations", clamp.clone(), true),
        (
            "select an unrelated observation",
            clamp.replace(
                "clamp(@signal, first, second, first)",
                "clamp(@signal, first, second, second)",
            ),
            false,
        ),
        (
            "retry after either branch",
            clamp.replace("sampled < expected", "sampled >= expected"),
            false,
        ),
        (
            "resample",
            source.replace("wait(@signal, first)", "wait(@signal, second)"),
            false,
        ),
        (
            "retry on itself",
            source.replace("sampled != expected", "sampled == expected"),
            false,
        ),
        ("resample across a backedge", read("backedge.omg"), false),
    ] {
        reject_unranked_wait(&root, &program);
        if !run_poll {
            continue;
        }
        project::write(&root, &[("main.omg", &program)]);
        let output = project::omega(
            &root,
            &[
                "build",
                "--target",
                "linux_x86_64",
                "--build-dir",
                "out",
                "build.omg",
            ],
        );
        let (accepted, diagnostic) = project::status(&output);
        assert!(accepted, "{case}: {diagnostic}");
        let installed = fs::read_to_string(root.join("out/omega-components.tsv")).unwrap();
        assert!(installed.contains(".so"), "{case}: {installed}");
        project::assert_native_returns(&root.join("out/omega-program"), case);
    }
}

#[test]
fn neither_old_nor_updated_words_rank_a_retry() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/synchronization/run/independent_scalar_samples");
    let read = |name: &str| fs::read_to_string(fixture.join(name)).unwrap();
    let supplier = read("supplier/main.omg");
    let scratch = project::stage(
        "independent-ordered-atomic-results",
        &[
            ("supplier/build.omg", &read("supplier/build.omg")),
            ("application/main.omg", &read("ordered.omg")),
            ("application/build.omg", &read("application/build.omg")),
        ],
    );
    let application = scratch.path().join("application");
    let provider = scratch.path().join("supplier");
    // The old value of the first observation is the entry input. The last
    // observation reads 3, and its update leaves 5 in the caller's word.
    for returned in ["first", "last"] {
        let body = supplier.replace(
            "let previous: u32 = source.word.swap(1, ReceivePublish);\n    previous",
            &format!("let first: u32 = source.word.load(Receive);\n    source.word.store(3, Publish);\n    let last: u32 = source.word.fetch_add(2, ReceivePublish);\n    {returned}"),
        );
        project::write(&provider, &[("main.omg", &body)]);
        reject_unranked_wait(&application, &read("ordered.omg"));
    }
}
