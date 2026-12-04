//! A request and its reply can use distinct atomic words or share one mailbox.
//! In the shared mailbox, publishing the reply destroys the pending request.
use super::project;
use std::{fs, path::Path};

#[test]
fn request_and_reply_require_the_request_before_the_blocking_handoff() {
    let fixtures =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/synchronization/run");
    let read = |file: &str| fs::read_to_string(fixtures.join(file)).unwrap();
    let provider = read("request_reply/responder.omg");
    let requester = read("request_reply/requester.omg");
    let release = "request.word.store(1, Publish);";
    let handoff = "|signals|::Respond::run(@request, @reply);";
    let late = requester.replace(
        &format!("{release}\n    {handoff}"),
        &format!("{handoff}\n    {release}"),
    );
    let shared = requester.replace("@reply", "@request");
    let reversed = provider.replace(
        "await_message(request, 1);\n        reply.word.store(2, Publish);",
        "reply.word.store(2, Publish);\n        await_message(request, 1);",
    );
    assert_ne!(reversed, provider);
    assert_ne!(late, requester);
    let target = target::TargetProfile::host().target_name();
    let supplier_build = read("independent_wait/supplier/build.omg");
    let app_build = read("independent_wait/application/build.omg")
        .replace("::Wait,", "::Respond,")
        .replace("::ObservedWait>", "::Answer>")
        .replace("linux_x86_64", target);

    for (case, caller, answer, deadlock) in [
        ("distinct words", &requester, &provider, false),
        ("request after handoff", &late, &provider, true),
        ("shared mailbox", &shared, &provider, false),
        ("reversed, distinct words", &requester, &reversed, false),
        ("reversed, shared mailbox", &shared, &reversed, true),
    ] {
        let scratch = project::stage(
            "request-reply",
            &[
                ("supplier/main.omg", answer),
                ("supplier/build.omg", &supplier_build),
                ("application/main.omg", caller),
                ("application/build.omg", &app_build),
            ],
        );
        let app = scratch.path().join("application");
        let psi = project::omega(
            &app,
            &[
                "run",
                "--target",
                target,
                "--psi-work-budget",
                "10000",
                "build.omg",
            ],
        );
        let build = project::omega(
            &app,
            &[
                "build",
                "--target",
                target,
                "--build-dir",
                "out",
                "build.omg",
            ],
        );
        for (engine, output) in [("Psi", &psi), ("native build", &build)] {
            let (ok, diagnostic) = project::status(output);
            assert_eq!(ok, !deadlock, "{case}, {engine}: {diagnostic}");
            if deadlock {
                assert!(
                    diagnostic.contains("synchronization deadlock"),
                    "{case}, {engine}: {diagnostic}"
                );
            }
        }
        if !deadlock {
            let executable = format!("omega-program{}", std::env::consts::EXE_SUFFIX);
            project::assert_native_returns(&app.join("out").join(executable), case);
        }
    }
}
