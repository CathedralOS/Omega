// Integration test suite for `omega packages` admission, lockfile review, and package boundary
// enforcement.
//
// Each submodule stages a small package or consumer-dependency graph into a temporary directory
// via `project` and runs `omega packages update` or `omega --check` offline against explicit
// targets. We verify that package review preserves public contract definitions and facts,
// enforces domain issuance and native-binding/service audits, isolates root custody, and
// refuses broken or unreviewed dependency updates without overwriting the existing `omega.lock`.

#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

mod freestanding;
mod package_contract_definition;
mod package_contract_facts;
mod package_contract_length;
mod package_domain_issuance;
mod package_native_bindings;
mod package_opaque_review;
mod package_provider_review;
mod package_root_isolation;
mod package_service_audits;
mod package_signature_retention;
mod package_torture_lock_audit;

#[test]
fn source_audit_explains_invalid_file_urls() {
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "packages",
            "audit",
            "--kind",
            "local",
            "file://host/package",
        ])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(64));
    assert_eq!(
        String::from_utf8(output.stderr).unwrap().trim(),
        "invalid package source request: expected an absolute file URL such as file:///path"
    );
}
