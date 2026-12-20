// Exercise separately compiled and fused providers through the CLI and
// native executables, including identity across package boundaries.

#[path = "../../support/project.rs"]
mod project;

mod deferred_readiness;
mod independent_atomic_store;
mod independent_compared_inputs;
mod independent_component;
mod independent_conditional_store;
mod independent_guard_factory;
mod independent_guard_order;
mod independent_guarded_word;
mod independent_returned_guard;
mod independent_scalar_results;
mod independent_scalar_samples;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod linear_component;
mod provider_export;
mod request_reply;

// A supplier may have made the first poll succeed. A terminating caller
// still needs a ranking for the retry edge, independently of that effect.
#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(target_os = "windows", target_arch = "aarch64"),
))]
fn reject_unranked_wait(application: &std::path::Path, source: &str) {
    let terminating = source
        .lines()
        .map(|line| {
            if line.starts_with("machine wait(") || line.starts_with("machine retry(") {
                line.replace(" terminates?", "")
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert_ne!(terminating, source.trim_end());
    project::write(application, &[("main.omg", &terminating)]);
    let (accepted, diagnostic) = project::status(&project::omega(
        application,
        &["--check", "--target", "linux_x86_64", "build.omg"],
    ));
    assert!(
        !accepted && diagnostic.contains("termination proof"),
        "{diagnostic}"
    );
}
