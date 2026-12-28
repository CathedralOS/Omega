// Verifies that `alpha_bootstrap` publishes identical raw tapes from source and trusted saved Psi while refusing untrusted Psi or unsupported arithmetic without installing partial output.
use super::project::{omega, stage};
use std::fs;

#[test]
fn source_and_trusted_saved_psi_publish_the_same_raw_alpha_tape() {
    let root = stage(
        "alpha-tape",
        &[(
            "main.omg",
            r#"
machine difference(a: u64, b: u64) -> u64 { a -% b }
machine main() crashes? Trap {
    match difference(11u64, 9u64) == 2u64 {
        true -> {},
        false -> { crash Trap; }
    };
}
"#,
        )],
    );
    let root = root.path();
    let run = |arguments: &[&str]| {
        let result = omega(root, arguments);
        assert!(
            result.status.success(),
            "{arguments:?}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        String::from_utf8(result.stdout).unwrap()
    };
    let output = run(&[
        "build",
        "--target",
        "alpha_bootstrap",
        "--build-dir",
        "source",
        "main.omg",
    ]);
    assert!(output.contains("published Alpha tape to "), "{output}");
    let tape = root.join("source/omega-program.tape");
    let bytes = fs::read(&tape).unwrap();
    assert!(!bytes.is_empty());
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(fs::metadata(tape).unwrap().permissions().mode() & 0o111, 0);
    }
    let report = run(&[
        "--emit-psi",
        "main.psi",
        "--target",
        "alpha_bootstrap",
        "main.omg",
    ]);
    let manifest = report
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .unwrap();
    let refused = omega(
        root,
        &[
            "--target",
            "alpha_bootstrap",
            "--build-dir",
            "untrusted",
            "main.psi",
        ],
    );
    assert!(!refused.status.success());
    assert!(String::from_utf8_lossy(&refused.stderr).contains("--trusted-artifact"));
    assert!(!root.join("untrusted/omega-program.tape").exists());
    let output = run(&[
        "--target",
        "alpha_bootstrap",
        "--trusted-artifact",
        manifest,
        "--build-dir",
        "saved",
        "main.psi",
    ]);
    assert!(output.contains("published Alpha tape to "), "{output}");
    assert_eq!(
        fs::read(root.join("saved/omega-program.tape")).unwrap(),
        bytes
    );
}

#[test]
fn unsupported_alpha_arithmetic_does_not_install_a_partial_tape() {
    let root = stage(
        "alpha-refusal",
        &[(
            "main.omg",
            r#"
machine sat_mul_wide(a: u<96>, b: u<96>) -> u<96> { a *| b }
machine main() crashes? Trap {
    match sat_mul_wide(10 as u<96>, 2 as u<96>) == (20 as u<96>) {
        true -> {},
        false -> { crash Trap; }
    };
}
"#,
        )],
    );
    let result = omega(
        root.path(),
        &[
            "build",
            "--target",
            "alpha_bootstrap",
            "--build-dir",
            "out",
            "main.omg",
        ],
    );
    assert!(!result.status.success());
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert!(
        stderr.contains("Alpha requires a fixed 1..64 or 128 bit integer"),
        "{stderr}"
    );
    assert!(!root.path().join("out/omega-program.tape").exists());
}
