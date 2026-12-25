// Support test submodule for `arguments`: verifies `--profile`, `--build-args`, and `--` section forwarding and error rejection.

use super::{Invocation, parse};
use std::ffi::OsString;

fn command(tokens: &[&str]) -> Result<Invocation, super::UsageError> {
    parse(tokens.iter().map(OsString::from)).map(|(request, _)| request)
}

#[test]
fn profile_sections_preserve_tokens_and_do_not_reopen_cli_parsing() {
    let raw = [
        "--verbose",
        "--profile",
        "not a profile",
        "",
        "é😀",
        "x=y",
        "x=y",
    ];
    for separator in ["--", "--build-args"] {
        let mut tokens = vec!["build", "--profile", "ci", "build.omg", separator];
        tokens.extend(raw);
        tokens.push("--");
        let Invocation::Compile(request) = command(&tokens).unwrap() else {
            panic!()
        };
        assert_eq!(request.profile_name.as_deref(), Some("ci"));
        assert_eq!(request.build_arguments, [&raw[..], &["--"]].concat());
    }
    let mut tokens = vec!["run", "--profile", "ci", "build.omg", "--build-args"];
    tokens.extend(raw);
    tokens.extend(["--", "--profile", "runtime", "--build-args"]);
    let Invocation::Run(request) = command(&tokens).unwrap() else {
        panic!()
    };
    assert_eq!(request.profile_name.as_deref(), Some("ci"));
    assert_eq!(request.build_arguments, raw);
    assert_eq!(
        request.guest_arguments,
        ["--profile", "runtime", "--build-args"]
    );
}

#[test]
fn list_profiles_accepts_verbose_in_any_global_flag_position() {
    for tokens in [
        &["--verbose", "build", "--list-profiles", "build.omg"][..],
        &["build", "--verbose", "--list-profiles", "build.omg"],
        &["build", "--list-profiles", "build.omg", "--verbose"],
    ] {
        let (invocation, output) =
            parse(tokens.iter().map(OsString::from)).unwrap_or_else(|error| {
                panic!("{tokens:?}: {}", error.message);
            });
        assert!(output.verbose, "{tokens:?} must enable verbose diagnostics");
        let Invocation::ListProfiles(path) = invocation else {
            panic!("expected ListProfiles for {tokens:?}");
        };
        assert_eq!(path, std::path::Path::new("build.omg"));
    }
}

#[test]
fn profile_errors_are_rejected_before_execution() {
    for tokens in [
        &["build", "--profile", "x", "--profile", "y", "build.omg"][..],
        &["run", "--profile", "x", "--profile", "x", "main.omg"],
        &["run", "app.psi", "--build-args"],
        &["run", "--profile", "ci", "app.psi"],
        &["build", "--profile", "", "main.omg"],
        &["build", "--list-profiles", "build.omg", "--profile", "ci"],
        &["run", "--build-args", "build.omg"],
        &["build", "build.omg", "--build-args", "bad\0text"],
        &["build", "--", "build.omg"],
    ] {
        assert!(command(tokens).is_err(), "{tokens:?}");
    }
}
