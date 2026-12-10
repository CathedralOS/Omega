// Unit tests verifying that `CompilerCheckSite` withholds compiler source paths
// from `Debug`/`Display` unless `OMEGA_COMPILER_CHECK_SITES` is set, while
// retaining `site.location()` as inspectable data.

use super::CompilerCheckSite;

#[test]
fn closed_channel_withholds_the_compiler_path() {
    if std::env::var_os("OMEGA_COMPILER_CHECK_SITES").is_some() {
        return;
    }
    let site = CompilerCheckSite::caller();
    for rendered in [format!("{site:?}"), format!("{site}")] {
        assert!(
            !rendered.contains("omega-rust/") && !rendered.contains(".rs"),
            "a withheld site rendered a compiler source path: {rendered}"
        );
    }
}

#[test]
fn the_location_remains_readable_as_data() {
    let site = CompilerCheckSite::caller();
    assert!(site.location().file().ends_with("tests.rs"));
    assert_eq!(site.file(), site.location().file());
    assert_eq!(site.line(), site.location().line());
    assert_eq!(site.column(), site.location().column());
    let second = CompilerCheckSite::caller();
    assert_ne!(site, second);
}

#[test]
fn explicit_policy_formatting_matches_withheld_and_revealed_contracts() {
    struct PolicyDisplay(CompilerCheckSite, bool);
    impl std::fmt::Display for PolicyDisplay {
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            self.0.fmt_with_policy(self.1, formatter)
        }
    }
    let site = CompilerCheckSite::caller();
    assert_eq!(
        format!("{}", PolicyDisplay(site, false)),
        "withheld; set OMEGA_COMPILER_CHECK_SITES to reveal it"
    );
    assert_eq!(
        format!("{}", PolicyDisplay(site, true)),
        format!("{}:{}", site.file(), site.line())
    );
}
