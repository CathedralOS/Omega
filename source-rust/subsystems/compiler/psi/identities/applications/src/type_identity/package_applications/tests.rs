// Unit tests for `package_applications` witness substitution, ordering, and trailing-text rejection.

use super::*;

#[test]
fn substitution_keeps_the_declaration_and_every_argument_position() {
    let hidden = "named(name(hidden))";
    let file = "named(name(File))";
    let other = "named(name(Else))";
    let carrier =
        |name: &str, first: &str, second: &str| format!("generic(name({name}),{first},{second})");
    let base = carrier("Owner", other, hidden);
    let expected = carrier("Owner", other, file);
    assert!(uses(&base, hidden));
    assert!(substituted(&base, &expected, &[(hidden, file)]));
    assert!(!substituted(
        &base,
        &expected,
        &[(hidden, file), (hidden, other)]
    ));
    assert!(!substituted(
        &base,
        &carrier("Other", other, file),
        &[(hidden, file)]
    ));
    assert!(!substituted(
        &base,
        &carrier("Owner", file, other),
        &[(hidden, file)]
    ));
    assert!(!substituted(&base, &base, &[(hidden, file)]));
    let nested = carrier("Envelope", &base, hidden);
    assert!(substituted(
        &nested,
        &carrier("Envelope", &expected, file),
        &[(hidden, file)]
    ));
    assert!(!uses(&carrier("Owner", other, other), hidden));
    assert!(!substituted(
        &format!("{base}tail"),
        &expected,
        &[(hidden, file)]
    ));
}
