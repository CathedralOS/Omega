//! Positive and negative twins for public-interface visibility (stage 02)
//! and opaque progress-profile domain rules (stage 03).

use super::qualified_operator_home_tests::checked;

#[test]
fn public_const_rejects_private_type_and_accepts_public_type() {
    let valid = "public data Pair [copy] { a: u32; }\n\
                 public const ZERO: Pair = Pair { a: 0u32 };\n";
    checked(&[("main.omg", valid)]).expect("public const with public type should pass");

    let invalid = "data Secret [copy] { a: u32; }\n\
                   public const ZERO: Secret = Secret { a: 0u32 };\n";
    let err =
        checked(&[("main.omg", invalid)]).expect_err("public const with private type must reject");
    assert!(
        err.contains("exposes private declaration") && err.contains("Secret"),
        "unexpected diagnostic: {err}"
    );
}

#[test]
fn public_domain_alias_rejects_private_constituent_and_accepts_public() {
    let valid = "public domain u32::Pos requires self > 0u32;\n\
                 public domain u32::Valid = u32::Pos;\n";
    checked(&[("main.omg", valid)]).expect("public domain alias of public domain should pass");

    let invalid = "domain u32::Secret requires self > 0u32;\n\
                   public domain u32::Valid = u32::Secret;\n";
    let err = checked(&[("main.omg", invalid)])
        .expect_err("public domain alias of private domain must reject");
    assert!(
        err.contains("exposes private declaration") && err.contains("Secret"),
        "unexpected diagnostic: {err}"
    );
}

#[test]
fn public_conformance_rejects_private_trait_or_operand_and_accepts_public() {
    let valid = "public data Tag [copy] { v: u32; }\n\
                 public trait Marker<T> { machine check(x: T) -> bool; }\n\
                 machine tag_check(x: Tag) -> bool { x.v > 0u32 }\n\
                 public PublicMarker satisfies Marker<Tag> { Marker::check = tag_check; }\n";
    checked(&[("main.omg", valid)])
        .expect("public conformance with public trait/type (and private impl) should pass");

    let invalid_trait = "public data Tag [copy] { v: u32; }\n\
                         trait PrivateMarker<T> { machine check(x: T) -> bool; }\n\
                         machine tag_check(x: Tag) -> bool { x.v > 0u32 }\n\
                         public Exposed satisfies PrivateMarker<Tag> { PrivateMarker::check = tag_check; }\n";
    let err = checked(&[("main.omg", invalid_trait)])
        .expect_err("public conformance of private trait must reject");
    assert!(
        err.contains("exposes private declaration") && err.contains("PrivateMarker"),
        "unexpected diagnostic: {err}"
    );

    let invalid_operand = "data Secret [copy] { v: u32; }\n\
                           public trait Marker<T> { machine check(x: T) -> bool; }\n\
                           machine secret_check(x: Secret) -> bool { x.v > 0u32 }\n\
                           public Exposed satisfies Marker<Secret> { Marker::check = secret_check; }\n";
    let err = checked(&[("main.omg", invalid_operand)])
        .expect_err("public conformance over private data type must reject");
    assert!(
        err.contains("exposes private declaration") && err.contains("Secret"),
        "unexpected diagnostic: {err}"
    );
}

#[test]
fn progress_profile_domain_requires_access_policy_and_forbids_predicates() {
    let missing_access = "public data Token [copy] { id: u64; }\n\
                          public domain Token::Fair satisfies ProgressProfile;\n";
    let err = checked(&[("main.omg", missing_access)])
        .expect_err("ProgressProfile without access policy must reject");
    assert!(
        err.contains("must declare establishment routes in an access policy"),
        "unexpected diagnostic: {err}"
    );

    let with_predicate = "public data Token [copy] { id: u64; }\n\
                          public domain Token::Fair satisfies ProgressProfile requires self.id > 0u64;\n";
    let err = checked(&[("main.omg", with_predicate)])
        .expect_err("ProgressProfile with predicate must reject");
    assert!(
        err.contains("must be predicate-free"),
        "unexpected diagnostic: {err}"
    );
}
