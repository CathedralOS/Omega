// Unit tests for free `build` entry projection, spoofed vocabulary rejection, and canonical name validation.

use super::{BuildEntrySyntaxProjection, project_build_entry_syntax};
use crate::declarations::dependencies::read::DependencyProjectionError;
use package_compilation::build_declarations::{ProjectName, WorkspaceMemberPath};

fn project(source: &str) -> Result<BuildEntrySyntaxProjection, DependencyProjectionError> {
    let parsed = source_syntax::parse_text(source).expect("valid editor test fixture");
    project_build_entry_syntax(&parsed.syntax)
}

#[test]
fn the_build_entry_has_exactly_one_mutable_build_parameter() {
    for source in [
        "machine build() {}",
        "machine build(builder: @mutable BuildPlan, filesystem: @mutable Filesystem) {}",
        "machine build(builder: BuildPlan) {}",
        "machine build(builder: @BuildPlan) {}",
        "machine build(builder: @write BuildPlan) {}",
        "machine build(builder: @mutable Builder) {}",
        "machine build(filesystem: @mutable Filesystem, builder: @mutable BuildPlan) {}",
    ] {
        assert_eq!(
            project(source),
            Err(DependencyProjectionError::InvalidBuildParameter)
        );
    }
}

#[test]
fn rejects_spoofed_toolchain_vocabulary_and_nonordinary_builds() {
    for source in [
        r#"data BuildPlan {} machine build(builder: @mutable BuildPlan) {}"#,
        r#"data Build {} machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "spoof" }; }"#,
        r#"machine Build::dependency(name: @[u8]) {} machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "spoof" }; }"#,
    ] {
        assert!(matches!(
            project(source),
            Err(DependencyProjectionError::AuthoredToolchainVocabulary { .. })
        ));
    }
    assert!(matches!(
        project(
            r#"machine Owner::build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "scoped" }; }"#
        ),
        Err(DependencyProjectionError::ScopedBuildMachine { .. })
    ));
    assert_eq!(
        project("boundary machine build(builder: @mutable BuildPlan);"),
        Err(DependencyProjectionError::InvalidBuildMachine)
    );
}

#[test]
fn validated_names_and_member_paths_match_the_declared_canonical_forms() {
    for name in ["arithmetic_kernels", "sha256", "codec_2"] {
        assert_eq!(ProjectName::parse(name).unwrap().as_str(), name);
    }
    for name in [
        "Arithmetic-Kernels",
        "arithmetic-kernels",
        "arithmetic__kernels",
        "_arithmetic",
        "arithmetic_",
        "123-tools",
    ] {
        assert!(ProjectName::parse(name).is_err(), "accepted {name:?}");
    }
    for path in ["", "/absolute", "packages/../escape", "packages//double"] {
        assert!(
            WorkspaceMemberPath::parse(path).is_err(),
            "accepted {path:?}"
        );
    }
}
