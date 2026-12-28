// Unit tests verifying `CoreVocabularyCatalog`, `CoreSource`, `BundledFile`,
// `BuildCompanionFile`, and `BuildOperation` path/lookup invariants.

use super::*;

#[test]
fn bundled_classification_matches_row_paths() {
    for row in ROWS {
        assert_eq!(
            Path::new(row.file),
            Path::new(row.source.core_relative_path()),
            "row `{}` path must match its BundledFile path",
            row.declaration
        );
        assert_eq!(
            CoreVocabularyCatalog::classify_bundled(row.source, row.declaration),
            Some(row.vocabulary)
        );
    }
    for &(core, file, bundled) in CORE_SOURCES {
        assert_eq!(
            Path::new(file),
            Path::new(bundled.core_relative_path()),
            "core source `{core:?}` path must match its BundledFile path"
        );
        assert_eq!(CoreVocabularyCatalog::source_bundled(bundled), Some(core));
        assert_eq!(core.file(), file);
        assert_eq!(CoreSource::from_file(file), Some(core));
        assert_eq!(
            CoreVocabularyCatalog::match_source(Path::new(file), |f| f == bundled),
            Some(core)
        );
    }
    for &bundled in BundledFile::ALL {
        let rel = bundled.core_relative_path();
        assert_eq!(
            BundledFile::from_core_relative_path(Path::new(rel)),
            Some(bundled)
        );
        let trailing_slash = format!("{rel}/");
        assert_eq!(
            BundledFile::from_core_relative_path(Path::new(&trailing_slash)),
            Some(bundled)
        );
    }
    assert_eq!(
        BundledFile::from_core_relative_path(Path::new("memory/./access.omg")),
        Some(BundledFile::CoreAccess)
    );
    assert_eq!(
        BundledFile::from_core_relative_path(Path::new("./memory/access.omg")),
        None
    );
    assert_eq!(
        BundledFile::from_core_relative_path(Path::new("user/custom.omg")),
        None
    );
    for operation in crate::build_operations::BuildOperation::ALL {
        assert_eq!(
            crate::build_operations::BuildOperation::from_call_target(
                operation.authored_spelling()
            ),
            Some(operation)
        );
    }
    assert_eq!(
        crate::build_operations::BuildOperation::from_call_target("not_a_build_op"),
        None
    );
}

#[test]
fn match_declaration_skips_source_byte_check_for_ordinary_declarations() {
    let source_checks = std::cell::Cell::new(0usize);
    let found = CoreVocabularyCatalog::match_declaration(
        Path::new("types/never.omg"),
        "OrdinaryHelper",
        |_| {
            source_checks.set(source_checks.get() + 1);
            true
        },
    );
    assert_eq!(found, None);
    assert_eq!(source_checks.get(), 0);

    for companion in crate::bundled_files::BuildCompanionFile::ALL {
        let dir = std::ffi::OsStr::new(companion.package_directory());
        let rel = companion.package_relative_path();
        assert_eq!(
            crate::bundled_files::BuildCompanionFile::from_package_path(dir, Path::new(rel)),
            Some(companion)
        );
        let trailing = format!("{rel}/");
        assert_eq!(
            crate::bundled_files::BuildCompanionFile::from_package_path(dir, Path::new(&trailing)),
            Some(companion)
        );
    }
    assert_eq!(
        crate::bundled_files::BuildCompanionFile::from_package_path(
            std::ffi::OsStr::new("core"),
            Path::new("other.omg"),
        ),
        None
    );
}
