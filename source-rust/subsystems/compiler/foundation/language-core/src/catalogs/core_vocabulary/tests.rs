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
    for op in crate::build_operations::BuildOperation::ALL {
        assert_eq!(
            crate::build_operations::BuildOperation::from_call_target(op.authored_spelling()),
            Some(op)
        );
    }
    assert_eq!(
        crate::build_operations::BuildOperation::from_call_target("not_a_build_op"),
        None
    );
}
