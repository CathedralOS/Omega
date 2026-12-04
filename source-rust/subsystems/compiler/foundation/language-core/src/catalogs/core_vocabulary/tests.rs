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
    }
}
