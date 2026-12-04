use super::*;

#[test]
fn bundled_classification_matches_row_paths() {
    for row in ROWS {
        assert_eq!(
            Path::new(row.file),
            Path::new(row.source.core_relative_path()),
            "sealed row `{:?}` path must match its BundledFile path",
            row.intrinsic
        );
        let sample = match row.declaration {
            SealedDeclaration::Exact(path) => path.to_owned(),
            SealedDeclaration::MemberOf(owner) => format!("{owner}::member"),
        };
        assert_eq!(
            SealedIntrinsicCatalog::classify_bundled(row.source, &sample),
            Some(row.intrinsic)
        );
    }
}
