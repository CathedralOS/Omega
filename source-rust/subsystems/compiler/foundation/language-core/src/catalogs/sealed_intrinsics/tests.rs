// Unit tests verifying `SealedIntrinsicCatalog` row paths, packed-integer
// round-trips, and byte-check short-circuiting in `sealed_intrinsics.rs`.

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
    for primitive in PackedIntegerPrimitive::ALL {
        let intrinsic =
            SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(primitive));
        assert_eq!(
            SealedIntrinsicCatalog::classify_bundled(
                BundledFile::CoreAssemblyPackedInteger,
                primitive.mnemonic(),
            ),
            Some(intrinsic)
        );
        let declaration = SealedIntrinsicCatalog::exact_declaration(intrinsic)
            .expect("packed integer primitive must have an exact declaration");
        assert_eq!(
            declaration.file,
            Path::new("hardware/assembly_packed_integer.omg")
        );
        assert_eq!(declaration.declaration, primitive.mnemonic());
        assert_eq!(declaration.source, BundledFile::CoreAssemblyPackedInteger);
    }
}

#[test]
fn match_declaration_skips_source_byte_check_for_ordinary_declarations() {
    let source_checks = std::cell::Cell::new(0usize);
    let found = SealedIntrinsicCatalog::match_declaration(
        Path::new("memory/resident.omg"),
        "ordinary_helper",
        |_| {
            source_checks.set(source_checks.get() + 1);
            true
        },
    );
    assert_eq!(found, None);
    assert_eq!(source_checks.get(), 0);
}
