// Matches toolchain declaration sites and files against `CoreVocabularyCatalog`
// by comparing their loaded bytes against the exact bundled library files.

use crate::sealed_intrinsics::SealedDeclarationSite;
use language_core::core_vocabulary::{
    CoreSource, CoreVocabulary, CoreVocabularyCatalog as Catalog,
};
use std::path::Path;

pub struct CoreVocabularyCatalog;

impl CoreVocabularyCatalog {
    pub fn classify(site: SealedDeclarationSite<'_>) -> Option<CoreVocabulary> {
        Catalog::match_declaration(site.file, site.declaration, |file| {
            crate::bytes(file) == site.source
        })
    }

    pub fn source(file: &Path, source: &[u8]) -> Option<CoreSource> {
        Catalog::match_source(file, |file| crate::bytes(file) == source)
    }
}

#[cfg(test)]
mod tests {
    use super::CoreVocabularyCatalog;
    use super::*;
    use language_core::bundled_files::BundledFile;
    use language_core::core_vocabulary::*;

    #[test]
    fn core_services_require_the_exact_bundled_declaration() {
        use CoreVocabulary as Core;
        let services = FilesystemService::ALL
            .into_iter()
            .map(Core::FilesystemService)
            .chain(NetworkService::ALL.into_iter().map(Core::NetworkService))
            .chain([
                Core::UnsafeService,
                Core::UnsafeAtom(UnsafeAtom::RawMemoryRead),
                Core::UnsafeAtom(UnsafeAtom::RawMemoryWrite),
                Core::UnsafeAtom(UnsafeAtom::BorrowMutabilityUpgrade),
                Core::UnsafeAtom(UnsafeAtom::ForeignCodeExecution),
                Core::NativeImageLoadService,
                Core::StandardInputService,
                Core::StandardOutputService,
                Core::StandardErrorService,
                Core::ProcessArgumentsService,
                Core::ProcessExitService,
                Core::WaitWakeService,
                Core::MachineControlService,
                Core::PortIoService,
                Core::InterruptControlService,
                Core::InterruptEntryService,
                Core::RootMemoryAccessService,
            ]);
        for vocabulary in services {
            let coordinates = Catalog::declaration(vocabulary).unwrap();
            let declared = SealedDeclarationSite {
                file: coordinates.file,
                declaration: coordinates.declaration,
                source: crate::bytes(coordinates.source),
            };
            assert_eq!(CoreVocabularyCatalog::classify(declared), Some(vocabulary));
            for changed in [
                site("other.omg", declared.declaration, declared.source),
                SealedDeclarationSite {
                    declaration: "Lookalike",
                    ..declared
                },
                SealedDeclarationSite {
                    source: b"edited",
                    ..declared
                },
            ] {
                assert_eq!(CoreVocabularyCatalog::classify(changed), None);
            }
        }
    }

    #[test]
    fn physical_stream_class_names_do_not_designate_core_services() {
        let file = "authority/process_authority.omg";
        let source = crate::bytes(BundledFile::CoreProcessAuthority);
        for name in ["ProcessInput", "ProcessOutput"] {
            assert_eq!(
                CoreVocabularyCatalog::classify(site(file, name, source)),
                None
            );
        }
    }

    fn site<'a>(
        file: &'a str,
        declaration: &'a str,
        source: &'a [u8],
    ) -> SealedDeclarationSite<'a> {
        SealedDeclarationSite {
            file: Path::new(file),
            declaration,
            source,
        }
    }

    #[test]
    fn never_identifies_only_the_exact_bundled_ordinary_declaration() {
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "types/never.omg",
                "Never",
                crate::bytes(BundledFile::CoreNever)
            )),
            Some(CoreVocabulary::Never)
        );
        for candidate in [
            site("other.omg", "Never", crate::bytes(BundledFile::CoreNever)),
            site(
                "types/never.omg",
                "Other",
                crate::bytes(BundledFile::CoreNever),
            ),
            site("types/never.omg", "Never", b"public data Never {}"),
        ] {
            assert_eq!(CoreVocabularyCatalog::classify(candidate), None);
        }
    }

    #[test]
    fn rows_match_only_their_exact_file_declaration_and_source() {
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "hardware/assembly.omg",
                "MachineControl",
                crate::bytes(BundledFile::CoreAssembly)
            )),
            Some(CoreVocabulary::MachineControlService)
        );
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "hardware/data_segment.omg",
                "read_gs_selector",
                crate::bytes(BundledFile::CoreDataSegment)
            )),
            Some(CoreVocabulary::SegmentSelector(
                SegmentSelectorOperation::ReadGs
            ))
        );
        // A selector name in the other segment file is not that primitive.
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "hardware/code_segment.omg",
                "read_gs_selector",
                crate::bytes(BundledFile::CoreCodeSegment)
            )),
            None
        );
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "hardware/assembly.omg",
                "MachineControl",
                b"edited"
            )),
            None
        );
        assert_eq!(
            CoreVocabularyCatalog::source(
                Path::new("concurrency/atomic.omg"),
                crate::bytes(BundledFile::CoreAtomic)
            ),
            Some(CoreSource::Atomic)
        );
        assert_eq!(
            CoreVocabularyCatalog::source(Path::new("concurrency/atomic.omg"), b"edited"),
            None
        );
        assert_eq!(
            CoreSource::from_file(CoreSource::Layout.file()),
            Some(CoreSource::Layout)
        );
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "memory/extent.omg",
                "Extent::Resident",
                crate::bytes(BundledFile::CoreExtent)
            )),
            Some(CoreVocabulary::ExtentDomain(ExtentDomain::Resident))
        );
        // The parser keeps the fixed carrier in an indexed domain's name,
        // so the bare member name is no declaration of `extent.omg`.
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "memory/extent.omg",
                "Resident",
                crate::bytes(BundledFile::CoreExtent)
            )),
            None
        );
        // Bundled core declarations use folder-independent file-local names,
        // so adding a folder prefix matches nothing.
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "types/reflect.omg",
                "inspect_record_fields",
                crate::bytes(BundledFile::CoreReflect)
            )),
            Some(CoreVocabulary::Reflection(
                ReflectionDeclaration::InspectRecordFields
            ))
        );
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "types/reflect.omg",
                "types::inspect_record_fields",
                crate::bytes(BundledFile::CoreReflect)
            )),
            None
        );
        // The integer carrier query is one exact declaration of `integer.omg`;
        // the family queries built on it are ordinary machines with no row.
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "numeric/integer.omg",
                "carrier",
                crate::bytes(BundledFile::CoreInteger)
            )),
            Some(CoreVocabulary::IntegerCarrier(
                IntegerCarrierDeclaration::Query
            ))
        );
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "numeric/integer.omg",
                "bounds",
                crate::bytes(BundledFile::CoreInteger)
            )),
            Some(CoreVocabulary::IntegerCarrier(
                IntegerCarrierDeclaration::BoundsQuery
            ))
        );
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "numeric/integer.omg",
                "quotient",
                crate::bytes(BundledFile::CoreInteger)
            )),
            Some(CoreVocabulary::IntegerMath(
                IntegerMathDeclaration::Quotient
            ))
        );
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "numeric/integer.omg",
                "remainder",
                crate::bytes(BundledFile::CoreInteger)
            )),
            Some(CoreVocabulary::IntegerMath(
                IntegerMathDeclaration::Remainder
            ))
        );
        for unrecognized in [
            "numeric::carrier",
            "numeric::bounds",
            "is_integer",
            "is_signed",
            "width_bits",
            "min",
            "max",
        ] {
            assert_eq!(
                CoreVocabularyCatalog::classify(site(
                    "numeric/integer.omg",
                    unrecognized,
                    crate::bytes(BundledFile::CoreInteger)
                )),
                None,
                "{unrecognized}"
            );
        }
        assert_eq!(
            CoreVocabularyCatalog::classify(site("numeric/integer.omg", "carrier", b"edited")),
            None
        );
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "types/reflect.omg",
                "core::reflect::inspect_record_fields",
                crate::bytes(BundledFile::CoreReflect)
            )),
            None
        );
    }
    #[test]
    fn never_recognition_requires_its_unchanged_core_declaration() {
        let source = crate::bytes(BundledFile::CoreNever);
        assert_eq!(
            CoreVocabularyCatalog::classify(site("types/never.omg", "Never", source)),
            Some(CoreVocabulary::Never),
        );
        assert_eq!(
            CoreVocabularyCatalog::classify(site("types/never.omg", "Other", source)),
            None
        );
        assert_eq!(
            CoreVocabularyCatalog::classify(site(
                "types/never.omg",
                "Never",
                b"public data Never {}"
            )),
            None
        );
    }
}
