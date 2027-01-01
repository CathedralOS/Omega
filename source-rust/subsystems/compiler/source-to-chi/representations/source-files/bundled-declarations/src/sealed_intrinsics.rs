// Classifies toolchain declaration sites into `SealedIntrinsic` entries and
// exposes canonical bundled bytes for float operations and hosted process exit.

use language_core::bundled_files::BundledFile;
use language_core::sealed_intrinsics::{SealedIntrinsic, SealedIntrinsicCatalog as Catalog};
use std::path::Path;

/// A declaration already known to come from a toolchain source file.
#[derive(Debug, Clone, Copy)]
pub struct SealedDeclarationSite<'a> {
    /// The file path relative to its package root.
    pub file: &'a Path,
    /// The declaration path inside the package, segments joined by `::`.
    pub declaration: &'a str,
    /// The complete source bytes of the file as loaded.
    pub source: &'a [u8],
}

pub struct SealedIntrinsicCatalog;

impl SealedIntrinsicCatalog {
    pub fn classify(site: SealedDeclarationSite<'_>) -> Option<SealedIntrinsic> {
        Catalog::match_declaration(site.file, site.declaration, |file| {
            crate::bytes(file) == site.source
        })
    }
}
/// Exact source bytes whose canonical declarations own float operation contracts.
/// A matching name outside these bytes grants no numeric primitive custody.
pub fn float_operations_source() -> (&'static str, &'static [u8]) {
    (
        "float/float_operations.omg",
        crate::bytes(BundledFile::CoreFloatOperations),
    )
}

/// Exact source coordinates for the hosted primitive and its public contract.
/// Consumers still authenticate source custody and the complete signature.
pub fn hosted_process_exit_sources() -> [(&'static str, &'static str, &'static [u8]); 3] {
    [
        (
            "process/process_exit_native.omg",
            "ProcessExitPrimitive",
            crate::bytes(BundledFile::CoreProcessExitNative),
        ),
        (
            "process/process_exit.omg",
            "ProcessExit",
            crate::bytes(BundledFile::CoreProcessExit),
        ),
        (
            "types/never.omg",
            "Never",
            crate::bytes(BundledFile::CoreNever),
        ),
    ]
}

#[cfg(test)]
mod tests {
    use super::SealedIntrinsicCatalog;
    use super::*;
    use language_core::byte_predicates::ByteSequencePredicate;
    use language_core::sealed_intrinsics::*;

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
    fn hosted_exit_owners_name_the_sealed_primitive_and_requirement() {
        let [primitive, requirement, _] = hosted_process_exit_sources();
        for ((file, _, bytes), member, intrinsic) in [
            (
                primitive,
                primitive.1,
                SealedIntrinsic::HostedPrimitive(HostedOperation::ProcessExit),
            ),
            (
                requirement,
                "ProcessExit::exit_process",
                SealedIntrinsic::HostedRequirement(HostedOperation::ProcessExit),
            ),
        ] {
            assert_eq!(
                SealedIntrinsicCatalog::classify(site(file, member, bytes)),
                Some(intrinsic)
            );
        }
    }

    #[test]
    fn byte_observations_match_only_exact_bundled_declaration_sites() {
        // This lower-level catalog assumes toolchain provenance. The symbol
        // gate separately proves that the source was loaded from the toolchain.
        for (declaration, predicate) in [
            ("valid_utf8", ByteSequencePredicate::ValidUtf8),
            ("no_nul", ByteSequencePredicate::NoNul),
            ("ascii_only", ByteSequencePredicate::AsciiOnly),
            ("non_empty", ByteSequencePredicate::NonEmpty),
        ] {
            assert_eq!(
                SealedIntrinsicCatalog::classify(site(
                    "collections/byte_observation.omg",
                    declaration,
                    crate::bytes(BundledFile::CoreByteObservation),
                )),
                Some(SealedIntrinsic::CompilerPrimitive(
                    CompilerPrimitive::ByteObservation(predicate),
                )),
            );
            for file in ["copied/byte_observation.omg", "other.omg"] {
                assert_eq!(
                    SealedIntrinsicCatalog::classify(site(
                        file,
                        declaration,
                        crate::bytes(BundledFile::CoreByteObservation),
                    )),
                    None,
                );
            }
            let mut edited = crate::bytes(BundledFile::CoreByteObservation).to_vec();
            edited.push(b' ');
            assert_eq!(
                SealedIntrinsicCatalog::classify(site(
                    "collections/byte_observation.omg",
                    declaration,
                    &edited,
                )),
                None,
            );
            let foreign_member = format!("Lookalike::{declaration}");
            assert_eq!(
                SealedIntrinsicCatalog::classify(site(
                    "collections/byte_observation.omg",
                    &foreign_member,
                    crate::bytes(BundledFile::CoreByteObservation),
                )),
                None,
            );
        }
        assert_eq!(
            SealedIntrinsicCatalog::classify(site(
                "collections/byte_observation.omg",
                "unknown_predicate",
                crate::bytes(BundledFile::CoreByteObservation),
            )),
            None,
        );
    }

    #[test]
    fn console_declarations_have_no_sealed_identity_even_at_their_original_site() {
        for declaration in [
            "ByteRead",
            "Console::read_byte",
            "Console::write_byte",
            "ConsoleHost::read_byte",
            "ConsoleHost::write_byte",
            "ConsoleHost::exit_process",
        ] {
            assert_eq!(
                Catalog::match_declaration(Path::new("console.omg"), declaration, |_| true),
                None,
                "{declaration}",
            );
        }
    }

    #[test]
    fn rows_match_only_their_exact_file_declaration_and_source() {
        let resident = crate::bytes(BundledFile::CoreResident);
        assert_eq!(
            SealedIntrinsicCatalog::classify(site("memory/resident.omg", "initialize", resident)),
            Some(SealedIntrinsic::CompilerPrimitive(
                CompilerPrimitive::CoreResident(CoreResidentOperation::Initialize)
            ))
        );
        for lookalike in [
            site("memory/resident.omg", "initialize_fake", resident),
            site("other.omg", "initialize", resident),
            site("memory/resident.omg", "initialize", b"edited"),
        ] {
            assert_eq!(SealedIntrinsicCatalog::classify(lookalike), None);
        }
        for placement in [
            "layout_plan_place_private",
            "layout_plan_place_private_field",
        ] {
            assert_eq!(
                SealedIntrinsicCatalog::classify(site(
                    "memory/layout.omg",
                    placement,
                    crate::bytes(BundledFile::CoreLayout)
                )),
                Some(SealedIntrinsic::PrivateLayoutPlacement)
            );
        }
        assert_eq!(
            SealedIntrinsicCatalog::classify(site(
                "memory/layout.omg",
                "layout_plan_place_private",
                b"authored lookalike"
            )),
            None
        );
        assert_eq!(
            SealedIntrinsicCatalog::classify(site(
                "concurrency/task.omg",
                "TaskRuntime::start",
                crate::bytes(BundledFile::CoreTask)
            )),
            Some(SealedIntrinsic::TaskRuntimeStart)
        );
        // A lookalike file, an edited source, a nested member, or a bare
        // owner name supplies no custody.
        // Canonical primitive bytes cannot revive a retired target path.
        for file in [
            "targets/linux_x86_64/process_exit_impl.omg",
            "targets/linux_arm64/process_exit_impl.omg",
        ] {
            assert_eq!(
                SealedIntrinsicCatalog::classify(site(
                    file,
                    "ProcessExitPrimitive",
                    crate::bytes(BundledFile::CoreProcessExitNative)
                )),
                None
            );
        }
        assert_eq!(
            SealedIntrinsicCatalog::classify(site(
                "tasks.omg",
                "TaskRuntime::start",
                crate::bytes(BundledFile::CoreTask)
            )),
            None
        );
        assert_eq!(
            SealedIntrinsicCatalog::classify(site(
                "concurrency/task.omg",
                "TaskRuntime::start",
                b"edited"
            )),
            None
        );
        assert_eq!(
            SealedIntrinsicCatalog::classify(site(
                "float/float_operations.omg",
                "Float",
                crate::bytes(BundledFile::CoreFloatOperations)
            )),
            None
        );
    }

    #[test]
    fn uefi_handoff_termination_matches_only_exact_bundled_entries() {
        let bytes = crate::bytes(BundledFile::CoreUefiHandoffTermination);
        for (declaration, operation) in [
            (
                "UefiOsHandoffTermination::transfer",
                UefiHandoffOperation::Transfer,
            ),
            (
                "UefiOsHandoffTermination::firmware_return",
                UefiHandoffOperation::FirmwareReturn,
            ),
        ] {
            assert_eq!(
                SealedIntrinsicCatalog::classify(site(
                    "process/uefi_handoff_termination.omg",
                    declaration,
                    bytes,
                )),
                Some(SealedIntrinsic::UefiHandoffTermination(operation)),
            );
            for forged_file in ["uefi_x86_64_handoff.omg", "other.omg"] {
                assert_eq!(
                    SealedIntrinsicCatalog::classify(site(forged_file, declaration, bytes)),
                    None,
                );
            }
            let mut edited = bytes.to_vec();
            edited.push(b' ');
            assert_eq!(
                SealedIntrinsicCatalog::classify(site(
                    "process/uefi_handoff_termination.omg",
                    declaration,
                    &edited,
                )),
                None,
            );
        }
        assert_eq!(
            SealedIntrinsicCatalog::classify(site(
                "process/uefi_handoff_termination.omg",
                "Lookalike::transfer",
                bytes,
            )),
            None,
        );
    }
}
