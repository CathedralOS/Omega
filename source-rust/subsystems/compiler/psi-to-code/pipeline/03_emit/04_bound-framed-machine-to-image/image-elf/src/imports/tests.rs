// Unit tests for canonical ELF import extraction, duplicate/stale handle rejection, and interleaved relocation invariance.

use super::{
    ElfImportLocator, FinalImage, FinalImageSection, SymbolKind, canonical_referenced_imports,
};
use image::{FinalImageImport, FinalImageImportPlan, FinalImageSymbol};
use target::{ForeignLocatorCandidate, NativeTarget, TargetProfile, normalize_foreign_locator};

fn imported_image() -> FinalImage {
    normalized_versioned_image(
        NativeTarget::linux_x64(),
        TargetProfile::LinuxX64,
        b"libomega-probes.so",
        b"omega_probe",
        b"OMEGA_1",
    )
    .0
}

#[test]
fn duplicate_import_rows_reject() {
    let mut duplicate = imported_image();
    let imported = duplicate
        .symbol_table
        .imports
        .iter()
        .next()
        .unwrap()
        .1
        .clone();
    duplicate.symbol_table.imports.insert(imported);
    assert!(canonical_referenced_imports(&duplicate).is_err());
}

#[test]
fn shared_component_bytes_preserve_import_sites_with_interleaved_relocations() {
    use crate::image_elf::test_support::{UTF8_IMPORTS, dynamic_import_inputs, text_entry};
    use crate::image_elf::{ElfComponentExport, emit_elf_shared_component};

    for target in [TargetProfile::LinuxX64, TargetProfile::LinuxArm64] {
        let (mut image, _, _) =
            dynamic_import_inputs(target, &UTF8_IMPORTS, "import", "valid", "valid");
        text_entry(&mut image, 0);
        let exports = vec![ElfComponentExport {
            symbol: image.symbol_table.entry_symbol,
            name: b"component_entry".to_vec(),
            slot_commitment: [1; 32],
        }];
        let grouped = emit_elf_shared_component(image.clone(), exports.clone()).unwrap();
        // Move the first import's second site past the second import's site.
        let sites = &mut image.relocation_table.relocations;
        let handles: Vec<_> = sites.iter().map(|(handle, _)| handle).collect();
        let second = sites.get(handles[1]).clone();
        let third = std::mem::replace(sites.get_mut(handles[2]), second);
        *sites.get_mut(handles[1]) = third;
        let interleaved = emit_elf_shared_component(image, exports).unwrap();
        assert_eq!(&grouped.contents()[16..18], &3_u16.to_le_bytes());
        assert_eq!(interleaved.contents(), grouped.contents());
        assert_eq!(interleaved.final_text_bytes(), grouped.final_text_bytes());
    }
}

#[test]
fn stale_relocations_do_not_bind_to_a_reused_symbol_slot() {
    let mut image = imported_image();
    let row = image.symbol_table.imports.iter().next().unwrap().0;
    let stale = image.symbol_table.imports.get(row).symbol_handle;
    let symbol = image.symbol_table.symbols.get(stale).clone();
    assert!(image.symbol_table.symbols.free(stale));
    let live = image.symbol_table.symbols.insert(symbol);
    assert_eq!(live.arena_index(), stale.arena_index());
    assert_ne!(live.generation(), stale.generation());
    assert_eq!(
        canonical_referenced_imports(&image).unwrap_err().message,
        "ELF final image import names an invalid symbol handle"
    );
    image.symbol_table.imports.get_mut(row).symbol_handle = live;
    assert!(canonical_referenced_imports(&image).unwrap().is_empty());

    let site = image.relocation_table.relocations.iter().next().unwrap().0;
    image
        .relocation_table
        .relocations
        .get_mut(site)
        .symbol_handle = live;
    assert!(image.symbol_table.imports.free(row));
    assert_eq!(
        canonical_referenced_imports(&image).unwrap_err().message,
        format!(
            "ELF relocation references import `{}` without one exact import row",
            image.symbol_table.symbols.get(live).name
        )
    );
}

fn normalized_versioned_image(
    image_target: NativeTarget,
    target_profile: TargetProfile,
    object: &[u8],
    symbol: &[u8],
    version: &[u8],
) -> (FinalImage, target::NormalizedForeignLocator) {
    let locator = normalize_foreign_locator(
        ForeignLocatorCandidate::ElfVersioned {
            object: object.to_vec(),
            symbol: symbol.to_vec(),
            version: version.to_vec(),
        },
        target_profile,
    )
    .expect("valid versioned ELF locator");
    let mut image = crate::image_elf::test_support::relocation_image(image_target, 20);
    crate::image_elf::test_support::import_with_text_relocations(
        &mut image,
        &format!("__omega_foreign_import_{:x}", locator.identity_digest()),
        FinalImageImportPlan::Normalized((locator.clone()).into()),
        &[3, 15],
    );
    (image, locator)
}

#[test]
fn normalized_versioned_request_retains_raw_coordinates_profile_identity_and_sites() {
    let object = b"libraw\xff.so.6";
    let symbol = b"entry\xfe";
    let version = b"ABI_4\xfd";
    let (image, locator) = normalized_versioned_image(
        NativeTarget::linux_x64(),
        TargetProfile::LinuxX64,
        object,
        symbol,
        version,
    );

    let requests = canonical_referenced_imports(&image).expect("canonical versioned request");
    assert_eq!(requests.len(), 1);
    assert_eq!(
        requests[0].locator,
        ElfImportLocator::Versioned {
            target_profile: TargetProfile::LinuxX64,
            locator_digest: target::NormalizedImportLocatorRef::Foreign(&locator).identity_digest(),
            object: object.to_vec(),
            symbol: symbol.to_vec(),
            version: version.to_vec(),
        }
    );
    assert_eq!(
        requests[0]
            .relocations
            .iter()
            .map(|relocation| relocation.offset)
            .collect::<Vec<_>>(),
        [3, 15]
    );

    let diagnostic = crate::image_elf::emit_elf_executable(image)
        .expect_err("versioned emission must stop before selecting a dynamic loader");
    assert!(diagnostic.message.contains("PT_INTERP"));
    assert!(diagnostic.message.contains("0x6c6962726177ff2e736f2e36"));
    assert!(diagnostic.message.contains("0x656e747279fe"));
    assert!(diagnostic.message.contains("0x4142495f34fd"));
    assert!(diagnostic.message.contains("2 exact relocation site(s)"));
}

#[test]
fn normalized_version_mutation_changes_the_canonical_request() {
    let request = |version: &[u8]| {
        let (image, _) = normalized_versioned_image(
            NativeTarget::linux_x64(),
            TargetProfile::LinuxX64,
            b"libexact.so.1",
            b"entry",
            version,
        );
        canonical_referenced_imports(&image)
            .expect("canonical versioned request")
            .remove(0)
    };

    let first = request(b"ABI_1");
    let second = request(b"ABI_2");
    assert_ne!(first.locator, second.locator);
    assert_eq!(first.relocations, second.relocations);
}

#[test]
fn duplicate_normalized_locator_or_target_drift_rejects() {
    let (mut duplicate, locator) = normalized_versioned_image(
        NativeTarget::linux_x64(),
        TargetProfile::LinuxX64,
        b"libexact.so.1",
        b"entry",
        b"ABI_1",
    );
    let second_symbol = duplicate.symbol_table.symbols.insert(FinalImageSymbol {
        name: "malformed_duplicate_locator".into(),
        section: FinalImageSection::None,
        offset: 0,
        size: 0,
        kind: SymbolKind::Import,
    });
    duplicate.symbol_table.imports.insert(FinalImageImport {
        symbol_handle: second_symbol,
        import: FinalImageImportPlan::Normalized((locator).into()),
    });
    let diagnostic = canonical_referenced_imports(&duplicate)
        .expect_err("one exact locator attached to two symbols must reject");
    assert!(diagnostic.message.contains("is ambiguous"));

    let (drifted, _) = normalized_versioned_image(
        NativeTarget::linux_arm64(),
        TargetProfile::LinuxX64,
        b"libexact.so.1",
        b"entry",
        b"ABI_1",
    );
    let diagnostic = canonical_referenced_imports(&drifted)
        .expect_err("locator profile/image target drift must reject");
    assert!(diagnostic.message.contains("ELF image planning targets"));
}

#[test]
fn normalized_non_elf_case_and_missing_plan_reject() {
    let pe_locator = normalize_foreign_locator(
        ForeignLocatorCandidate::PeByName {
            library: b"exact.dll".to_vec(),
            export: b"entry".to_vec(),
        },
        TargetProfile::WindowsX64,
    )
    .expect("valid PE locator");
    let mut wrong_case = imported_image();
    wrong_case.target = NativeTarget::windows_x64();
    let import_handle = wrong_case.symbol_table.imports.iter().next().unwrap().0;
    wrong_case
        .symbol_table
        .imports
        .get_mut(import_handle)
        .import = FinalImageImportPlan::Normalized((pe_locator).into());
    let diagnostic = canonical_referenced_imports(&wrong_case)
        .expect_err("a PE locator must not be reinterpreted as ELF coordinates");
    assert!(diagnostic.message.contains("normalized non-ELF"));

    let mut missing = imported_image();
    let import_handle = missing.symbol_table.imports.iter().next().unwrap().0;
    missing.symbol_table.imports.get_mut(import_handle).import = FinalImageImportPlan::None;
    let diagnostic = canonical_referenced_imports(&missing)
        .expect_err("an import without a physical plan must reject");
    assert!(
        diagnostic
            .message
            .contains("no retained physical import plan")
    );
}
