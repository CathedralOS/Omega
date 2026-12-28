// Unit tests for PE import thunk installation, `.rdata` import table layout, and thunk footprint validation.

use super::{
    PeImportLookup, PeImportThunk, build_import_table, install_import_thunks,
    validate_import_thunk_footprints,
};
use crate::test_helpers::{assert_native_refusal, contains_bytes, read_u32, read_u64};
use arena::Handle;
use diagnostics::NativeRefusalKind;
use image::{
    FinalExecutableRegionOrigin, FinalImage, FinalImageImport, FinalImageImportPlan,
    FinalImageSymbol,
};
use target::{ForeignLocatorCandidate, NativeTarget, TargetProfile, normalize_foreign_locator};

fn image_with_import(target: NativeTarget, name: &str, import: FinalImageImportPlan) -> FinalImage {
    let mut image =
        FinalImage::with_capacity(target, Default::default(), Handle::invalid(), 1, 1, 0);
    let symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
        name: name.into(),
        kind: native_object::SymbolKind::Import,
        ..FinalImageSymbol::default()
    });
    image.symbol_table.imports.insert(FinalImageImport {
        symbol_handle: symbol,
        import,
    });
    image::test_support::install_imports(&mut image);
    image
}

fn kernel32_locator(profile: TargetProfile, export: &str) -> target::NormalizedImportLocator {
    normalize_foreign_locator(
        ForeignLocatorCandidate::PeByName {
            library: b"KERNEL32.dll".to_vec(),
            export: export.as_bytes().to_vec(),
        },
        profile,
    )
    .expect("valid KERNEL32 locator")
    .into()
}

fn kernel32_import_image(target: NativeTarget, profile: TargetProfile, export: &str) -> FinalImage {
    image_with_import(
        target,
        export,
        FinalImageImportPlan::Normalized(kernel32_locator(profile, export)),
    )
}

fn by_name_thunk(symbol: &str, library: &[u8], text_offset: usize) -> PeImportThunk {
    PeImportThunk {
        symbol: symbol.into(),
        library: library.to_vec(),
        lookup: PeImportLookup::ByName(symbol.as_bytes().to_vec()),
        text_offset,
    }
}

#[test]
fn installed_import_thunks_enter_the_executable_region_inventory() {
    for (target, profile, expected_bytes) in [
        (NativeTarget::windows_x64(), TargetProfile::WindowsX64, 6),
        (
            NativeTarget::windows_arm64(),
            TargetProfile::WindowsArm64,
            12,
        ),
    ] {
        let mut image = kernel32_import_image(target, profile, "ExitProcess");

        let thunks = install_import_thunks(&mut image, 3).expect("valid KERNEL32 import");
        validate_import_thunk_footprints(&image, &thunks)
            .expect("installed PE thunk bytes should validate");

        assert_eq!(thunks.len(), 1);
        assert_eq!(image.executable_regions.len(), 1);
        assert_eq!(
            image.executable_regions[0].origin,
            FinalExecutableRegionOrigin::ImportThunk
        );
        assert_eq!(image.executable_regions[0].byte_count, expected_bytes);
        assert_eq!(image.executable_regions[0].symbol.as_ref(), "ExitProcess");
        assert!(image.executable_regions[0].footprint.is_some());
    }
}

#[test]
fn image_writer_cannot_generate_or_substitute_an_import_body() {
    for (target, profile) in [
        (NativeTarget::windows_x64(), TargetProfile::WindowsX64),
        (NativeTarget::windows_arm64(), TargetProfile::WindowsArm64),
    ] {
        let complete = kernel32_import_image(target, profile, "ExitProcess");
        let mut missing = complete.clone();
        missing.import_program.imports.clear();
        let error = install_import_thunks(&mut missing, 3).unwrap_err();
        assert_native_refusal(&error, NativeRefusalKind::ImageRelocationOrLayoutFailed);
        assert!(missing.memory.text.is_empty());

        let mut substituted = complete.clone();
        substituted.import_program.imports[0].identity = kernel32_locator(profile, "GetLastError");
        assert_native_refusal(
            &install_import_thunks(&mut substituted, 3).unwrap_err(),
            NativeRefusalKind::ImageRelocationOrLayoutFailed,
        );

        let mut changed_effects = complete;
        changed_effects.import_program.imports[0]
            .body
            .resources
            .effects = calling_conventions::StateEffectsEvidence::empty();
        let thunks = install_import_thunks(&mut changed_effects, 3).unwrap();
        assert_native_refusal(
            &validate_import_thunk_footprints(&changed_effects, &thunks).unwrap_err(),
            NativeRefusalKind::ImageRelocationOrLayoutFailed,
        );
    }
}

#[test]
fn mutated_import_thunk_opcode_rejects_final_validation() {
    for (target, profile) in [
        (NativeTarget::windows_x64(), TargetProfile::WindowsX64),
        (NativeTarget::windows_arm64(), TargetProfile::WindowsArm64),
    ] {
        let mut image = kernel32_import_image(target, profile, "ExitProcess");
        let thunks = install_import_thunks(&mut image, 3).expect("valid KERNEL32 import");
        image.memory.text[0] ^= 0xff;

        let diagnostic = validate_import_thunk_footprints(&image, &thunks)
            .expect_err("mutated PE thunk opcode must reject");
        assert_native_refusal(
            &diagnostic,
            NativeRefusalKind::ImageRelocationOrLayoutFailed,
        );
    }
}

#[test]
fn arm64_import_thunk_loads_its_iat_slot_through_x16() {
    let mut image = image_with_normalized_import(
        NativeTarget::windows_arm64(),
        ForeignLocatorCandidate::PeByName {
            library: b"kernel32.dll".to_vec(),
            export: b"Sleep".to_vec(),
        },
    );
    let thunks = install_import_thunks(&mut image, 3).expect("Windows ARM64 name import");
    assert_eq!(image.executable_regions[0].byte_count, 12);
    let table = build_import_table(&thunks, 0x3000).expect("valid import table");
    let layout = image::FinalImageLayout {
        text_address: crate::constants::IMAGE_BASE + 0x1000,
        data_address: 0,
        bss_address: 0,
    };
    super::patch_import_thunks(&mut image, &layout, &thunks, &table).expect("in range");
    validate_import_thunk_footprints(&image, &thunks).expect("canonical ARM64 thunk");
    // The IAT slot sits in .rdata at RVA 0x3000 + its table offset: two
    // pages after the thunk's page.
    let slot = 0x3000 + table.iat_table_offsets[0] as u32;
    assert_eq!(slot & 0xfff, slot - 0x3000);
    assert_eq!(
        read_u32(&image.memory.text, 0),
        0xd000_0010,
        "adrp x16, +2 pages"
    );
    assert_eq!(
        read_u32(&image.memory.text, 4),
        0xf940_0210 | (((slot & 0xfff) / 8) << 10)
    );
    assert_eq!(read_u32(&image.memory.text, 8), 0xd61f_0200, "br x16");

    image.memory.text[8] = 0xc0;
    assert!(
        validate_import_thunk_footprints(&image, &thunks)
            .unwrap_err()
            .message
            .contains("canonical slot branch")
    );
}

#[test]
fn lookup_and_address_tables_start_on_eight_byte_boundaries() {
    for libraries in 1..=3usize {
        let thunks = (0..libraries)
            .map(|index| PeImportThunk {
                symbol: format!("import{index}").into(),
                library: format!("library{index}.dll").into_bytes(),
                lookup: PeImportLookup::ByOrdinal(1),
                text_offset: index * 12,
            })
            .collect::<Vec<_>>();
        let table = build_import_table(&thunks, 0x3000).expect("valid import table");
        assert!(table.iat_table_offsets.iter().all(|offset| offset % 8 == 0));
        assert_eq!(table.iat_rva % 8, 0);
    }
}

#[test]
fn arm64_import_thunk_rejects_misaligned_text_before_installation() {
    let sleep_locator = || ForeignLocatorCandidate::PeByName {
        library: b"kernel32.dll".to_vec(),
        export: b"Sleep".to_vec(),
    };
    let mut aligned = image_with_normalized_import(NativeTarget::windows_arm64(), sleep_locator());
    aligned.memory.text.extend_from_slice(&[0u8; 4]);
    let thunks = install_import_thunks(&mut aligned, 3).expect("4-byte aligned ARM64 .text");
    assert_eq!(thunks[0].text_offset, 4);

    let mut misaligned =
        image_with_normalized_import(NativeTarget::windows_arm64(), sleep_locator());
    misaligned.memory.text.extend_from_slice(&[0u8; 3]);
    let error = install_import_thunks(&mut misaligned, 3)
        .expect_err("misaligned ARM64 .text must refuse thunk installation");
    assert_native_refusal(&error, NativeRefusalKind::ImageRelocationOrLayoutFailed);
    assert!(error.message.contains("instruction-aligned"));
    assert_eq!(
        misaligned.memory.text.len(),
        3,
        "rejection must precede thunk mutation"
    );
    assert!(misaligned.executable_regions.is_empty());
}

#[test]
fn windows_imports_stay_on_their_own_architecture() {
    for (locator_target, image_target) in [
        (NativeTarget::windows_x64(), NativeTarget::windows_arm64()),
        (NativeTarget::windows_arm64(), NativeTarget::windows_x64()),
    ] {
        let mut crossed = image_with_normalized_import(
            locator_target,
            ForeignLocatorCandidate::PeByName {
                library: b"kernel32.dll".to_vec(),
                export: b"Sleep".to_vec(),
            },
        );
        crossed.target = image_target;
        assert!(
            install_import_thunks(&mut crossed, 3)
                .unwrap_err()
                .message
                .contains("not applicable")
        );
    }
}

#[test]
fn no_host_target_emits_no_import_directory() {
    let table = build_import_table(&[], 0x3000).expect("empty import table");
    assert!(table.bytes.is_empty());
    assert!(table.iat_table_offsets.is_empty());
    assert_eq!(table.import_directory_rva, 0);
    assert_eq!(table.import_directory_size, 0);
    assert_eq!(table.iat_rva, 0);
    assert_eq!(table.iat_size, 0);
}

#[test]
fn hosted_target_still_builds_a_directory() {
    let thunks = vec![
        by_name_thunk("ExitProcess", b"KERNEL32.dll", 0),
        by_name_thunk("GetStdHandle", b"KERNEL32.dll", 6),
    ];
    let table = build_import_table(&thunks, 0x3000).expect("valid import table");
    assert!(!table.bytes.is_empty());
    assert_eq!(table.iat_table_offsets.len(), 2);
    assert_eq!(table.import_directory_rva, 0x3000);
    assert!(table.import_directory_size > 0);
    assert!(table.iat_size > 0);
}

#[test]
fn binding_carried_library_beats_the_catalog() {
    let thunks = vec![by_name_thunk("abs", b"msvcrt.dll", 0)];
    let table = build_import_table(&thunks, 0x3000).expect("valid import table");
    assert!(
        contains_bytes(&table.bytes, b"msvcrt.dll"),
        "import table should name the binding's DLL"
    );
    assert!(
        !contains_bytes(&table.bytes, b"KERNEL32.dll"),
        "catalog default must not leak in when the binding names a library"
    );
}

fn image_with_normalized_import(
    target: NativeTarget,
    candidate: ForeignLocatorCandidate,
) -> FinalImage {
    let profile = if target == NativeTarget::windows_arm64() {
        TargetProfile::WindowsArm64
    } else {
        TargetProfile::WindowsX64
    };
    let locator =
        normalize_foreign_locator(candidate, profile).expect("valid normalized PE locator");
    let symbol_name = format!("__omega_foreign_import_{:x}", locator.identity_digest());
    image_with_import(
        target,
        &symbol_name,
        FinalImageImportPlan::Normalized(locator.into()),
    )
}

#[test]
fn normalized_pe_name_emits_exact_non_utf8_coordinates_without_symbol_reconstruction() {
    for target in [NativeTarget::windows_x64(), NativeTarget::windows_arm64()] {
        let mut image = image_with_normalized_import(
            target,
            ForeignLocatorCandidate::PeByName {
                library: b"raw\xff.dll".to_vec(),
                export: b"entry\xfe".to_vec(),
            },
        );
        let thunks = install_import_thunks(&mut image, 3).expect("Windows PE import");
        assert_eq!(thunks.len(), 1);
        assert_eq!(thunks[0].library, b"raw\xff.dll");
        assert_eq!(
            thunks[0].lookup,
            PeImportLookup::ByName(b"entry\xfe".to_vec())
        );

        let table = build_import_table(&thunks, 0x3000).expect("valid import table");
        assert!(contains_bytes(&table.bytes, b"raw\xff.dll"));
        assert!(contains_bytes(&table.bytes, b"entry\xfe"));
        assert!(
            !contains_bytes(&table.bytes, b"__omega_foreign_import_"),
            "object-local labels must not become physical PE lookup bytes"
        );
    }
}

#[test]
fn normalized_pe_ordinal_sets_ordinal_flag_in_both_lookup_tables() {
    for target in [NativeTarget::windows_x64(), NativeTarget::windows_arm64()] {
        let mut image = image_with_normalized_import(
            target,
            ForeignLocatorCandidate::PeByOrdinal {
                library: b"ordinals.dll".to_vec(),
                ordinal: 17,
            },
        );
        let thunks = install_import_thunks(&mut image, 3).expect("Windows ordinal import");
        let table = build_import_table(&thunks, 0x3000).expect("valid import table");
        let ilt_offset = read_u32(&table.bytes, 0) as usize - 0x3000;
        let iat_offset = read_u32(&table.bytes, 16) as usize - 0x3000;
        let expected = super::IMAGE_ORDINAL_FLAG64 | 17;
        assert_eq!(read_u64(&table.bytes, ilt_offset), expected);
        assert_eq!(read_u64(&table.bytes, iat_offset), expected);
        assert!(contains_bytes(&table.bytes, b"ordinals.dll"));
    }
}

#[test]
fn locator_mutation_changes_pe_import_bytes_and_target_drift_rejects_before_installation() {
    for target in [NativeTarget::windows_x64(), NativeTarget::windows_arm64()] {
        let make_table = |export: &[u8]| {
            let mut image = image_with_normalized_import(
                target,
                ForeignLocatorCandidate::PeByName {
                    library: b"exact.dll".to_vec(),
                    export: export.to_vec(),
                },
            );
            let thunks = install_import_thunks(&mut image, 3).expect("Windows name import");
            build_import_table(&thunks, 0x3000)
                .expect("valid import table")
                .bytes
        };
        assert_ne!(make_table(b"entry_a"), make_table(b"entry_b"));

        let mut missing = image_with_import(target, "missing-plan", FinalImageImportPlan::None);
        let diagnostic = install_import_thunks(&mut missing, 3)
            .expect_err("an import symbol without retained coordinates must reject");
        assert_native_refusal(&diagnostic, NativeRefusalKind::PeImageEmissionFailed);
        assert!(
            diagnostic
                .message
                .contains("no retained physical import plan")
        );
        assert!(missing.memory.text.is_empty());
    }

    let mut uefi = image_with_normalized_import(
        NativeTarget::uefi_x64(),
        ForeignLocatorCandidate::PeByOrdinal {
            library: b"forbidden.dll".to_vec(),
            ordinal: 9,
        },
    );
    let diagnostic = install_import_thunks(&mut uefi, 10)
        .expect_err("Windows imports must not leak into a UEFI PE image");
    assert_native_refusal(&diagnostic, NativeRefusalKind::PeImageEmissionFailed);
    assert!(diagnostic.message.contains("not applicable"));
    assert!(
        uefi.memory.text.is_empty(),
        "rejection must precede thunk mutation"
    );
}

#[test]
fn build_import_table_rejects_rva_overflow() {
    let thunks = vec![by_name_thunk("ExitProcess", b"KERNEL32.dll", 0)];
    let diagnostic = build_import_table(&thunks, u32::MAX - 16)
        .expect_err("import table exceeding 32-bit RVA space must reject");
    assert_native_refusal(&diagnostic, NativeRefusalKind::PeImageEmissionFailed);
    assert!(diagnostic.message.contains("32-bit PE address space"));
}

#[test]
fn efi_subsystems_reject_component_imports() {
    let component =
        target::NormalizedComponentLocator::new(TargetProfile::WindowsX64, [1u8; 32], [2u8; 32])
            .expect("valid component locator");
    for subsystem in 10..=12 {
        let mut image = image_with_import(
            NativeTarget::windows_x64(),
            "component_import",
            FinalImageImportPlan::Normalized(target::NormalizedImportLocator::Component(
                component.clone(),
            )),
        );
        let diagnostic = install_import_thunks(&mut image, subsystem)
            .expect_err("EFI subsystem must reject PE component DLL imports");
        assert_native_refusal(&diagnostic, NativeRefusalKind::PeImageEmissionFailed);
        assert!(diagnostic.message.contains("not applicable"));
        assert!(
            image.memory.text.is_empty(),
            "rejection must precede thunk mutation"
        );
    }
}
