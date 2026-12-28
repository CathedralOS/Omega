// Unit tests for ELF64 dynamic table generation, GNU hash vectors, insertion-order independence, and `.gnu.version_r` grouping.

use super::{build_dynamic_import_tables, derive_shared_import_contents, gnu_hash};
use crate::image_elf::imports::canonical_referenced_imports;
use crate::image_elf::test_support::{
    IMPORTS, dynamic_import_inputs, import_with_text_relocations,
};
use target::TargetProfile;

#[test]
fn gnu_hash_matches_known_vectors() {
    assert_eq!(gnu_hash(b""), 0x0000_1505);
    assert_eq!(gnu_hash(b"printf"), 0x156b_2bb8);
    assert_eq!(gnu_hash(b"exit"), 0x7c96_7e3f);
}

#[test]
fn pure_component_import_tables_have_no_version_needs_and_use_unversioned_index() {
    let profile = TargetProfile::LinuxX64;
    let mut image = crate::image_elf::test_support::import_image(profile, 8, 2);
    let locator =
        target::NormalizedComponentLocator::for_image(profile, b"component bytes", [7; 32])
            .expect("exact component locator");
    image.memory.text[0] = 0xe8;
    import_with_text_relocations(
        &mut image,
        "__omega_component",
        image::FinalImageImportPlan::Normalized(locator.into()),
        &[1],
    );
    let imports = canonical_referenced_imports(&image).unwrap();
    let tables = build_dynamic_import_tables(&imports, b"/lib64/ld-linux-x86-64.so.2").unwrap();
    assert!(tables.contents.verneed.is_empty());
    assert_eq!(tables.contents.versym, [0, 1]);
    assert_eq!(tables.contents.needed.len(), 1);
}

#[test]
fn dynamic_tables_deduplicate_and_ignore_import_insertion_order() {
    let profile = TargetProfile::LinuxX64;
    let (forward_img, forward_interp, forward_imports) =
        dynamic_import_inputs(profile, &IMPORTS, "__omega_fwd_", "valid", "valid");
    let reversed = [IMPORTS[2], IMPORTS[1], IMPORTS[0]];
    let (reverse_img, reverse_interp, reverse_imports) =
        dynamic_import_inputs(profile, &reversed, "__omega_rev_", "valid", "valid");
    let forward_tables =
        build_dynamic_import_tables(&forward_imports, forward_interp.interpreter_path()).unwrap();
    let reverse_tables =
        build_dynamic_import_tables(&reverse_imports, reverse_interp.interpreter_path()).unwrap();
    assert_eq!(forward_tables.dynstr(), reverse_tables.dynstr());
    assert_eq!(forward_tables.dynsym, reverse_tables.dynsym);
    assert_eq!(forward_tables.sysv_hash, reverse_tables.sysv_hash);
    assert_eq!(forward_tables.gnu_hash, reverse_tables.gnu_hash);
    assert_eq!(forward_tables.versym, reverse_tables.versym);
    assert_eq!(forward_tables.verneed, reverse_tables.verneed);
    assert_eq!(
        forward_tables.contents.needed,
        reverse_tables.contents.needed
    );
    assert_eq!(forward_tables.contents.verneed.len(), 2);
    assert_eq!(forward_tables.contents.needed.len(), 2);
    let _ = (forward_img, reverse_img);
}

#[test]
fn shared_import_contents_handles_empty_imports() {
    let contents = derive_shared_import_contents(&[]).unwrap();
    assert_eq!(contents.dynstr, [0]);
    assert_eq!(contents.dynsym.len(), 1);
    assert_eq!(contents.versym, [0]);
    assert!(contents.verneed.is_empty());
    assert!(contents.needed.is_empty());
    assert_eq!(contents.sysv_hash.bucket_count, 1);
    assert_eq!(contents.sysv_hash.chain_count, 1);
}

#[test]
fn interleaved_imports_share_one_version_per_provider_and_name() {
    use crate::image_elf::test_support::ImportFixture;
    let mut imports = [
        ImportFixture {
            object: b"libc.so.6",
            symbol: b"strlen",
            version: b"GLIBC_2.2.5",
            instruction_offsets: &[0],
        },
        ImportFixture {
            object: b"libffi.so.8",
            symbol: b"ffi_call",
            version: b"LIBFFI_BASE_8.0",
            instruction_offsets: &[16],
        },
        ImportFixture {
            object: b"libc.so.6",
            symbol: b"dlopen",
            version: b"GLIBC_2.34",
            instruction_offsets: &[28],
        },
        ImportFixture {
            object: b"libc.so.6",
            symbol: b"dlsym",
            version: b"GLIBC_2.34",
            instruction_offsets: &[44],
        },
    ];
    // Two Elf64_Verneed groups. The first skips its header and two
    // auxiliaries to reach the second group at byte 48.
    let expected: [u8; 80] = [
        1, 0, 2, 0, 62, 0, 0, 0, 16, 0, 0, 0, 48, 0, 0, 0, 117, 26, 105, 9, 0, 0, 2, 0, 1, 0, 0, 0,
        16, 0, 0, 0, 180, 145, 150, 6, 0, 0, 3, 0, 13, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 72, 0, 0,
        0, 16, 0, 0, 0, 0, 0, 0, 0, 160, 234, 209, 0, 0, 0, 4, 0, 24, 0, 0, 0, 0, 0, 0, 0,
    ];
    for _ in 0..2 {
        let (_image, interpreter, requests) = dynamic_import_inputs(
            TargetProfile::LinuxX64,
            &imports,
            "__omega_versions_",
            "valid",
            "valid",
        );
        let tables =
            build_dynamic_import_tables(&requests, interpreter.interpreter_path()).unwrap();
        // Null symbol, dlopen, dlsym, ffi_call, strlen.
        assert_eq!(tables.contents.versym, [0, 3, 3, 4, 2]);
        assert_eq!(tables.contents.verneed.len(), 2);
        assert_eq!(tables.verneed, expected);
        imports.reverse();
    }
}
