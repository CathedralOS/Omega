// We serialize the 64-bit Mach-O header and load-command table for both
// `MH_EXECUTE` executables and `MH_DYLIB` shared components. Every command
// writer emits the exact byte width accounted for in
// `file_layout::plan::plan_macho_container` and verified on replay by
// `loader_mapping::validate_macho_container_mapping`.
//
// Submodules partition the table by role: `header` writes `mach_header_64` and
// `LC_UUID`; `segments` writes `__PAGEZERO`, `__TEXT`, `__DATA`, and
// `__LINKEDIT`; `dynamic_linking` writes `LC_LOAD_DYLINKER`, `LC_MAIN`,
// `LC_BUILD_VERSION`, `LC_LOAD_DYLIB`, and `LC_ID_DYLIB`; and `linkedit`
// writes `LC_DYLD_INFO_ONLY`, `LC_DYLD_EXPORTS_TRIE`, `LC_SYMTAB`,
// `LC_DYSYMTAB`, and `LC_CODE_SIGNATURE`.

mod dynamic_linking;

mod header;

mod linkedit;

mod segments;

pub(crate) use dynamic_linking::{
    MachoDylib, write_macho_executable_build_version_command, write_macho_id_dylib_command,
    write_macho_load_dylib_command, write_macho_load_dylinker_command, write_macho_main_command,
};
pub(crate) use header::{
    derive_macho_uuid, write_macho_dylib_header, write_macho_executable_header,
    write_macho_uuid_command,
};
pub(crate) use linkedit::{
    write_macho_code_signature_command, write_macho_dyld_info_command,
    write_macho_dysymtab_command, write_macho_exports_trie_command, write_macho_symtab_command,
};
pub(crate) use segments::{
    write_macho_executable_data_segment, write_macho_executable_text_segment,
    write_macho_linkedit_segment, write_macho_pagezero_segment,
};
