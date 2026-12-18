// Apple `<mach-o/loader.h>` record sizes, base address, and header flag bits
// shared between container layout planning and load-command writers.

pub(crate) const MACHO_EXECUTABLE_BASE: u64 = 0x1_0000_0000; // 4 GiB `__PAGEZERO` guard ceiling.
pub(super) const MACHO_HEADER_SIZE: usize = 32; // sizeof(mach_header_64)
pub(crate) const MACHO_SEGMENT_COMMAND_SIZE: usize = 72; // sizeof(segment_command_64)
pub(crate) const MACHO_SECTION_SIZE: usize = 80; // sizeof(section_64)
pub(crate) const MACHO_LOAD_DYLINKER_COMMAND_SIZE: usize = 32; // dylinker_command + "/usr/lib/dyld\0" padded to 8
pub(crate) const MACHO_UUID_COMMAND_SIZE: usize = 24; // sizeof(uuid_command)
pub(crate) const MACHO_MAIN_COMMAND_SIZE: usize = 24; // sizeof(entry_point_command)
pub(crate) const MACHO_EXECUTABLE_BUILD_VERSION_COMMAND_SIZE: usize = 32; // build_version_command + 1 build_tool_version
pub(crate) const MACHO_DYLD_INFO_COMMAND_SIZE: usize = 48; // sizeof(dyld_info_command)
pub(crate) const MACHO_SYMTAB_COMMAND_SIZE: usize = 24; // sizeof(symtab_command)
pub(crate) const MACHO_DYSYMTAB_COMMAND_SIZE: usize = 80; // sizeof(dysymtab_command)
pub(crate) const MACHO_CODE_SIGNATURE_COMMAND_SIZE: usize = 16; // sizeof(linkedit_data_command)
pub(crate) const MACHO_HEADER_FLAGS_NOUNDEFS: u32 = 0x1; // MH_NOUNDEFS
pub(crate) const MACHO_HEADER_FLAGS_DYLDLINK: u32 = 0x4; // MH_DYLDLINK
pub(crate) const MACHO_HEADER_FLAGS_TWOLEVEL: u32 = 0x80; // MH_TWOLEVEL
pub(crate) const MACHO_HEADER_FLAGS_PIE: u32 = 0x20_0000; // MH_PIE
