# M26 Engineering Blueprint — Dynamic Linking & Multi-DLL / Shared-Component Native Emitters

## 1. Dynamic ELF64 & `ET_DYN` Shared Component (`.so`) — `elf64.omg`, `elf64_arm64.omg`
- `ElfLinkSpec` (<= 3 KiB: 32 imports, 32 exports, 2048B string pool) writes to M20's `@mutable ImageView` + reusable 80 KiB slab.
- Dynamic `ET_EXEC` emits 5 Phdrs (`PT_INTERP`, `PT_LOAD[0..2]`, `PT_DYNAMIC`), `.dynstr`, `.dynsym`, `.hash`, `.gnu.hash` (DJB2 bloom/chain), `.gnu.version`, `.gnu.version_r` (`Elf64_Verneed`/`Vernaux`), `.rela.plt` (`R_X86_64_JUMP_SLOT=7` / `R_AARCH64_JUMP_SLOT=1026`), `.got.plt`, and 16B PLT stubs (x86-64 / ARM64 `adrp/ldr/add/br`) with call-site patching.
- `ET_DYN` `.so` emits 4 Phdrs (no `PT_INTERP`), `e_entry = 0`, and exports in `.dynsym`/`.gnu.hash`.

## 2. Dynamic Mach-O ARM64 & `MH_DYLIB` Shared Component (`.dylib`) — `macho64_arm64.omg`
- Align to 16 KiB pages; emit `__TEXT,__stubs` (12B `adrp/ldr/br x16`), `__DATA_CONST,__got` (8B `dyld_chained_ptr_64_bind`), and `__LINKEDIT` holding `LC_DYLD_CHAINED_FIXUPS` (`0x80000034`), `LC_DYLD_EXPORTS_TRIE` (`0x80000033`, ULEB128 trie), and `LC_CODE_SIGNATURE` (zero-page SHA-256 fast path).
- `MH_DYLIB` emits `LC_ID_DYLIB` (`@rpath/...`) and `LC_BUILD_VERSION`, without `__PAGEZERO`/`LC_MAIN`.

## 3. General PE32+ Multi-DLL Imports, Subsystems, Shared `.dll` & Callback Trampolines — `pe64.omg`, `pe64_arm64.omg`
- `PeLinkSpec` builds `PeByName`/`PeByOrdinal` (`1 << 63 | ordinal`) `.idata` across up to 8 DLLs (`kernel32.dll`, `ws2_32.dll`, `user32.dll`, `gdi32.dll`), 8B-aligned ILT/IAT, and x86-64 6B `FF 25` / ARM64 12B `adrp/ldr/br x16` thunks.
- Support subsystems `PE_SUBSYS_GUI = 2`, `PE_SUBSYS_CONSOLE = 3`, `PE_SUBSYS_EFI_APP = 10` (0 imports, >= 128 KiB stack, `.reloc`).
- Shared `.dll` sets `IMAGE_FILE_DLL` (`0x2022`), `DllMain` returning `1`, and `DataDirectory[0]` `IMAGE_EXPORT_DIRECTORY` with sorted `AddressOfNames`.
- Emit callback trampolines (`emit_callback_trampoline_x64` 24B, `emit_callback_trampoline_arm64` 20B) with 16B alignment and budget checks.

## 4. Test Suite (`source/application/m26_test.omg`, 10 Positive/Negative Twin Groups)
- G1–G3: ELF64 x64, ARM64, `ET_DYN` `.so`; G4–G5: Mach-O ARM64, `MH_DYLIB` `.dylib` with ULEB128 export-trie round-trip and SHA-256 checks; G6–G9: PE32+ x64/ARM64 multi-DLL imports, GUI/UEFI subsystems, sorted `.dll` exports; G10: callback trampolines, determinism.
