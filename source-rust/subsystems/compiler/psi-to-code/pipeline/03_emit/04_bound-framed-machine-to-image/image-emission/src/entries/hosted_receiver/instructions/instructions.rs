// We decode and verify the final linked machine code of hosted receiver shims across all
// supported targets: Linux/Unix x86-64 directly in `validate_x86_64`, Darwin/Linux/Windows
// AArch64 in `aarch64`, and Windows x86-64 in `windows_x86_64`.
//
// Each validator walks the emitted shim bytes against the resolved BSS continuation/stack/RAM
// addresses, the selected body entry address, and (on Windows) the resolved `ImportThunk`
// addresses, rejecting any altered instruction, register, address, or fail-closed exit path.

mod aarch64;
mod windows_x86_64;

pub(crate) use aarch64::validate as validate_aarch64;
pub(super) use aarch64::validate_windows_arm64;
pub(super) use windows_x86_64::validate as validate_windows_x86_64;

use diagnostics::Diagnostic;

use super::{HostedEntryPartitions, invalid, recipe_index_for_runtime_position};

pub(in crate::entries) fn resolve_import_thunk_addresses<R, const N: usize>(
    regions: &[R],
    text_address: u64,
    names: &[String; N],
    invalid: &impl Fn() -> Diagnostic,
    fields: impl Fn(&R) -> (image::FinalExecutableRegionOrigin, &str, usize),
) -> Result<[u64; N], Diagnostic> {
    let mut found = [None; N];
    for region in regions {
        let (origin, symbol, section_offset) = fields(region);
        if origin != image::FinalExecutableRegionOrigin::ImportThunk {
            continue;
        }
        for (slot, name) in found.iter_mut().zip(names.iter()) {
            if symbol == *name {
                if slot.is_some() {
                    return Err(invalid());
                }
                *slot = Some(
                    text_address
                        .checked_add(section_offset as u64)
                        .ok_or_else(invalid)?,
                );
            }
        }
    }
    let mut addresses = [0u64; N];
    for (slot, resolved) in addresses.iter_mut().zip(found) {
        *slot = resolved.ok_or_else(invalid)?;
    }
    Ok(addresses)
}

fn windows_receiver_import_addresses(
    target: target::NativeTarget,
    output: &image::EmittedImageOutput,
    invalid: &impl Fn() -> Diagnostic,
) -> Result<[u64; machine_code::hosted_entry::WINDOWS_RECEIVER_IMPORTS.len()], Diagnostic> {
    let locators = machine_code::hosted_entry::windows_receiver_import_locators(target)
        .map_err(|_| invalid())?;
    let names = std::array::from_fn(|index| {
        native_object::normalized_foreign_import_symbol_name(&locators[index])
    });
    resolve_import_thunk_addresses(
        &output.executable_regions.regions,
        output.final_image_layout.text_address,
        &names,
        invalid,
        |region| (region.origin, region.symbol.as_ref(), region.section_offset),
    )
}

fn expected_addresses(
    bss_address: u64,
    partitions: HostedEntryPartitions,
    invalid: &impl Fn() -> Diagnostic,
) -> Result<(u64, u64, u64), Diagnostic> {
    Ok((
        bss_address
            .checked_add(partitions.saved_continuation_offset)
            .ok_or_else(invalid)?,
        bss_address
            .checked_add(partitions.stack_offset)
            .and_then(|value| value.checked_add(partitions.stack_byte_count))
            .ok_or_else(invalid)?,
        bss_address
            .checked_add(partitions.allocation_offset)
            .ok_or_else(invalid)?,
    ))
}

fn rip_relative(bytes: &[u8], address: u64, field: usize) -> Option<u64> {
    let field_address = address.checked_add(field as u64)?;
    let displacement = bytes
        .get(field..field.checked_add(4)?)
        .and_then(|bytes| <[u8; 4]>::try_from(bytes).ok())
        .map(i32::from_le_bytes)?;
    field_address
        .checked_add(4)?
        .checked_add_signed(i64::from(displacement))
}

pub(super) fn validate_x86_64(
    bytes: &[u8],
    address: u64,
    selected_entry: u64,
    bss_address: u64,
    partitions: HostedEntryPartitions,
    private_entry_ram: &[target_vocabulary::program_entry::EntryRamFacts],
) -> Result<(), Diagnostic> {
    let invalid = || invalid(target::NativeTarget::linux_x64());
    let (continuation, stack_top, receiver) =
        expected_addresses(bss_address, partitions, &invalid)?;
    if bytes.get(0..3) != Some(&[0x48, 0x89, 0x25])
        || bytes.get(7..10) != Some(&[0x48, 0x8d, 0x25])
        || rip_relative(bytes, address, 3) != Some(continuation)
        || rip_relative(bytes, address, 10) != Some(stack_top)
    {
        return Err(invalid());
    }
    // System V AMD64 passes up to 6 pointer arguments in registers (rdi, rsi, rdx, rcx, r8, r9).
    const MAX_X86_64_RECEIVER_RECIPES: usize = 6;
    if private_entry_ram.len() > MAX_X86_64_RECEIVER_RECIPES {
        return Err(invalid());
    }
    let mut offset = 14;
    let mut end = receiver;
    let mut residences = [(0u64, 0u64); MAX_X86_64_RECEIVER_RECIPES];
    let mut headers: [Vec<u8>; MAX_X86_64_RECEIVER_RECIPES] = std::array::from_fn(|_| Vec::new());
    for (recipe_index, recipe) in private_entry_ram.iter().enumerate() {
        let alignment = recipe.alignment();
        if !alignment.is_power_of_two() {
            return Err(invalid());
        }
        let start = end
            .checked_add(alignment - 1)
            .map(|value| value & !(alignment - 1))
            .ok_or_else(invalid)?;
        let header = start
            .checked_add(recipe.contents().len() as u64)
            .ok_or_else(invalid)?;
        let header_bytes = recipe.observation_header();
        end = header
            .checked_add(header_bytes.len() as u64)
            .ok_or_else(invalid)?;
        residences[recipe_index] = (start, header);
        headers[recipe_index] = header_bytes;
        for (index, byte) in recipe.contents().iter().enumerate() {
            // `mov byte ptr [rip + disp32], imm8` (0xc6 0x05) has a 1-byte immediate after disp32,
            // so RIP at execution is `field + 5` (1 byte past `rip_relative`'s `field + 4`).
            if bytes.get(offset..offset + 2) != Some(&[0xc6, 0x05])
                || bytes.get(offset + 6) != Some(byte)
                || rip_relative(bytes, address, offset + 2).and_then(|target| target.checked_add(1))
                    != start.checked_add(index as u64)
            {
                return Err(invalid());
            }
            offset += 7;
        }
    }
    if end
        != bss_address
            .checked_add(partitions.end_offset)
            .ok_or_else(invalid)?
    {
        return Err(invalid());
    }
    let argument_encodings = [
        (0x48, 0x3d),
        (0x48, 0x35),
        (0x48, 0x15),
        (0x48, 0x0d),
        (0x4c, 0x05),
        (0x4c, 0x0d),
    ];
    let count = private_entry_ram.len();
    for (ordinal, &(rex, modrm)) in argument_encodings[..count].iter().enumerate() {
        let index =
            recipe_index_for_runtime_position(private_entry_ram, ordinal).ok_or_else(invalid)?;
        let expected = residences[index].0;
        if bytes.get(offset..offset + 3) != Some(&[rex, 0x8d, modrm])
            || rip_relative(bytes, address, offset + 3) != Some(expected)
        {
            return Err(invalid());
        }
        offset += 7;
    }
    if bytes.get(offset) != Some(&0xe8)
        || rip_relative(bytes, address, offset + 1) != Some(selected_entry)
    {
        return Err(invalid());
    }
    offset += 5;
    for ((recipe, &(original, header_address)), header) in private_entry_ram
        .iter()
        .zip(&residences[..count])
        .zip(&headers[..count])
    {
        for (index, byte) in header.iter().enumerate() {
            if bytes.get(offset..offset + 2) != Some(&[0xc6, 0x05])
                || bytes.get(offset + 6) != Some(byte)
                || rip_relative(bytes, address, offset + 2).and_then(|target| target.checked_add(1))
                    != header_address.checked_add(index as u64)
            {
                return Err(invalid());
            }
            offset += 7;
        }
        for (source, length) in [
            (header_address, header.len()),
            (original, recipe.contents().len()),
        ] {
            // 46-byte fail-closed write: `write(3, source, length)` (`rax=1`, `rdi=3`),
            // `cmp rax, length; je +14; exit_group(200); ud2`.
            let chunk = bytes.get(offset..offset + 46).ok_or_else(invalid)?;
            let length_bytes = (length as u32).to_le_bytes();
            if chunk[0..10] != [0xb8, 1, 0, 0, 0, 0xbf, 3, 0, 0, 0]
                || chunk[10..13] != [0x48, 0x8d, 0x35]
                || rip_relative(bytes, address, offset + 13) != Some(source)
                || chunk[17] != 0xba
                || chunk[18..22] != length_bytes
                || chunk[22..26] != [0x0f, 0x05, 0x48, 0x3d]
                || chunk[26..30] != length_bytes
                || chunk[30..46]
                    != [
                        0x74, 14, 0xbf, 200, 0, 0, 0, 0xb8, 0xe7, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b,
                    ]
            {
                return Err(invalid());
            }
            offset += 46;
        }
    }
    if bytes.get(offset..) != Some(&[0x31, 0xff, 0xb8, 0xe7, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b]) {
        return Err(invalid());
    }
    Ok(())
}

#[cfg(test)]
mod import_lookup_tests {
    use super::resolve_import_thunk_addresses;
    use diagnostics::Diagnostic;
    use image::FinalExecutableRegionOrigin;

    type Row = (FinalExecutableRegionOrigin, &'static str, usize);

    fn invalid() -> Diagnostic {
        Diagnostic::error("invalid")
    }

    fn fields(row: &Row) -> (FinalExecutableRegionOrigin, &str, usize) {
        (row.0, row.1, row.2)
    }

    #[test]
    fn resolves_all_import_thunks_in_single_pass_and_rejects_missing_or_duplicates() {
        let names = ["imp_a".to_string(), "imp_b".to_string()];
        let regions: [Row; 3] = [
            (FinalExecutableRegionOrigin::CompilerFunction, "imp_a", 0),
            (FinalExecutableRegionOrigin::ImportThunk, "imp_b", 32),
            (FinalExecutableRegionOrigin::ImportThunk, "imp_a", 16),
        ];
        assert_eq!(
            resolve_import_thunk_addresses(&regions, 0x1000, &names, &invalid, fields).unwrap(),
            [0x1010, 0x1020]
        );

        let missing: [Row; 1] = [(FinalExecutableRegionOrigin::ImportThunk, "imp_a", 16)];
        assert!(
            resolve_import_thunk_addresses(&missing, 0x1000, &names, &invalid, fields).is_err()
        );

        let duplicate: [Row; 3] = [
            (FinalExecutableRegionOrigin::ImportThunk, "imp_a", 16),
            (FinalExecutableRegionOrigin::ImportThunk, "imp_a", 24),
            (FinalExecutableRegionOrigin::ImportThunk, "imp_b", 32),
        ];
        assert!(
            resolve_import_thunk_addresses(&duplicate, 0x1000, &names, &invalid, fields).is_err()
        );
    }
}
