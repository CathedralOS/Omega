// Decodes and verifies AArch64 hosted receiver shims for Darwin, Linux, and Windows ARM64,
// checking stack switching, private RAM initialization, argument registers, observation writes,
// and fail-closed exit paths.

use super::super::{HostedEntryPartitions, invalid, recipe_index_for_runtime_position};
use diagnostics::Diagnostic;

pub(crate) fn validate(
    target: target::NativeTarget,
    bytes: &[u8],
    address: u64,
    selected_entry: u64,
    bss: u64,
    partitions: HostedEntryPartitions,
    recipes: &[target_vocabulary::program_entry::EntryRamFacts],
    exit_address: Option<u64>,
) -> Result<(), Diagnostic> {
    let fail = || invalid(target);
    // Receiver output writes are Darwin and Linux system calls. A
    // Windows Unit entry switches stacks and exits through its import.
    if (target == target::NativeTarget::windows_arm64()) != exit_address.is_some() {
        return Err(fail());
    }
    let writes_by_system_call = [
        target::NativeTarget::macos_arm64(),
        target::NativeTarget::linux_arm64(),
    ]
    .contains(&target);
    if target != target::NativeTarget::windows_arm64() && !writes_by_system_call
        || !writes_by_system_call && !recipes.is_empty()
    {
        return Err(fail());
    }
    let (chunks, remainder) = bytes.as_chunks::<4>();
    if !remainder.is_empty() || !address.is_multiple_of(4) {
        return Err(fail());
    }
    let mut reader = Reader {
        words: ReaderWords::Chunks(chunks),
        position: 0,
        address,
        target,
    };
    let (continuation, stack_top, allocation) = super::expected_addresses(bss, partitions, &fail)?;
    reader.address(9, continuation)?;
    reader.exact(0x9100_03ea)?;
    reader.exact(0xa900_792a)?;
    reader.address(10, stack_top)?;
    reader.exact(0x9100_015f)?;
    // AAPCS64 passes up to 8 pointer arguments in x0..x7.
    if recipes.len() > 8 {
        return Err(fail());
    }
    let mut next = allocation;
    let mut residences = [(0u64, 0u64); 8];
    let mut observation_headers: [Vec<u8>; 8] = std::array::from_fn(|_| Vec::new());
    for (index, recipe) in recipes.iter().enumerate() {
        let alignment = recipe.alignment();
        if !alignment.is_power_of_two() {
            return Err(fail());
        }
        let original = next
            .checked_add(alignment - 1)
            .map(|value| value & !(alignment - 1))
            .ok_or_else(fail)?;
        let header = original
            .checked_add(recipe.contents().len() as u64)
            .ok_or_else(fail)?;
        let metadata = recipe.observation_header();
        next = header.checked_add(metadata.len() as u64).ok_or_else(fail)?;
        residences[index] = (original, header);
        observation_headers[index] = metadata;
        reader.initialize(original, recipe.contents())?;
    }
    for ordinal in 0..recipes.len() {
        let selected = recipe_index_for_runtime_position(recipes, ordinal).ok_or_else(fail)?;
        reader.address(ordinal as u32, residences[selected].0)?;
    }
    reader.call(selected_entry)?;
    for (index, recipe) in recipes.iter().enumerate() {
        let (original, header) = residences[index];
        let metadata = &observation_headers[index];
        reader.initialize(header, metadata)?;
        for (source, count) in [
            (header, metadata.len()),
            (original, recipe.contents().len()),
        ] {
            reader.exact(0xd280_0060)?; // Only the fresh runtime FD.
            reader.address(1, source)?;
            reader.count(2, count)?;
            if target == target::NativeTarget::macos_arm64() {
                reader.exact(0xd280_0090)?; // Darwin write: X16 = 4.
                reader.exact(0xd400_1001)?;
                reader.conditional_branch(2, 5)?; // Carry error, before CMP.
            } else {
                reader.exact(0xd280_0808)?; // Linux write: X8 = 64.
                reader.exact(0xd400_0001)?;
            }
            reader.count(9, count)?;
            reader.exact(0xeb09_001f)?;
            reader.conditional_branch(0, 5)?; // Full write skips failure only.
            reader.exact(0xd280_1900)?; // A failed observation exits 200.
            let exit = if target == target::NativeTarget::macos_arm64() {
                [0xd280_0030, 0xd400_1001, 0xd420_0000]
            } else {
                [0xd280_0bc8, 0xd400_0001, 0xd420_0000]
            };
            for word in exit {
                reader.exact(word)?;
            }
        }
    }
    reader.address(9, continuation)?;
    if let Some(exit) = exit_address {
        // Recover SP from scratch and reserve the Windows call area.
        for word in [0xf940_012a, 0xd101_015f, 0x5280_0000] {
            reader.exact(word)?;
        }
        reader.call(exit)?;
    } else {
        for word in [0xa940_792a, 0x9100_015f, 0x5280_0000] {
            reader.exact(word)?;
        }
        if target.object_format != target::ObjectFormat::Elf {
            // LC_MAIN takes the returned status.
            reader.exact(0xd65f_03c0)?;
        } else {
            for word in [0xd280_0bc8, 0xd400_0001, 0xd420_0000] {
                reader.exact(word)?; // ELF entry completes through exit_group(94).
            }
        }
    }
    if reader.position != chunks.len() {
        return Err(fail());
    }
    Ok(())
}

pub(in crate::entries::hosted_receiver) fn validate_windows_arm64(
    bytes: &[u8],
    address: u64,
    selected_entry: u64,
    output: &image::EmittedImageOutput,
    partitions: HostedEntryPartitions,
    recipes: &[target_vocabulary::program_entry::EntryRamFacts],
) -> Result<(), Diagnostic> {
    let rows = recipes
        .iter()
        .map(|recipe| WindowsArm64ReceiverRow {
            alignment: recipe.alignment(),
            contents: recipe.contents(),
            observation_header: recipe.observation_header(),
            runtime_position: recipe.input().runtime_position,
        })
        .collect::<Vec<_>>();
    validate_windows_arm64_rows(bytes, address, selected_entry, output, partitions, &rows)
}

struct WindowsArm64ReceiverRow<'a> {
    alignment: u64,
    contents: &'a [u8],
    observation_header: Vec<u8>,
    runtime_position: u32,
}

fn validate_windows_arm64_rows(
    bytes: &[u8],
    address: u64,
    selected_entry: u64,
    output: &image::EmittedImageOutput,
    partitions: HostedEntryPartitions,
    recipes: &[WindowsArm64ReceiverRow<'_>],
) -> Result<(), Diagnostic> {
    use machine_code::hosted_entry::{
        HOSTED_OBSERVATION_FAILURE_EXIT_CODE, WINDOWS_OBSERVATION_GENERIC_WRITE,
        WINDOWS_OBSERVATION_OPEN_EXISTING, WINDOWS_OBSERVATION_PIPE_BUFFER_BYTES,
        WINDOWS_OBSERVATION_PIPE_ENV,
    };
    let target = target::NativeTarget::windows_arm64();
    let fail = || invalid(target);
    if recipes.is_empty() || recipes.len() > 8 {
        return Err(fail());
    }
    let (chunks, remainder) = bytes.as_chunks::<4>();
    if !remainder.is_empty() || !address.is_multiple_of(4) {
        return Err(fail());
    }
    // The Windows ARM64 failure tail is 7 words: `mov w0, #200; adrp+add x9, saved;
    // ldr x10, [x9]; mov sp, x10; ldp fp, lr, [sp], #16; ret`.
    let failed_word = chunks.len().checked_sub(7).ok_or_else(fail)?;
    let failure_address = address
        .checked_add((failed_word as u64).checked_mul(4).ok_or_else(fail)?)
        .ok_or_else(fail)?;
    let (saved, stack_top, receiver) =
        super::expected_addresses(output.final_image_layout.bss_address, partitions, &fail)?;
    let imports = super::windows_receiver_import_addresses(target, output, &fail)?;
    let mut reader = Reader {
        words: ReaderWords::Chunks(chunks),
        position: 0,
        address,
        target,
    };
    // Save loader FP/LR, record saved SP at Scratch[0], open 256-byte observer frame.
    reader.exact(0xa9bf_7bfd)?;
    reader.exact(0x9100_03fd)?;
    reader.address(9, saved)?;
    for word in [0x9100_03ea, 0xf900_012a, 0xd104_03ff] {
        reader.exact(word)?;
    }
    // Write OMEGA_PRIVATE_OBSERVATION_PIPE\0 and call GetEnvironmentVariableA.
    for (index, byte) in WINDOWS_OBSERVATION_PIPE_ENV.iter().enumerate() {
        reader.exact(0x5280_000a | (u32::from(*byte) << 5))?;
        reader.exact(0x3900_03ea | (((64 + index) as u32) << 10))?;
    }
    for word in [
        0x9101_03e0,
        0x9101_83e1,
        0x5280_0002 | (WINDOWS_OBSERVATION_PIPE_BUFFER_BYTES << 5),
    ] {
        reader.exact(word)?;
    }
    reader.call(imports[0])?;
    reader.exact(0x7100_001f)?;
    reader.failure(0x1, failure_address)?;
    reader.exact(0x7100_001f | (WINDOWS_OBSERVATION_PIPE_BUFFER_BYTES << 10))?;
    reader.failure(0x3, failure_address)?;
    // Call CreateFileA(lpBuffer, GENERIC_WRITE, 0, NULL, OPEN_EXISTING, 0, NULL).
    for word in [
        0x9101_83e0,
        0x52a0_0001 | ((WINDOWS_OBSERVATION_GENERIC_WRITE >> 16) << 5),
        0x5280_0002,
        0xd280_0003,
        0x5280_0004 | (WINDOWS_OBSERVATION_OPEN_EXISTING << 5),
        0x5280_0005,
        0xd280_0006,
    ] {
        reader.exact(word)?;
    }
    reader.call(imports[1])?;
    reader.exact(0xb100_041f)?;
    reader.failure(0x1, failure_address)?;
    // Save pipe HANDLE into Scratch[8] and switch to the disjoint owned BSS stack.
    reader.address(9, saved)?;
    reader.exact(0xf900_0520)?;
    reader.address(10, stack_top)?;
    reader.exact(0x9100_015f)?;
    let mut end = receiver;
    let mut residences = [(0u64, 0u64); 8];
    for (index, recipe) in recipes.iter().enumerate() {
        let alignment = recipe.alignment;
        if !alignment.is_power_of_two() {
            return Err(fail());
        }
        let original = end
            .checked_add(alignment - 1)
            .map(|value| value & !(alignment - 1))
            .ok_or_else(fail)?;
        let header = original
            .checked_add(recipe.contents.len() as u64)
            .ok_or_else(fail)?;
        end = header
            .checked_add(recipe.observation_header.len() as u64)
            .ok_or_else(fail)?;
        residences[index] = (original, header);
        reader.initialize(original, recipe.contents)?;
    }
    if end
        != output
            .final_image_layout
            .bss_address
            .checked_add(partitions.end_offset)
            .ok_or_else(fail)?
    {
        return Err(fail());
    }
    for ordinal in 0..recipes.len() {
        let selected = recipes
            .iter()
            .position(|recipe| recipe.runtime_position as usize == ordinal)
            .ok_or_else(fail)?;
        reader.address(ordinal as u32, residences[selected].0)?;
    }
    reader.call(selected_entry)?;
    // Restore the loader stack with a 64-byte Win32 observer frame.
    reader.address(9, saved)?;
    reader.exact(0xf940_012a)?;
    reader.exact(0xd101_015f)?;
    for (recipe, &(original, header)) in recipes.iter().zip(&residences[..recipes.len()]) {
        let metadata = &recipe.observation_header;
        reader.initialize(header, metadata)?;
        for (source, count) in [(header, metadata.len()), (original, recipe.contents.len())] {
            reader.address(9, saved)?;
            reader.exact(0xf940_0520)?;
            reader.address(1, source)?;
            reader.count(2, count)?;
            reader.exact(0x9100_c3e3)?;
            reader.exact(0xd280_0004)?;
            reader.call(imports[2])?;
            reader.exact(0x7100_001f)?;
            reader.failure(0x1, failure_address)?;
            reader.count(10, count)?;
            reader.exact(0xb940_33e9)?;
            reader.exact(0x6b0a_013f)?;
            reader.failure(0x0, failure_address)?;
        }
    }
    for import in &imports[3..] {
        reader.address(9, saved)?;
        reader.exact(0xf940_0520)?;
        reader.call(*import)?;
        reader.exact(0x7100_001f)?;
        reader.failure(0x1, failure_address)?;
    }
    reader.exact(0x5280_0000)?;
    reader.exact(0x1400_0002)?;
    if reader.position != failed_word {
        return Err(fail());
    }
    reader.exact(0x5280_0000 | (HOSTED_OBSERVATION_FAILURE_EXIT_CODE << 5))?;
    reader.address(9, saved)?;
    for word in [0xf940_012a, 0x9100_015f, 0xa8c1_7bfd, 0xd65f_03c0] {
        reader.exact(word)?;
    }
    if reader.position != chunks.len() {
        return Err(fail());
    }
    Ok(())
}

enum ReaderWords<'a> {
    Chunks(&'a [[u8; 4]]),
    #[cfg(test)]
    Words(&'a [u32]),
}

struct Reader<'a> {
    words: ReaderWords<'a>,
    position: usize, // Next 32-bit instruction word index.
    address: u64,    // Virtual address of word 0; must be 4-byte aligned.
    target: target::NativeTarget,
}
impl Reader<'_> {
    fn take(&mut self) -> Result<u32, Diagnostic> {
        let word = match self.words {
            ReaderWords::Chunks(chunks) => {
                chunks.get(self.position).copied().map(u32::from_le_bytes)
            }
            #[cfg(test)]
            ReaderWords::Words(words) => words.get(self.position).copied(),
        }
        .ok_or_else(|| invalid(self.target))?;
        self.position += 1;
        Ok(word)
    }
    fn pc(&self) -> Result<u64, Diagnostic> {
        self.address
            .checked_add(
                (self.position as u64)
                    .checked_mul(4)
                    .ok_or_else(|| invalid(self.target))?,
            )
            .ok_or_else(|| invalid(self.target))
    }
    fn exact(&mut self, expected: u32) -> Result<(), Diagnostic> {
        if self.take()? != expected {
            return Err(invalid(self.target));
        }
        Ok(())
    }
    // Verifies an `ADRP Xd, page` + `ADD Xd, Xd, #pageoff` pair: `immhi` (bits 23..5) and
    // `immlo` (bits 30..29) form a 21-bit signed page offset from `pc & !0xfff`.
    fn address(&mut self, register: u32, expected: u64) -> Result<(), Diagnostic> {
        let target = self.target;
        let fail = || invalid(target);
        let pc = self.pc()?;
        let page = self.take()?;
        let add = self.take()?;
        if page & 0x9f00_001f != 0x9000_0000 | register
            || add & 0xffc0_03ff != 0x9100_0000 | (register << 5) | register
        {
            return Err(fail());
        }
        let immediate = ((page >> 5) & 0x7ffff) << 2 | ((page >> 29) & 3);
        let signed_pages = (i64::from(immediate) << 43) >> 43;
        let actual = (pc & !0xfff)
            .checked_add_signed(signed_pages * 4096)
            .and_then(|value| value.checked_add(u64::from((add >> 10) & 0xfff)));
        if actual != Some(expected) {
            return Err(fail());
        }
        Ok(())
    }
    fn initialize(&mut self, original: u64, bytes: &[u8]) -> Result<(), Diagnostic> {
        self.address(9, original)?;
        for byte in bytes {
            let immediate = self.take()?;
            if immediate & 0xffe0_001f != 0x5280_000a
                || (immediate >> 5) & 0xffff != u32::from(*byte)
            {
                return Err(invalid(self.target));
            }
            self.exact(0x3900_012a)?; // Store W10 to current original byte.
            self.exact(0x9100_0529)?; // Advance exactly one byte, no gap or alias.
        }
        Ok(())
    }
    // Verifies a `MOVZ Xd, #low` + `MOVK Xd, #high, LSL #16` pair for 32-bit byte counts.
    fn count(&mut self, register: u32, expected: usize) -> Result<(), Diagnostic> {
        let low = self.take()?;
        let high = self.take()?;
        if low & 0xffe0_001f != 0xd280_0000 | register
            || high & 0xffe0_001f != 0xf2a0_0000 | register
            || u64::from(((low >> 5) & 0xffff) | (((high >> 5) & 0xffff) << 16)) != expected as u64
        {
            return Err(invalid(self.target));
        }
        Ok(())
    }
    fn conditional_branch(&mut self, condition: u32, distance: i64) -> Result<(), Diagnostic> {
        let word = self.take()?;
        if word & 0xff00_001f != 0x5400_0000 | condition
            || ((i64::from((word >> 5) & 0x7ffff) << 45) >> 45) != distance
        {
            return Err(invalid(self.target));
        }
        Ok(())
    }
    fn call(&mut self, expected: u64) -> Result<(), Diagnostic> {
        let pc = self.pc()?;
        let word = self.take()?;
        if word & 0xfc00_0000 != 0x9400_0000
            || pc.checked_add_signed(((i64::from(word & 0x03ff_ffff) << 38) >> 38) * 4)
                != Some(expected)
        {
            return Err(invalid(self.target));
        }
        Ok(())
    }
    fn failure(&mut self, skip_condition: u32, failure: u64) -> Result<(), Diagnostic> {
        self.conditional_branch(skip_condition, 2)?;
        let pc = self.pc()?;
        let branch = self.take()?;
        if branch & 0xfc00_0000 != 0x1400_0000
            || pc.checked_add_signed(((i64::from(branch & 0x03ff_ffff) << 38) >> 38) * 4)
                != Some(failure)
        {
            return Err(invalid(self.target));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
