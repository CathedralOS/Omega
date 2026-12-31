// Synthesize and verify the single-binary hosted cohort test dispatcher across all
// six hosted native targets (Linux, macOS, and Windows on x86-64 and AArch64).
//
// A cohort of two or more registered native tests compiles into one shared executable
// whose entry shim reads the decimal entry index from `OMEGA_COHORT_ENTRY`, erases that
// selector from the process environment before guest execution, optionally switches onto
// a guarded Linux mapped stack, calls `entries[index]` via a position-independent 32-bit
// relative offset table, and exits cleanly. Missing, malformed, overflowing, or
// out-of-range selectors fail closed with `COHORT_DISPATCH_FAILURE_EXIT_CODE` (200).

use crate::entries::hosted_unit_entry::{self, EntryShim, EntrySurface, PreparedEntry};
use crate::hosted_program;
use diagnostics::Diagnostic;
use machine_code::hosted_entry::{
    COHORT_DISPATCH_FAILURE_EXIT_CODE, COHORT_ENTRY_ENV_NAME, COHORT_ENTRY_ENV_PREFIX, LinuxStack,
    windows_cohort_import_locators,
};
use native_object::{
    ObjectPlan, ObjectSymbolHandle, RelocationKind, RelocationOrigin, RelocationPlan,
    RelocationRecord, SectionKind,
};
use semantic_vocabulary::MachineId;
use target::{Architecture, NativeTarget, ObjectFormat};

const ENTRY_SYMBOL_NAME: &str = "omega_hosted_cohort_entry";
const WINDOWS_ENV_BUFFER_BYTES: u32 = 24;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HostedCohortDispatch {
    pub entries: Vec<MachineId>,
    pub max_known_stack_bytes: u64,
    pub linux_stack: Option<LinuxStack>,
    pub windows_imports: Option<machine_code::import_code::EncodedImportProgram>,
}

impl HostedCohortDispatch {
    pub fn linux_stack_mapping_bytes(&self) -> u64 {
        match self.linux_stack {
            Some(LinuxStack::Mapped { mapping_bytes }) => mapping_bytes,
            Some(LinuxStack::Initial) | None => 0,
        }
    }
}

fn invalid(reason: &str) -> Diagnostic {
    Diagnostic::error(format!("hosted cohort entry: {reason}"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
}

fn is_supported_hosted_target(target: NativeTarget) -> bool {
    target == NativeTarget::windows_x64()
        || target == NativeTarget::windows_arm64()
        || target == NativeTarget::linux_x64()
        || target == NativeTarget::linux_arm64()
        || target == NativeTarget::macos_x64()
        || target == NativeTarget::macos_arm64()
}

pub fn bind_hosted_cohort_dispatch(
    artifact: &mut crate::ObjectArtifact,
    dispatch: HostedCohortDispatch,
) -> Result<(), Diagnostic> {
    if artifact.hosted_entry.is_some()
        || artifact.physical_entry.is_some()
        || artifact.cohort_dispatch.is_some()
    {
        return Err(invalid(
            "cohort dispatch requires an object without another bound entry",
        ));
    }
    if !is_supported_hosted_target(artifact.target) {
        return Err(invalid("target has no hosted cohort dispatch contract"));
    }
    if dispatch.entries.len() < 2 || u32::try_from(dispatch.entries.len()).is_err() {
        return Err(invalid(
            "shared cohort dispatch requires at least two entries within u32 bounds",
        ));
    }
    for &machine in &dispatch.entries {
        if artifact.function_on_machine(machine).is_none()
            || !artifact.is_free_unit_machine(machine)?
        {
            return Err(invalid(
                "every cohort entry must be a compiled free Unit machine",
            ));
        }
    }
    match artifact.target.object_format {
        ObjectFormat::Coff => {
            if dispatch.linux_stack.is_some() {
                return Err(invalid(
                    "Windows cohort dispatch cannot carry a Linux stack",
                ));
            }
            let Some(imports) = &dispatch.windows_imports else {
                return Err(invalid("Windows cohort dispatch requires kernel32 imports"));
            };
            if artifact
                .target
                .loader_stack_supply_bytes(dispatch.max_known_stack_bytes)
                .is_none()
            {
                return Err(invalid("Windows cohort stack reserve overflows"));
            }
            std::sync::Arc::make_mut(&mut artifact.imports)
                .join(imports)
                .map_err(invalid)?;
        }
        ObjectFormat::Elf => {
            if dispatch.windows_imports.is_some() {
                return Err(invalid(
                    "Linux cohort dispatch cannot carry Windows imports",
                ));
            }
            match dispatch.linux_stack {
                Some(LinuxStack::Initial) => {}
                Some(LinuxStack::Mapped { mapping_bytes })
                    if mapping_bytes > LinuxStack::GUARD
                        && mapping_bytes.is_multiple_of(LinuxStack::GUARD)
                        && mapping_bytes <= i64::MAX as u64 => {}
                Some(LinuxStack::Mapped { .. }) | None => {
                    return Err(invalid("Linux cohort dispatch has an invalid stack plan"));
                }
            }
        }
        ObjectFormat::MachO => {
            if dispatch.windows_imports.is_some() || dispatch.linux_stack.is_some() {
                return Err(invalid(
                    "macOS cohort dispatch cannot carry Windows imports or Linux stack plans",
                ));
            }
            let Some(platform) = artifact
                .profile
                .and_then(target::TargetProfile::macho_platform)
            else {
                return Err(invalid(
                    "Mach-O cohort dispatch requires an Apple deployment profile",
                ));
            };
            if artifact
                .target
                .macho_stack_size_for_platform(dispatch.max_known_stack_bytes, platform)
                .is_none()
            {
                return Err(invalid("macOS cohort stack reserve overflows"));
            }
        }
        ObjectFormat::WasmModule | ObjectFormat::WasmComponent | ObjectFormat::AlphaTape => {
            return Err(invalid("target has no hosted cohort dispatch contract"));
        }
    }
    artifact.cohort_dispatch = Some(dispatch);
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ImportCallFixup {
    offset_in_shim: usize,
    import_slot: usize,
    kind: RelocationKind,
}

struct EncodedCohortShim {
    bytes: Vec<u8>,
    import_calls: Vec<ImportCallFixup>,
}

struct PreparedCohortShim {
    object: ObjectPlan,
    shim_bytes: Vec<u8>,
    relocations: RelocationPlan,
    shim: EntryShim,
    import_symbols: Vec<ObjectSymbolHandle>,
    import_calls: Vec<ImportCallFixup>,
}

fn prepare_shim(
    artifact: &crate::ObjectArtifact,
) -> Result<Option<PreparedCohortShim>, Diagnostic> {
    let Some(dispatch) = &artifact.cohort_dispatch else {
        return Ok(None);
    };
    if artifact.hosted_entry.is_some()
        || artifact.physical_entry.is_some()
        || !is_supported_hosted_target(artifact.target)
        || dispatch.entries.len() < 2
    {
        return Err(invalid("cohort artifact lost its hosted dispatch contract"));
    }
    let start = artifact.text_bytes.len();
    if artifact.target.architecture == Architecture::Aarch64 && !start.is_multiple_of(4) {
        return Err(invalid("AArch64 cohort shim start is not 4-byte aligned"));
    }
    let mut entry_offsets = Vec::with_capacity(dispatch.entries.len());
    for &machine in &dispatch.entries {
        if !artifact.is_free_unit_machine(machine)? {
            return Err(invalid("cohort entry lost its free Unit calling contract"));
        }
        let function = artifact
            .function_on_machine(machine)
            .ok_or_else(|| invalid("cohort entry function is missing from text"))?;
        entry_offsets.push(function.text_offset);
    }
    let encoded =
        encode_dispatch_shim(artifact.target, start, &entry_offsets, dispatch.linux_stack)?;
    let mut object = (*artifact.object).clone();
    let import_symbols = if artifact.target.object_format == ObjectFormat::Coff {
        let locators = windows_cohort_import_locators(artifact.target).map_err(invalid)?;
        locators
            .iter()
            .map(|locator| hosted_program::install_import(&mut object, locator))
            .collect()
    } else {
        Vec::new()
    };
    let (symbol, offset) = hosted_unit_entry::install_entry_shim_metadata(
        &mut object,
        start,
        encoded.bytes.len(),
        ENTRY_SYMBOL_NAME,
        &|| invalid("entry text section is missing"),
    )?;
    let mut relocations = (*artifact.relocations).clone();
    for call in &encoded.import_calls {
        let destination = *import_symbols
            .get(call.import_slot)
            .ok_or_else(|| invalid("cohort import call references missing import slot"))?;
        relocations.push_record(RelocationRecord {
            origin: RelocationOrigin::Materialization {
                object_symbol_handle: symbol,
            },
            section: SectionKind::Text,
            offset: offset
                .checked_add(call.offset_in_shim)
                .ok_or_else(|| invalid("cohort import relocation offset overflows"))?,
            byte_width: 4,
            symbol_handle: destination,
            addend: 0,
            kind: call.kind,
        });
    }
    Ok(Some(PreparedCohortShim {
        object,
        shim_bytes: encoded.bytes,
        relocations,
        shim: EntrySurface::HostedCohort.shim(symbol, offset),
        import_symbols,
        import_calls: encoded.import_calls,
    }))
}

pub(crate) fn prepare(
    artifact: &crate::ObjectArtifact,
) -> Result<Option<PreparedEntry>, Diagnostic> {
    let Some(prepared) = prepare_shim(artifact)? else {
        return Ok(None);
    };
    let mut text = Vec::with_capacity(artifact.text_bytes.len() + prepared.shim_bytes.len());
    text.extend_from_slice(&artifact.text_bytes);
    text.extend_from_slice(&prepared.shim_bytes);
    Ok(Some(PreparedEntry {
        object: prepared.object,
        text,
        relocations: prepared.relocations,
        shim: prepared.shim,
    }))
}

pub(crate) fn validate(
    artifact: &crate::ObjectArtifact,
    object: &ObjectPlan,
    text: &[u8],
    relocations: &RelocationPlan,
    shim: &EntryShim,
    output: &image::EmittedImageOutput,
) -> Result<(), Diagnostic> {
    let expected = prepare_shim(artifact)?
        .ok_or_else(|| invalid("cohort shim validated without cohort dispatch binding"))?;
    let (symbol, offset) = expected.shim.symbol_offset();
    let form = hosted_unit_entry::unit_entry_form(artifact.target)
        .ok_or_else(|| invalid("target has no hosted entry form"))?;
    if *shim != expected.shim
        || *object != expected.object
        || *relocations != expected.relocations
        || text.get(..offset) != Some(artifact.text_bytes.as_slice())
        || text.get(offset..) != Some(expected.shim_bytes.as_slice())
        || !hosted_unit_entry::unique_region(
            object,
            symbol,
            offset,
            expected.shim_bytes.len(),
            output,
        )
    {
        return Err(invalid(
            "cohort entry shim metadata, bytes, or relocations changed",
        ));
    }
    let linked = output
        .final_text_bytes
        .get(offset..offset + expected.shim_bytes.len())
        .ok_or_else(|| invalid("linked cohort shim span is outside final text"))?;
    if !(form.header_check)(output, offset, linked) {
        return Err(invalid(form.header_error));
    }
    if expected.import_calls.is_empty() {
        if linked != expected.shim_bytes.as_slice() {
            return Err(invalid("POSIX cohort shim bytes changed at link"));
        }
        return Ok(());
    }
    // On Windows PE, only the 4-byte relative call fields of the kernel32 import calls
    // may change during linking, and every call field must point to its exact import thunk.
    let mut masked_linked = linked.to_vec();
    let mut masked_expected = expected.shim_bytes.clone();
    for call in &expected.import_calls {
        let field_end = call
            .offset_in_shim
            .checked_add(4)
            .ok_or_else(|| invalid("import call field overflows shim"))?;
        let slice_linked = masked_linked
            .get_mut(call.offset_in_shim..field_end)
            .ok_or_else(|| invalid("import call field is outside linked shim"))?;
        let slice_expected = masked_expected
            .get_mut(call.offset_in_shim..field_end)
            .ok_or_else(|| invalid("import call field is outside expected shim"))?;
        slice_linked.fill(0);
        slice_expected.fill(0);
        let import_symbol = *expected
            .import_symbols
            .get(call.import_slot)
            .ok_or_else(|| invalid("import call slot out of range"))?;
        let name = native_object::object_symbol_name(object, import_symbol);
        let mut thunks = output.executable_regions.regions.iter().filter(|region| {
            region.origin == image::FinalExecutableRegionOrigin::ImportThunk
                && region.symbol.as_ref() == name
        });
        let thunk = thunks
            .next()
            .filter(|_| thunks.next().is_none())
            .ok_or_else(|| invalid("expected a unique Windows import thunk for cohort shim"))?;
        let absolute_field = offset
            .checked_add(call.offset_in_shim)
            .ok_or_else(|| invalid("import call absolute offset overflows"))?;
        image::validate_relative_relocation_target(
            call.kind,
            &output.final_text_bytes,
            absolute_field,
            0,
            thunk.section_offset as u64,
        )?;
    }
    if masked_linked != masked_expected {
        return Err(invalid("Windows cohort shim instructions changed at link"));
    }
    Ok(())
}

fn encode_dispatch_shim(
    target: NativeTarget,
    shim_start: usize,
    entry_offsets: &[usize],
    linux_stack: Option<LinuxStack>,
) -> Result<EncodedCohortShim, Diagnostic> {
    let entry_count =
        u32::try_from(entry_offsets.len()).map_err(|_| invalid("cohort entry count overflows"))?;
    if target == NativeTarget::windows_x64() {
        encode_windows_x86_64(shim_start, entry_offsets, entry_count)
    } else if target == NativeTarget::linux_x64() {
        encode_posix_x86_64(shim_start, entry_offsets, entry_count, true, linux_stack)
    } else if target == NativeTarget::macos_x64() {
        encode_posix_x86_64(shim_start, entry_offsets, entry_count, false, None)
    } else if target == NativeTarget::windows_arm64() {
        encode_windows_arm64(shim_start, entry_offsets, entry_count)
    } else if target == NativeTarget::linux_arm64() {
        encode_posix_arm64(shim_start, entry_offsets, entry_count, true, linux_stack)
    } else if target == NativeTarget::macos_arm64() {
        encode_posix_arm64(shim_start, entry_offsets, entry_count, false, None)
    } else {
        Err(invalid("target has no hosted cohort dispatch encoder"))
    }
}

struct X86Emitter {
    bytes: Vec<u8>,
    fail_jumps: Vec<usize>,
    import_calls: Vec<ImportCallFixup>,
}

impl X86Emitter {
    fn new() -> Self {
        Self {
            bytes: Vec::with_capacity(256),
            fail_jumps: Vec::new(),
            import_calls: Vec::new(),
        }
    }

    fn position(&self) -> usize {
        self.bytes.len()
    }

    fn emit(&mut self, slice: &[u8]) {
        self.bytes.extend_from_slice(slice);
    }

    fn emit_jcc_fail(&mut self, condition: u8) {
        self.bytes.extend_from_slice(&[0x0f, condition]);
        self.fail_jumps.push(self.position());
        self.bytes.extend_from_slice(&[0, 0, 0, 0]);
    }

    fn emit_lea_rip(&mut self, modrm: u8) -> usize {
        self.bytes.extend_from_slice(&[0x48, 0x8d, modrm]);
        let displacement_offset = self.position();
        self.bytes.extend_from_slice(&[0, 0, 0, 0]);
        displacement_offset
    }

    fn emit_call_import(&mut self, import_slot: usize) {
        self.bytes.push(0xe8);
        let displacement_offset = self.position();
        self.bytes.extend_from_slice(&[0, 0, 0, 0]);
        self.import_calls.push(ImportCallFixup {
            offset_in_shim: displacement_offset,
            import_slot,
            kind: RelocationKind::X86_64Relative32,
        });
    }

    fn emit_rel8_branch(&mut self, opcode: u8, target: usize) -> Result<(), Diagnostic> {
        let next_instruction_offset = self.position() + 2;
        let delta = i8::try_from(target as isize - next_instruction_offset as isize)
            .map_err(|_| invalid("x86-64 cohort short branch out of range"))?;
        self.bytes.extend_from_slice(&[opcode, delta as u8]);
        Ok(())
    }

    fn patch_rel32(&mut self, displacement_offset: usize, target: usize) -> Result<(), Diagnostic> {
        let next_instruction_offset = displacement_offset + 4;
        let delta = i32::try_from(target as isize - next_instruction_offset as isize)
            .map_err(|_| invalid("x86-64 cohort RIP-relative offset out of range"))?;
        self.bytes[displacement_offset..displacement_offset + 4]
            .copy_from_slice(&delta.to_le_bytes());
        Ok(())
    }

    fn patch_all_fail_jumps(&mut self, fail_label: usize) -> Result<(), Diagnostic> {
        let jumps = std::mem::take(&mut self.fail_jumps);
        for displacement_offset in jumps {
            self.patch_rel32(displacement_offset, fail_label)?;
        }
        Ok(())
    }

    fn align4(&mut self) {
        while !self.bytes.len().is_multiple_of(4) {
            self.bytes.push(0);
        }
    }

    fn append_dispatch_table(
        &mut self,
        shim_start: usize,
        entry_offsets: &[usize],
    ) -> Result<usize, Diagnostic> {
        self.align4();
        let table_in_shim = self.position();
        let table_text_offset = shim_start
            .checked_add(table_in_shim)
            .ok_or_else(|| invalid("cohort dispatch table offset overflows"))?;
        for &entry_offset in entry_offsets {
            let delta = i32::try_from(entry_offset as i128 - table_text_offset as i128)
                .map_err(|_| invalid("cohort entry exceeds ±2 GiB table reach"))?;
            self.bytes.extend_from_slice(&delta.to_le_bytes());
        }
        Ok(table_in_shim)
    }
}

fn encode_windows_x86_64(
    shim_start: usize,
    entry_offsets: &[usize],
    entry_count: u32,
) -> Result<EncodedCohortShim, Diagnostic> {
    let mut emitter = X86Emitter::new();
    // Windows x64 enters with rsp % 16 == 8. Sub 0x48 aligns rsp to 16 bytes,
    // leaving 32B Win64 shadow space at [rsp..rsp+32] and a 32B buffer at [rsp+32..rsp+64].
    emitter.emit(&[0x48, 0x83, 0xec, 0x48]); // sub rsp, 0x48
    let env_lea_get = emitter.emit_lea_rip(0x0d); // lea rcx, [rip + env_name]
    emitter.emit(&[0x48, 0x8d, 0x54, 0x24, 0x20]); // lea rdx, [rsp + 0x20]
    emitter.emit(&[0x41, 0xb8]); // mov r8d, WINDOWS_ENV_BUFFER_BYTES
    emitter.emit(&WINDOWS_ENV_BUFFER_BYTES.to_le_bytes());
    emitter.emit_call_import(0); // GetEnvironmentVariableA
    emitter.emit(&[0x85, 0xc0]); // test eax, eax
    emitter.emit_jcc_fail(0x84); // jz fail
    emitter.emit(&[0x83, 0xf8, WINDOWS_ENV_BUFFER_BYTES as u8]); // cmp eax, 24
    emitter.emit_jcc_fail(0x83); // jae fail

    // Parse strict decimal ASCII [rsp+0x20..+eax] into callee-saved rbx.
    emitter.emit(&[0x89, 0xc1]); // mov ecx, eax
    emitter.emit(&[0x48, 0x8d, 0x74, 0x24, 0x20]); // lea rsi, [rsp + 0x20]
    emitter.emit(&[0x31, 0xdb]); // xor ebx, ebx
    let parse_loop = emitter.position();
    emitter.emit(&[0x0f, 0xb6, 0x16]); // movzx edx, byte ptr [rsi]
    emitter.emit(&[0x83, 0xea, 0x30]); // sub edx, '0'
    emitter.emit(&[0x83, 0xfa, 0x09]); // cmp edx, 9
    emitter.emit_jcc_fail(0x87); // ja fail
    emitter.emit(&[0x48, 0x6b, 0xdb, 0x0a]); // imul rbx, rbx, 10
    emitter.emit_jcc_fail(0x80); // jo fail
    emitter.emit(&[0x48, 0x01, 0xd3]); // add rbx, rdx
    emitter.emit_jcc_fail(0x82); // jc fail
    emitter.emit(&[0x48, 0xff, 0xc6]); // inc rsi
    emitter.emit(&[0xff, 0xc9]); // dec ecx
    emitter.emit_rel8_branch(0x75, parse_loop)?; // jnz parse_loop

    // Bounds check rbx < entry_count.
    emitter.emit(&[0xb8]); // mov eax, entry_count
    emitter.emit(&entry_count.to_le_bytes());
    emitter.emit(&[0x48, 0x39, 0xc3]); // cmp rbx, rax
    emitter.emit_jcc_fail(0x83); // jae fail

    // Clear OMEGA_COHORT_ENTRY before entering the guest test body.
    let env_lea_clear = emitter.emit_lea_rip(0x0d); // lea rcx, [rip + env_name]
    emitter.emit(&[0x31, 0xd2]); // xor edx, edx (NULL)
    emitter.emit_call_import(1); // SetEnvironmentVariableA
    emitter.emit(&[0x85, 0xc0]); // test eax, eax
    emitter.emit_jcc_fail(0x84); // jz fail

    // Dispatch through the PC-relative signed 32-bit offset table.
    let table_lea = emitter.emit_lea_rip(0x05); // lea rax, [rip + table]
    emitter.emit(&[0x48, 0x63, 0x0c, 0x98]); // movsxd rcx, dword ptr [rax + rbx*4]
    emitter.emit(&[0x48, 0x01, 0xc8]); // add rax, rcx
    emitter.emit(&[0xff, 0xd0]); // call rax

    // Normal completion -> ExitProcess(0).
    emitter.emit(&[0x31, 0xc9]); // xor ecx, ecx
    emitter.emit_call_import(2); // ExitProcess
    emitter.emit(&[0x0f, 0x0b]); // ud2

    // Fail-closed selector error -> ExitProcess(200).
    let fail_label = emitter.position();
    emitter.emit(&[0xb9]); // mov ecx, 200
    emitter.emit(&COHORT_DISPATCH_FAILURE_EXIT_CODE.to_le_bytes());
    emitter.emit_call_import(2); // ExitProcess
    emitter.emit(&[0x0f, 0x0b]); // ud2

    emitter.align4();
    let env_label = emitter.position();
    emitter.emit(COHORT_ENTRY_ENV_NAME);
    let table_label = emitter.append_dispatch_table(shim_start, entry_offsets)?;

    emitter.patch_all_fail_jumps(fail_label)?;
    emitter.patch_rel32(env_lea_get, env_label)?;
    emitter.patch_rel32(env_lea_clear, env_label)?;
    emitter.patch_rel32(table_lea, table_label)?;

    Ok(EncodedCohortShim {
        bytes: emitter.bytes,
        import_calls: emitter.import_calls,
    })
}

fn encode_posix_x86_64(
    shim_start: usize,
    entry_offsets: &[usize],
    entry_count: u32,
    is_linux: bool,
    linux_stack: Option<LinuxStack>,
) -> Result<EncodedCohortShim, Diagnostic> {
    let mut emitter = X86Emitter::new();
    emitter.emit(&[0xfc]); // cld
    if is_linux {
        // Linux _start: [rsp] = argc, envp = rsp + 16 + argc * 8.
        emitter.emit(&[0x48, 0x8b, 0x04, 0x24]); // mov rax, [rsp]
        emitter.emit(&[0x4c, 0x8d, 0x54, 0xc4, 0x10]); // lea r10, [rsp + rax*8 + 0x10]
    } else {
        // macOS LC_MAIN: rdi=argc, rsi=argv, rdx=envp, rsp % 16 == 8.
        // push rbx saves callee-saved rbx and restores 16-byte stack alignment for `call rax`.
        emitter.emit(&[0x53]); // push rbx
        emitter.emit(&[0x49, 0x89, 0xd2]); // mov r10, rdx
    }

    // Scan envp pointers at [r10] for COHORT_ENTRY_ENV_PREFIX.
    let env_loop = emitter.position();
    emitter.emit(&[0x4d, 0x8b, 0x1a]); // mov r11, [r10]
    emitter.emit(&[0x4d, 0x85, 0xdb]); // test r11, r11
    emitter.emit_jcc_fail(0x84); // jz fail
    let prefix_lea = emitter.emit_lea_rip(0x35); // lea rsi, [rip + prefix]
    emitter.emit(&[0x4c, 0x89, 0xdf]); // mov rdi, r11
    emitter.emit(&[0xb9]); // mov ecx, prefix_len
    emitter.emit(&(COHORT_ENTRY_ENV_PREFIX.len() as u32).to_le_bytes());
    emitter.emit(&[0xf3, 0xa6]); // repe cmpsb
    let je_found_displacement = emitter.position() + 1;
    emitter.emit(&[0x74, 0x00]); // je found (patched below)
    emitter.emit(&[0x49, 0x83, 0xc2, 0x08]); // add r10, 8
    emitter.emit_rel8_branch(0xeb, env_loop)?; // jmp env_loop

    let found_label = emitter.position();
    let je_delta = i8::try_from(found_label as isize - (je_found_displacement + 1) as isize)
        .map_err(|_| invalid("x86-64 cohort found branch out of range"))?;
    emitter.bytes[je_found_displacement] = je_delta as u8;

    // Require at least one ASCII digit at [rdi] and parse until NUL.
    emitter.emit(&[0x0f, 0xb6, 0x17]); // movzx edx, byte ptr [rdi]
    emitter.emit(&[0x84, 0xd2]); // test dl, dl
    emitter.emit_jcc_fail(0x84); // jz fail
    emitter.emit(&[0x31, 0xdb]); // xor ebx, ebx
    let parse_loop = emitter.position();
    emitter.emit(&[0x83, 0xea, 0x30]); // sub edx, '0'
    emitter.emit(&[0x83, 0xfa, 0x09]); // cmp edx, 9
    emitter.emit_jcc_fail(0x87); // ja fail
    emitter.emit(&[0x48, 0x6b, 0xdb, 0x0a]); // imul rbx, rbx, 10
    emitter.emit_jcc_fail(0x80); // jo fail
    emitter.emit(&[0x48, 0x01, 0xd3]); // add rbx, rdx
    emitter.emit_jcc_fail(0x82); // jc fail
    emitter.emit(&[0x48, 0xff, 0xc7]); // inc rdi
    emitter.emit(&[0x0f, 0xb6, 0x17]); // movzx edx, byte ptr [rdi]
    emitter.emit(&[0x84, 0xd2]); // test dl, dl
    emitter.emit_rel8_branch(0x75, parse_loop)?; // jnz parse_loop

    // Bounds check rbx < entry_count.
    emitter.emit(&[0xb8]); // mov eax, entry_count
    emitter.emit(&entry_count.to_le_bytes());
    emitter.emit(&[0x48, 0x39, 0xc3]); // cmp rbx, rax
    emitter.emit_jcc_fail(0x83); // jae fail

    // Erase the matched envp entry by shifting remaining envp pointers down until NULL.
    let erase_loop = emitter.position();
    emitter.emit(&[0x49, 0x8b, 0x42, 0x08]); // mov rax, [r10 + 8]
    emitter.emit(&[0x49, 0x89, 0x02]); // mov [r10], rax
    emitter.emit(&[0x49, 0x83, 0xc2, 0x08]); // add r10, 8
    emitter.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
    emitter.emit_rel8_branch(0x75, erase_loop)?; // jnz erase_loop

    if let Some(LinuxStack::Mapped { mapping_bytes }) = linux_stack {
        encode_linux_mapped_stack_x86_64(mapping_bytes, &mut emitter.bytes);
    }

    // Dispatch through the PC-relative signed 32-bit offset table.
    let table_lea = emitter.emit_lea_rip(0x05); // lea rax, [rip + table]
    emitter.emit(&[0x48, 0x63, 0x0c, 0x98]); // movsxd rcx, dword ptr [rax + rbx*4]
    emitter.emit(&[0x48, 0x01, 0xc8]); // add rax, rcx
    emitter.emit(&[0xff, 0xd0]); // call rax

    if is_linux {
        emitter.emit(crate::hosted_loader::LINUX_X64_EXIT_ZERO);
    } else {
        emitter.emit(&[0x5b, 0x31, 0xc0, 0xc3]); // pop rbx; xor eax, eax; ret
    }

    let fail_label = emitter.position();
    if is_linux {
        emitter.emit(&[0xbf]); // mov edi, 200
        emitter.emit(&COHORT_DISPATCH_FAILURE_EXIT_CODE.to_le_bytes());
        emitter.emit(&[0xb8, 231, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b]); // mov eax, 231; syscall; ud2
    } else {
        emitter.emit(&[0x5b, 0xb8]); // pop rbx; mov eax, 200
        emitter.emit(&COHORT_DISPATCH_FAILURE_EXIT_CODE.to_le_bytes());
        emitter.emit(&[0xc3]); // ret
    }

    emitter.align4();
    let prefix_label = emitter.position();
    emitter.emit(COHORT_ENTRY_ENV_PREFIX);
    let table_label = emitter.append_dispatch_table(shim_start, entry_offsets)?;

    emitter.patch_all_fail_jumps(fail_label)?;
    emitter.patch_rel32(prefix_lea, prefix_label)?;
    emitter.patch_rel32(table_lea, table_label)?;

    Ok(EncodedCohortShim {
        bytes: emitter.bytes,
        import_calls: emitter.import_calls,
    })
}

#[rustfmt::skip]
fn encode_linux_mapped_stack_x86_64(mapping_bytes: u64, bytes: &mut Vec<u8>) {
    // Matches `encoding-and-layout`'s guarded Linux stack switch; preserves `rbx`.
    bytes.extend_from_slice(&[0x57, 0x56, 0x31, 0xff, 0x48, 0xbe]);
    bytes.extend_from_slice(&mapping_bytes.to_le_bytes());
    bytes.extend_from_slice(&[
        0xba, 3, 0, 0, 0,
        0x41, 0xba, 34, 0, 0, 0,
        0x49, 0xc7, 0xc0, 255, 255, 255, 255,
        0x45, 0x31, 0xc9,
        0xb8, 9, 0, 0, 0, 0x0f, 5,
        0x48, 0x3d, 1, 0xf0, 255, 255, 0x73, 33,
        0x4c, 0x8d, 0x14, 0x30,
        0x48, 0x89, 0xc7,
        0xbe, 0, 0, 1, 0, 0x31, 0xd2,
        0xb8, 10, 0, 0, 0, 0x0f, 5,
        0x48, 0x85, 0xc0, 0x75, 7,
        0x5e, 0x5f, 0x4c, 0x89, 0xd4,
        0xeb, 14,
        0xbf, 127, 0, 0, 0, 0xb8, 231, 0, 0, 0, 0x0f, 5, 0x0f, 0x0b,
    ]);
}

struct A64Emitter {
    words: Vec<u32>,
    fail_branches: Vec<usize>,
    import_calls: Vec<ImportCallFixup>,
}

impl A64Emitter {
    fn new() -> Self {
        Self {
            words: Vec::with_capacity(64),
            fail_branches: Vec::new(),
            import_calls: Vec::new(),
        }
    }

    fn position(&self) -> usize {
        self.words.len()
    }

    fn emit(&mut self, word: u32) {
        self.words.push(word);
    }

    fn emit_b_cond_fail(&mut self, condition: u32) {
        self.fail_branches.push(self.position());
        self.words.push(0x5400_0000 | (condition & 0xf));
    }

    fn emit_cbz_fail(&mut self, register: u32, is_64: bool) {
        self.fail_branches.push(self.position());
        let base = if is_64 { 0xb400_0000 } else { 0x3400_0000 };
        self.words.push(base | (register & 0x1f));
    }

    fn emit_cbnz_fail(&mut self, register: u32, is_64: bool) {
        self.fail_branches.push(self.position());
        let base = if is_64 { 0xb500_0000 } else { 0x3500_0000 };
        self.words.push(base | (register & 0x1f));
    }

    fn emit_adr(&mut self, register: u32) -> usize {
        let word_index = self.position();
        self.words.push(0x1000_0000 | (register & 0x1f));
        word_index
    }

    fn emit_bl_import(&mut self, import_slot: usize) {
        let word_index = self.position();
        self.words.push(0x9400_0000);
        self.import_calls.push(ImportCallFixup {
            offset_in_shim: word_index * 4,
            import_slot,
            kind: RelocationKind::Aarch64Branch26,
        });
    }

    fn patch_b19(&mut self, word_index: usize, target_word: usize) -> Result<(), Diagnostic> {
        let delta = target_word as isize - word_index as isize;
        if !(-(1 << 18)..(1 << 18)).contains(&delta) {
            return Err(invalid("AArch64 cohort conditional branch out of range"));
        }
        self.words[word_index] |= ((delta as u32) & 0x7ffff) << 5;
        Ok(())
    }

    fn patch_b26(&mut self, word_index: usize, target_word: usize) -> Result<(), Diagnostic> {
        let delta = target_word as isize - word_index as isize;
        if !(-(1 << 25)..(1 << 25)).contains(&delta) {
            return Err(invalid("AArch64 cohort branch out of range"));
        }
        self.words[word_index] |= (delta as u32) & 0x03ff_ffff;
        Ok(())
    }

    fn patch_adr(
        &mut self,
        word_index: usize,
        target_byte_offset: usize,
    ) -> Result<(), Diagnostic> {
        let delta = target_byte_offset as isize - (word_index * 4) as isize;
        if !(-(1 << 20)..(1 << 20)).contains(&delta) {
            return Err(invalid("AArch64 cohort ADR offset out of range"));
        }
        let immlo = ((delta & 3) as u32) << 29;
        let immhi = (((delta >> 2) & 0x7ffff) as u32) << 5;
        self.words[word_index] |= immlo | immhi;
        Ok(())
    }

    fn patch_all_fail_branches(&mut self, fail_word: usize) -> Result<(), Diagnostic> {
        let branches = std::mem::take(&mut self.fail_branches);
        for word_index in branches {
            self.patch_b19(word_index, fail_word)?;
        }
        Ok(())
    }

    fn emit_load_u32(&mut self, register: u32, value: u32) {
        self.emit(0x5280_0000 | ((value & 0xffff) << 5) | (register & 0x1f)); // movz wReg, #lo
        if value > 0xffff {
            self.emit(0x72a0_0000 | (((value >> 16) & 0xffff) << 5) | (register & 0x1f));
            // movk wReg, #hi, lsl #16
        }
    }

    fn into_bytes_with_literal_and_table(
        self,
        shim_start: usize,
        literal: &[u8],
        entry_offsets: &[usize],
        adr_literal_sites: &[usize],
        adr_table_site: usize,
    ) -> Result<EncodedCohortShim, Diagnostic> {
        let literal_byte_offset = self.words.len() * 4;
        let mut padded_literal = literal.to_vec();
        while !padded_literal.len().is_multiple_of(4) {
            padded_literal.push(0);
        }
        let table_byte_offset = literal_byte_offset + padded_literal.len();
        let mut emitter = self;
        for &site in adr_literal_sites {
            emitter.patch_adr(site, literal_byte_offset)?;
        }
        emitter.patch_adr(adr_table_site, table_byte_offset)?;
        let mut bytes = Vec::with_capacity(table_byte_offset + entry_offsets.len() * 4);
        for word in emitter.words {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        bytes.extend_from_slice(&padded_literal);
        let table_text_offset = shim_start
            .checked_add(table_byte_offset)
            .ok_or_else(|| invalid("AArch64 cohort dispatch table offset overflows"))?;
        for &entry_offset in entry_offsets {
            let delta = i32::try_from(entry_offset as i128 - table_text_offset as i128)
                .map_err(|_| invalid("cohort entry exceeds ±2 GiB table reach"))?;
            bytes.extend_from_slice(&delta.to_le_bytes());
        }
        Ok(EncodedCohortShim {
            bytes,
            import_calls: emitter.import_calls,
        })
    }
}

fn encode_windows_arm64(
    shim_start: usize,
    entry_offsets: &[usize],
    entry_count: u32,
) -> Result<EncodedCohortShim, Diagnostic> {
    let mut emitter = A64Emitter::new();
    // 48-byte frame: [sp..sp+16] saves FP/LR, [sp+16..sp+48] holds 32B env buffer.
    emitter.emit(0xa9bd_7bfd); // stp x29, x30, [sp, #-48]!
    emitter.emit(0x9100_03fd); // mov x29, sp

    let env_adr_get = emitter.emit_adr(0); // adr x0, env_name
    emitter.emit(0x9100_43e1); // add x1, sp, #16
    emitter.emit(0x5280_0002 | (WINDOWS_ENV_BUFFER_BYTES << 5)); // mov w2, #24
    emitter.emit_bl_import(0); // bl GetEnvironmentVariableA
    emitter.emit_cbz_fail(0, false); // cbz w0, fail
    emitter.emit(0x7100_001f | (WINDOWS_ENV_BUFFER_BYTES << 10)); // cmp w0, #24
    emitter.emit_b_cond_fail(2); // b.hs fail

    // Parse strict decimal ASCII [sp+16..+w0] into callee-saved x19.
    emitter.emit(0x2a00_03e9); // mov w9, w0
    emitter.emit(0x9100_43e1); // add x1, sp, #16
    emitter.emit(0xd280_0013); // mov x19, #0
    emitter.emit(0xd280_014b); // mov x11, #10
    let parse_loop = emitter.position();
    emitter.emit(0x3840_142c); // ldrb w12, [x1], #1
    emitter.emit(0x5100_c18c); // sub w12, w12, #48
    emitter.emit(0x7100_259f); // cmp w12, #9
    emitter.emit_b_cond_fail(8); // b.hi fail
    emitter.emit(0x9bcb_7e6e); // umulh x14, x19, x11
    emitter.emit_cbnz_fail(14, true); // cbnz x14, fail
    emitter.emit(0x9b0b_7e73); // mul x19, x19, x11
    emitter.emit(0xab0c_0273); // adds x19, x19, x12
    emitter.emit_b_cond_fail(2); // b.cs fail
    emitter.emit(0x7100_0529); // subs w9, w9, #1
    let bne_parse = emitter.position();
    emitter.emit(0x5400_0001); // b.ne parse_loop
    emitter.patch_b19(bne_parse, parse_loop)?;

    emitter.emit_load_u32(11, entry_count);
    emitter.emit(0xeb0b_027f); // cmp x19, x11
    emitter.emit_b_cond_fail(2); // b.hs fail

    // Clear OMEGA_COHORT_ENTRY before running guest test.
    let env_adr_clear = emitter.emit_adr(0); // adr x0, env_name
    emitter.emit(0xaa1f_03e1); // mov x1, xzr
    emitter.emit_bl_import(1); // bl SetEnvironmentVariableA
    emitter.emit_cbz_fail(0, false); // cbz w0, fail

    let table_adr = emitter.emit_adr(9); // adr x9, table
    emitter.emit(0xb8b3_792a); // ldrsw x10, [x9, x19, lsl #2]
    emitter.emit(0x8b0a_0129); // add x9, x9, x10
    emitter.emit(0xd63f_0120); // blr x9

    emitter.emit(0x5280_0000); // mov w0, #0
    emitter.emit_bl_import(2); // bl ExitProcess
    emitter.emit(0xd420_0000); // brk #0

    let fail_word = emitter.position();
    emitter.emit_load_u32(0, COHORT_DISPATCH_FAILURE_EXIT_CODE);
    emitter.emit_bl_import(2); // bl ExitProcess
    emitter.emit(0xd420_0000); // brk #0

    emitter.patch_all_fail_branches(fail_word)?;
    emitter.into_bytes_with_literal_and_table(
        shim_start,
        COHORT_ENTRY_ENV_NAME,
        entry_offsets,
        &[env_adr_get, env_adr_clear],
        table_adr,
    )
}

fn encode_posix_arm64(
    shim_start: usize,
    entry_offsets: &[usize],
    entry_count: u32,
    is_linux: bool,
    linux_stack: Option<LinuxStack>,
) -> Result<EncodedCohortShim, Diagnostic> {
    let mut emitter = A64Emitter::new();
    // On Linux keep index in callee-saved x19 (survives mapped stack syscalls);
    // on macOS keep index in caller-saved x15 so no callee-saved register needs saving.
    let index_register: u32 = if is_linux { 19 } else { 15 };
    if is_linux {
        emitter.emit(0xf940_03e9); // ldr x9, [sp] (argc)
        emitter.emit(0x9100_43ea); // add x10, sp, #16
        emitter.emit(0x8b09_0d4a); // add x10, x10, x9, lsl #3 (envp)
    } else {
        emitter.emit(0xa9bf_7bfd); // stp x29, x30, [sp, #-16]!
        emitter.emit(0x9100_03fd); // mov x29, sp
        emitter.emit(0xaa02_03ea); // mov x10, x2 (envp)
    }

    let env_loop = emitter.position();
    emitter.emit(0xf940_0141); // ldr x1, [x10]
    emitter.emit_cbz_fail(1, true); // cbz x1, fail
    let prefix_adr = emitter.emit_adr(11); // adr x11, prefix
    emitter.emit(0x5280_000c | ((COHORT_ENTRY_ENV_PREFIX.len() as u32) << 5)); // mov w12, #19
    let compare_loop = emitter.position();
    emitter.emit(0x3840_142d); // ldrb w13, [x1], #1
    emitter.emit(0x3840_156e); // ldrb w14, [x11], #1
    emitter.emit(0x6b0e_01bf); // cmp w13, w14
    let bne_next = emitter.position();
    emitter.emit(0x5400_0001); // b.ne env_next
    emitter.emit(0x7100_058c); // subs w12, w12, #1
    let bne_compare = emitter.position();
    emitter.emit(0x5400_0001); // b.ne compare_loop
    emitter.patch_b19(bne_compare, compare_loop)?;
    let branch_found = emitter.position();
    emitter.emit(0x1400_0000); // b found

    let env_next = emitter.position();
    emitter.patch_b19(bne_next, env_next)?;
    emitter.emit(0x9100_214a); // add x10, x10, #8
    let branch_env_loop = emitter.position();
    emitter.emit(0x1400_0000); // b env_loop
    emitter.patch_b26(branch_env_loop, env_loop)?;

    let found_word = emitter.position();
    emitter.patch_b26(branch_found, found_word)?;
    emitter.emit(0x3840_142c); // ldrb w12, [x1], #1
    emitter.emit_cbz_fail(12, false); // cbz w12, fail
    emitter.emit(0xd280_0000 | index_register); // mov xIdx, #0
    emitter.emit(0xd280_014b); // mov x11, #10
    let parse_loop = emitter.position();
    emitter.emit(0x5100_c18c); // sub w12, w12, #48
    emitter.emit(0x7100_259f); // cmp w12, #9
    emitter.emit_b_cond_fail(8); // b.hi fail
    emitter.emit(0x9bc0_7c00 | (11 << 16) | (index_register << 5) | 14); // umulh x14, xIdx, x11
    emitter.emit_cbnz_fail(14, true); // cbnz x14, fail
    emitter.emit(0x9b00_7c00 | (11 << 16) | (31 << 10) | (index_register << 5) | index_register); // mul xIdx, xIdx, x11
    emitter.emit(0xab0c_0000 | (index_register << 5) | index_register); // adds xIdx, xIdx, x12
    emitter.emit_b_cond_fail(2); // b.cs fail
    emitter.emit(0x3840_142c); // ldrb w12, [x1], #1
    let cbnz_parse = emitter.position();
    emitter.emit(0x3500_000c); // cbnz w12, parse_loop
    emitter.patch_b19(cbnz_parse, parse_loop)?;

    emitter.emit_load_u32(11, entry_count);
    emitter.emit(0xeb0b_001f | (index_register << 5)); // cmp xIdx, x11
    emitter.emit_b_cond_fail(2); // b.hs fail

    // Erase the matched envp slot by shifting subsequent pointers down until NULL.
    let erase_loop = emitter.position();
    emitter.emit(0xf940_054c); // ldr x12, [x10, #8]
    emitter.emit(0xf800_854c); // str x12, [x10], #8
    let cbnz_erase = emitter.position();
    emitter.emit(0xb500_000c); // cbnz x12, erase_loop
    emitter.patch_b19(cbnz_erase, erase_loop)?;

    if let Some(LinuxStack::Mapped { mapping_bytes }) = linux_stack {
        encode_linux_mapped_stack_arm64(mapping_bytes, &mut emitter.words);
    }

    let table_adr = emitter.emit_adr(9); // adr x9, table
    emitter.emit(0xb8a0_7800 | (index_register << 16) | (9 << 5) | 10); // ldrsw x10, [x9, xIdx, lsl #2]
    emitter.emit(0x8b0a_0129); // add x9, x9, x10
    emitter.emit(0xd63f_0120); // blr x9

    if is_linux {
        emitter.emit(0xd280_0000); // mov x0, #0
        emitter.emit(0xd280_0bc8); // mov x8, #94 (exit_group)
        emitter.emit(0xd400_0001); // svc #0
        emitter.emit(0xd420_0000); // brk #0
    } else {
        emitter.emit(0xa8c1_7bfd); // ldp x29, x30, [sp], #16
        emitter.emit(0x5280_0000); // mov w0, #0
        emitter.emit(0xd65f_03c0); // ret
    }

    let fail_word = emitter.position();
    if is_linux {
        emitter.emit_load_u32(0, COHORT_DISPATCH_FAILURE_EXIT_CODE);
        emitter.emit(0xd280_0bc8); // mov x8, #94 (exit_group)
        emitter.emit(0xd400_0001); // svc #0
        emitter.emit(0xd420_0000); // brk #0
    } else {
        emitter.emit(0xa8c1_7bfd); // ldp x29, x30, [sp], #16
        emitter.emit_load_u32(0, COHORT_DISPATCH_FAILURE_EXIT_CODE);
        emitter.emit(0xd65f_03c0); // ret
    }

    emitter.patch_all_fail_branches(fail_word)?;
    emitter.into_bytes_with_literal_and_table(
        shim_start,
        COHORT_ENTRY_ENV_PREFIX,
        entry_offsets,
        &[prefix_adr],
        table_adr,
    )
}

#[rustfmt::skip]
fn encode_linux_mapped_stack_arm64(mapping_bytes: u64, words: &mut Vec<u32>) {
    // Matches `encoding-and-layout`'s guarded Linux stack switch; preserves `x19`.
    let half = |shift: u32| ((mapping_bytes >> shift) as u32 & 0xffff) << 5;
    words.extend_from_slice(&[
        0xa9bf_07e0,
        0xd280_0000,
        0xd2a0_0001 | half(16),
        0xf2c0_0001 | half(32),
        0xf2e0_0001 | half(48),
        0xd280_0062,
        0xd280_0443,
        0x9280_0004,
        0xd280_0005,
        0xd280_1bc8,
        0xd400_0001,
        0xb13f_fc1f,
        0x5400_0142,
        0x8b01_0009,
        0xd2a0_0021,
        0xd280_0002,
        0xd280_1c48,
        0xd400_0001,
        0xb500_0080,
        0xa8c1_07e0,
        0x9100_013f,
        0x1400_0005,
        0xd280_0fe0,
        0xd280_0bc8,
        0xd400_0001,
        0xd420_0000,
    ]);
}

#[cfg(test)]
#[path = "hosted_cohort/tests.rs"]
mod tests;
