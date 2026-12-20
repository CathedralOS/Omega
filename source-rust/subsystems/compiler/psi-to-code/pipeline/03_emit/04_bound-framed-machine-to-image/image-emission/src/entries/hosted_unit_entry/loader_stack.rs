// Validate the hosted Unit body call and exit, including a possible guarded
// Linux stack switch or a Windows ExitProcess import-thunk relocation.

use super::UnitEntryForm;
use diagnostics::Diagnostic;
use native_object::{RelocationKind, RelocationOrigin, RelocationRecord, SectionKind};

fn invalid(reason: &str) -> Diagnostic {
    Diagnostic::error(format!("hosted loader-stack entry: {reason}"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
}

fn require_hosted_entry(artifact: &crate::ObjectArtifact) -> Result<(), Diagnostic> {
    if artifact.profile().is_some_and(|profile| {
        profile.program_entry_slot().schema != target::ProgramEntrySchema::HostedApplication
    }) || artifact.physical_entry_binding().is_some()
        || artifact.hosted_receiver_binding().is_some()
        || !artifact.has_free_unit_entry()?
    {
        return Err(invalid("requires the exact free Unit hosted program entry"));
    }
    let demand = crate::derive_stack_demand(artifact, artifact.entry)
        .map_err(|error| invalid(&error.to_string()))?;
    let binding = artifact
        .hosted_entry
        .as_ref()
        .ok_or_else(|| invalid("missing hosted entry"))?;
    if demand != binding.context().demand
        || (demand.requires_host_stack() && artifact.profile().is_none())
    {
        return Err(invalid("closure lost its stack demand or hosted contract"));
    }
    if artifact.target.object_format == target::ObjectFormat::Coff && !demand.requires_host_stack()
    {
        return Err(invalid("closure has no hosted foreign-stack demand"));
    }
    Ok(())
}

pub(super) fn validate(
    form: &UnitEntryForm,
    artifact: &crate::ObjectArtifact,
    object: &native_object::ObjectPlan,
    text: &[u8],
    relocations: &native_object::RelocationPlan,
    shim: &super::EntryShim,
    output: &image::EmittedImageOutput,
) -> Result<(), Diagnostic> {
    require_hosted_entry(artifact)?;
    let start = artifact.text_bytes.len();
    let bytes = text
        .get(start..)
        .ok_or_else(|| invalid("entry span is outside its text"))?;
    // Linux has no loader continuation. Check the exact sealed stack setup,
    // then independently verify the relative body call and process exit.
    let prefix = if artifact.target.object_format == target::ObjectFormat::Elf {
        let expected = crate::hosted_program::prepare_shim(artifact)?
            .ok_or_else(|| invalid("missing Linux entry"))?;
        if expected.shim_bytes != bytes {
            return Err(invalid("Linux entry instructions changed"));
        }
        let binding = artifact
            .hosted_entry
            .as_ref()
            .ok_or_else(|| invalid("missing hosted entry"))?;
        let [call] = binding.program().fixups.as_slice() else {
            return Err(invalid("expected a single Linux entry body call"));
        };
        let opcode = usize::from(artifact.target == target::NativeTarget::linux_x64());
        let prefix = call
            .offset
            .checked_sub(opcode)
            .ok_or_else(|| invalid("invalid Linux body call"))?;
        let mapped = matches!(
            binding.context().backing,
            physical_recipes::hosted_program::HostedStackBacking::Linux {
                stack: machine_code::hosted_entry::LinuxStack::Mapped { .. },
                ..
            }
        );
        if (prefix != 0) != mapped
            || call.destination != machine_code::hosted_entry::EntrySymbol::Body
        {
            return Err(invalid("Linux entry stack switch disagrees with its plan"));
        }
        prefix
    } else {
        0
    };
    if text.get(..start) != Some(artifact.text_bytes.as_slice())
        || !crate::hosted_loader::matches_entry(
            artifact.target,
            start
                .checked_add(prefix)
                .ok_or_else(|| invalid("entry prefix overflow"))?,
            artifact.entry_function().text_offset,
            bytes
                .get(prefix..)
                .ok_or_else(|| invalid("truncated Linux stack setup"))?,
        )
    {
        return Err(invalid("loader stack, call, return or image entry changed"));
    }
    let mut expected_object = artifact.object.clone();
    let exit =
        target_vocabulary::CompilerImport::process_exit_for_target(artifact.target).map(|import| {
            crate::hosted_program::install_import(&mut expected_object, import.locator())
        });
    let (symbol, offset) = super::install_entry_shim_metadata(
        &mut expected_object,
        start,
        bytes.len(),
        form.name,
        &|| invalid("entry text section is missing"),
    )?;
    let linked = output
        .final_text_bytes
        .get(offset..text.len())
        .ok_or_else(|| invalid("linked entry span is outside its text"))?;
    if let Some(exit) = exit {
        // matches_entry checked the unlinked instruction stream, including the
        // exit call placeholder. Only that final call field may change at link.
        let field = text.len() - 4;
        let kind = match artifact.target.architecture {
            target::Architecture::X86_64 => RelocationKind::X86_64Relative32,
            // Little-endian AArch64 `BL` has opcode `0b100101` in bits 31..26 (top byte `0x94..=0x97`).
            target::Architecture::Aarch64 if linked[linked.len() - 1] & 0xfc == 0x94 => {
                RelocationKind::Aarch64Branch26
            }
            target::Architecture::Aarch64
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64
            | target::Architecture::Alpha
            | target::Architecture::Riscv64 => {
                return Err(invalid("expected Windows process exit call"));
            }
        };
        let mut expected = artifact.relocations.clone();
        expected.push_record(RelocationRecord {
            origin: RelocationOrigin::Materialization {
                object_symbol_handle: symbol,
            },
            section: SectionKind::Text,
            offset: field,
            byte_width: 4,
            symbol_handle: exit,
            addend: 0,
            kind,
        });
        if *relocations != expected || linked[..bytes.len() - 4] != bytes[..bytes.len() - 4] {
            return Err(invalid("Windows exit relocation or call sequence changed"));
        }
        let name = native_object::object_symbol_name(&expected_object, exit);
        let mut thunks = output.executable_regions.regions.iter().filter(|region| {
            region.origin == image::FinalExecutableRegionOrigin::ImportThunk
                && region.symbol == name
        });
        let thunk = thunks
            .next()
            .filter(|_| thunks.next().is_none())
            .ok_or_else(|| invalid("expected one ExitProcess thunk"))?;
        image::validate_relative_relocation_target(
            kind,
            &output.final_text_bytes,
            field,
            0,
            thunk.section_offset as u64,
        )?;
    } else if *relocations != artifact.relocations || linked != bytes {
        return Err(invalid("loader call or completion changed"));
    }
    if *shim != form.surface.shim(symbol, offset)
        || *object != expected_object
        || !super::unique_region(object, symbol, offset, bytes.len(), output)
        || !(form.header_check)(output, offset, linked)
    {
        return Err(invalid("loader stack, call, return or image entry changed"));
    }
    Ok(())
}
