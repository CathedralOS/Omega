// Validates hosted `Unit` entry shims that stay on the OS loader stack when foreign calls
// require an unbounded host stack, including Windows `ExitProcess` import-thunk relocation checks.

use super::UnitEntryForm;
use diagnostics::Diagnostic;
use native_object::{RelocationKind, RelocationOrigin, RelocationRecord, SectionKind};

fn invalid(reason: &str) -> Diagnostic {
    Diagnostic::error(format!("hosted loader-stack entry: {reason}"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
}

fn require_hosted_entry(artifact: &crate::ObjectArtifact) -> Result<(), Diagnostic> {
    if artifact.profile().is_none_or(|profile| {
        profile.program_entry_slot().schema != target::ProgramEntrySchema::HostedApplication
    }) || artifact.physical_entry_binding().is_some()
        || artifact.hosted_receiver_binding().is_some()
        || !artifact.has_free_unit_entry()?
    {
        return Err(invalid("requires the exact free Unit hosted program entry"));
    }
    let demand = crate::derive_stack_demand(artifact, artifact.entry)
        .map_err(|error| invalid(&error.to_string()))?;
    if !demand.requires_host_stack() || demand.ceiling_bytes().is_some() {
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
    if text.get(..start) != Some(artifact.text_bytes.as_slice())
        || !crate::hosted_loader::matches_entry(
            artifact.target,
            start,
            artifact.entry_function().text_offset,
            bytes,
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
