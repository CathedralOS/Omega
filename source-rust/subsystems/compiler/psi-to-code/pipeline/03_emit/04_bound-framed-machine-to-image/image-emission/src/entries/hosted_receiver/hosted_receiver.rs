// We verify hosted receiver bindings and their final emitted executable images.
// `validate_binding` checks that the artifact's target, profile, target slot, derived stack
// demand, and entry argument contracts still match the admitted `AdmittedHostedReceiver`.
// `validate_image` then re-runs `hosted_program::prepare_shim` and checks the emitted image
// end-to-end: exact object/text/relocation match, a unique executable region for the shim,
// container entry-point targeting (`LC_MAIN` for Mach-O, `AddressOfEntryPoint` for PE/COFF,
// `e_entry` for ELF), BSS partition invariants, and target-specific instruction decoding via
// `instructions::validate_*`.

#[path = "instructions/instructions.rs"]
pub(crate) mod instructions;

pub(crate) use instructions::validate_aarch64 as validate_aarch64_entry;

use super::hosted_entry_storage::HostedEntryPartitions;
use diagnostics::Diagnostic;
use program_entry_contracts::SelectedProgramEntrySignature;
use program_entry_contracts::hosted_receiver::AdmittedHostedReceiver;
use program_entry_contracts::hosted_receiver::{ReceiverArgumentInput, physical_contract_matches};
pub use program_entry_contracts::hosted_receiver::{invalid, recipe_index_for_runtime_position};

pub(crate) fn validate_binding(
    artifact: &crate::ObjectArtifact,
    binding: &AdmittedHostedReceiver,
) -> Result<(), Diagnostic> {
    let invalid = || invalid(artifact.target);
    let hosted_entry = artifact.hosted_entry.as_ref().ok_or_else(invalid)?;
    if !physical_contract_matches(binding.physical_contract(), artifact.target)
        || artifact.profile != Some(binding.physical_contract().target_slot().owner)
        || binding.physical_contract().target_slot() != binding.source().target_slot()
        || binding
            .physical_contract()
            .target_slot()
            .owner
            .native_target()
            != artifact.target
        || crate::derive_stack_demand(artifact, artifact.entry).map_err(|_| invalid())?
            != hosted_entry.context().demand
    {
        return Err(invalid());
    }
    validate_entry_arguments(
        artifact,
        binding.source(),
        binding.checked_entry(),
        binding.private_entry_ram(),
    )?;
    Ok(())
}

fn validate_entry_arguments(
    artifact: &crate::ObjectArtifact,
    source: &SelectedProgramEntrySignature,
    checked_entry: &psi_publication_records::CheckedProgramEntryTerminalReceipt,
    private_entry_ram: &[psi_entry_memory::CheckedPrivateEntryRamRecipe],
) -> Result<(), Diagnostic> {
    let (function, abi) = artifact.entry_facts()?;
    let admission = artifact.emission_facts().admission.entry_facts();
    program_entry_contracts::hosted_receiver::validate_entry_arguments(
        ReceiverArgumentInput {
            target: artifact.target,
            admission,
            function,
            abi,
        },
        source,
        checked_entry,
        private_entry_ram,
    )
}

pub(crate) fn validate_image(
    artifact: &crate::ObjectArtifact,
    object: &native_object::ObjectPlan,
    text: &[u8],
    relocations: &native_object::RelocationPlan,
    shim: &crate::entries::hosted_unit_entry::EntryShim,
    output: &image::EmittedImageOutput,
) -> Result<(), Diagnostic> {
    let invalid = || invalid(artifact.target);
    let binding = artifact.hosted_receiver_binding().ok_or_else(invalid)?;
    validate_binding(artifact, binding)?;
    let expected = crate::hosted_program::prepare_shim(artifact)?.ok_or_else(invalid)?;
    if *shim != expected.shim {
        return Err(invalid());
    }
    let base_text_len = artifact.text_bytes.len();
    if text.len() != base_text_len + expected.shim_bytes.len()
        || text[..base_text_len] != *artifact.text_bytes.as_slice()
        || text[base_text_len..] != *expected.shim_bytes.as_slice()
        || expected.object != *object
        || expected.relocations != *relocations
    {
        return Err(invalid());
    }
    let (symbol, offset) = shim.symbol_offset();
    let byte_count = text.len().checked_sub(offset).ok_or_else(invalid)?;
    let end = offset.checked_add(byte_count).ok_or_else(invalid)?;
    if !crate::entries::hosted_unit_entry::unique_region(object, symbol, offset, byte_count, output)
    {
        return Err(invalid());
    }
    let shim_bytes = output
        .final_text_bytes
        .get(offset..end)
        .ok_or_else(invalid)?;
    let entry_selected = match artifact.target.object_format {
        target::ObjectFormat::MachO => crate::entries::hosted_unit_entry::main_points_to(
            &output.bytes,
            offset,
            artifact.target,
        ),
        target::ObjectFormat::Coff => crate::entries::hosted_unit_entry::pe_entry_points_to(
            &output.bytes,
            artifact.target,
            offset,
            shim_bytes,
        ),
        target::ObjectFormat::Elf => elf_entry_points_to(output, offset),
        target::ObjectFormat::AlphaTape
        | target::ObjectFormat::WasmModule
        | target::ObjectFormat::WasmComponent => false,
    };
    if !entry_selected {
        return Err(invalid());
    }
    let original_bss_bytes = artifact.original_bss_bytes()?;
    let context = artifact
        .hosted_entry
        .as_ref()
        .ok_or_else(invalid)?
        .context();
    if matches!(
        &context.backing,
        physical_recipes::hosted_program::HostedStackBacking::Linux {
            arguments: Some(_),
            ..
        }
    ) {
        if shim_bytes != expected.shim_bytes.as_slice() {
            return Err(invalid());
        }
        return Ok(());
    }
    let physical_recipes::hosted_program::HostedStackBacking::Receiver { layout, .. } =
        &context.backing
    else {
        return Err(invalid());
    };
    let partitions =
        super::hosted_entry_storage::partitions(artifact.target, layout, original_bss_bytes)?;
    crate::entries::hosted_entry_storage::validate_partitions(
        artifact.target,
        &context.demand,
        partitions,
        original_bss_bytes,
        output,
    )?;
    let selected_entry = output
        .final_image_layout
        .text_address
        .checked_add(artifact.entry_function().text_offset as u64)
        .ok_or_else(invalid)?;
    let shim_address = output
        .final_image_layout
        .text_address
        .checked_add(offset as u64)
        .ok_or_else(invalid)?;
    if artifact.target == target::NativeTarget::windows_x64() {
        return instructions::validate_windows_x86_64(
            shim_bytes,
            shim_address,
            selected_entry,
            output,
            partitions,
            binding.private_entry_ram(),
        );
    }
    if artifact.target == target::NativeTarget::windows_arm64() {
        return instructions::validate_windows_arm64(
            shim_bytes,
            shim_address,
            selected_entry,
            output,
            partitions,
            binding.private_entry_ram(),
        );
    }
    if artifact.target.architecture == target::Architecture::Aarch64 {
        instructions::validate_aarch64(
            artifact.target,
            shim_bytes,
            shim_address,
            selected_entry,
            output.final_image_layout.bss_address,
            partitions,
            binding.private_entry_ram(),
        )
    } else {
        instructions::validate_x86_64(
            shim_bytes,
            shim_address,
            selected_entry,
            output.final_image_layout.bss_address,
            partitions,
            binding.private_entry_ram(),
        )
    }
}

fn elf_entry_points_to(output: &image::EmittedImageOutput, offset: usize) -> bool {
    let expected_entry = output
        .final_image_layout
        .text_address
        .checked_add(offset as u64);
    // ELF64 header `e_entry` is a little-endian u64 at bytes 24..32.
    let encoded_entry = output
        .bytes
        .get(24..32)
        .and_then(|bytes| <[u8; 8]>::try_from(bytes).ok())
        .map(u64::from_le_bytes);
    expected_entry.is_some() && encoded_entry == expected_entry
}
