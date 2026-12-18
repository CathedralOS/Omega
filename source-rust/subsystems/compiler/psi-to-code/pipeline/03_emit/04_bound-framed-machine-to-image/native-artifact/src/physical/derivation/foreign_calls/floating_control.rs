// Verifies that floating-point control-state save/restore instruction bytes around a normalized foreign call target the same 8-byte-aligned stack slot displacement.

use crate::physical::fragment_publication::FragmentPublicationBinding;
use image_emission::ObjectForeignCall;
use selected_instructions::SelectedNormalizedForeignCall;
use target::Architecture;

pub(in crate::physical::derivation) fn rejoin(
    publication: &FragmentPublicationBinding,
    record: &SelectedNormalizedForeignCall,
    foreign: &ObjectForeignCall,
) -> bool {
    check(publication, record, foreign) == Some(())
}

fn check(
    publication: &FragmentPublicationBinding,
    record: &SelectedNormalizedForeignCall,
    foreign: &ObjectForeignCall,
) -> Option<()> {
    if !record.call.binding.requires_floating_control_preservation()
        || record.invocation_site.operation().is_none()
    {
        return (foreign.x86_floating_control.is_none()
            && foreign.aarch64_floating_control.is_none())
        .then_some(());
    }
    let section = publication.text_section();
    let (target, displacement, save_offset, save_count, restore_offset, restore_count) =
        match section.target.architecture {
            Architecture::Aarch64 => {
                let control = foreign.aarch64_floating_control?;
                if foreign.x86_floating_control.is_some() {
                    return None;
                }
                (
                    control.target,
                    control.saved_slot_byte_offset,
                    control.save_offset,
                    control.save_byte_count,
                    control.restore_offset,
                    control.restore_byte_count,
                )
            }
            Architecture::X86_64 => {
                let control = foreign.x86_floating_control?;
                if foreign.aarch64_floating_control.is_some() {
                    return None;
                }
                (
                    control.target,
                    control.saved_slot_byte_offset,
                    control.save_offset,
                    control.save_byte_count,
                    control.restore_offset,
                    control.restore_byte_count,
                )
            }
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => return None,
        };
    if target != section.target || !displacement.is_multiple_of(8) {
        return None;
    }
    let saved_bytes = section
        .bytes
        .get(save_offset..save_offset.checked_add(save_count)?)?;
    let restored_bytes = section
        .bytes
        .get(restore_offset..restore_offset.checked_add(restore_count)?)?;
    let slots = match target.architecture {
        Architecture::Aarch64 => {
            target_aarch64::inspection::floating_control_slots(saved_bytes, restored_bytes)
        }
        Architecture::X86_64 => {
            target_x86_64::inspection::floating_control_slots(saved_bytes, restored_bytes)
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    };
    // Both the save and restore instruction sequences must reference the exact same
    // 8-byte-aligned stack slot displacement recorded in the foreign-call custody.
    (slots == Some((displacement, displacement))).then_some(())
}
