use crate::FunctionFragmentFrameApplicationError;
use machine_code::FunctionFragmentInstructionSpan;

fn shift_signed(
    offset: &mut u64,
    delta: i128,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let shifted = i128::from(*offset)
        .checked_add(delta)
        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    *offset = u64::try_from(shifted)
        .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    Ok(())
}

pub(crate) fn shift_row_fixups_signed(
    row: &mut FunctionFragmentInstructionSpan,
    delta: i128,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    if let Some(fixup) = row
        .internal_machine_fixup
        .as_mut()
        .map(std::sync::Arc::make_mut)
    {
        shift_signed(&mut fixup.opcode_function_offset, delta)?;
        shift_signed(&mut fixup.patch_function_offset, delta)?;
        shift_signed(&mut fixup.reference_function_offset, delta)?;
    }
    if let Some(fixup) = row
        .normalized_foreign_call_fixup
        .as_mut()
        .map(std::sync::Arc::make_mut)
    {
        shift_signed(&mut fixup.opcode_function_offset, delta)?;
        shift_signed(&mut fixup.patch_function_offset, delta)?;
        shift_signed(&mut fixup.reference_function_offset, delta)?;
        for callback in &mut fixup.callbacks {
            shift_signed(&mut callback.code_function_offset, delta)?;
            match &mut callback.encoding {
                machine_code::FunctionFragmentCallbackMaterializationEncoding::X86_64Relative32 {
                    patch_function_offset,
                } => shift_signed(patch_function_offset, delta)?,
                machine_code::FunctionFragmentCallbackMaterializationEncoding::Aarch64PageAddress {
                    page_patch_function_offset,
                    page_offset_patch_function_offset,
                } => {
                    shift_signed(page_patch_function_offset, delta)?;
                    shift_signed(page_offset_patch_function_offset, delta)?;
                }
            }
        }
    }
    if let Some(fixup) = row
        .image_address_fixup
        .as_mut()
        .map(std::sync::Arc::make_mut)
    {
        match &mut fixup.fields {
            machine_code::ImageAddressFields::X86_64Relative32 { patch_offset } => {
                shift_signed(patch_offset, delta)?;
            }
            machine_code::ImageAddressFields::Aarch64PageAddress {
                page_patch_offset,
                page_offset_patch_offset,
            } => {
                shift_signed(page_patch_offset, delta)?;
                shift_signed(page_offset_patch_offset, delta)?;
            }
        }
    }
    Ok(())
}

#[test]
fn signed_offsets_are_checked_in_both_directions() {
    let mut offset = 4;
    shift_signed(&mut offset, -4).unwrap();
    assert_eq!(offset, 0);
    assert!(shift_signed(&mut offset, -1).is_err());
    shift_signed(&mut offset, i128::from(u64::MAX)).unwrap();
    assert_eq!(offset, u64::MAX);
    assert!(shift_signed(&mut offset, 1).is_err());
    assert!(shift_signed(&mut offset, i128::MAX).is_err());
}
