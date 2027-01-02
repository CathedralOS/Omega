// Emits framed instruction bytes with prologue/epilogue spans and shifts row fixups for `frame_application`.

use super::*;

/// Pre-encoded AArch64 automatic DIT close-before-call / fresh re-enter-after-call
/// sequences for wrapping opaque `NormalizedForeignCall` (`bl #0`) rows inside a
/// compiler-owned DIT frame (`wiki/spec/language/secret_data.md#protection-and-restoration`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Aarch64DitForeignCallWrap {
    pub restore: Vec<u8>,
    pub reenter: Vec<u8>,
}

impl Aarch64DitForeignCallWrap {
    pub(crate) fn for_aarch64_dit_slot(
        architecture: Architecture,
        dit_save_offset_bytes: Option<u64>,
    ) -> Result<Option<Self>, FunctionFragmentFrameApplicationError> {
        if architecture != Architecture::Aarch64 {
            return Ok(None);
        }
        let Some(offset_bytes) = dit_save_offset_bytes else {
            return Ok(None);
        };
        let slot = u32::try_from(offset_bytes)
            .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
        let restore = isa_aarch64::encode_restore_dit_from_sp_displacement(slot)
            .map_err(|_| FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
        let reenter = isa_aarch64::encode_enter_dit_to_sp_displacement(slot)
            .map_err(|_| FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
        Ok(Some(Self { restore, reenter }))
    }

    pub(crate) fn wrap_bytes(&self, original: &[u8], bl_row_offset: usize) -> Option<Vec<u8>> {
        if bl_row_offset > original.len() {
            return None;
        }
        let (prefix, tail) = original.split_at(bl_row_offset);
        if tail != 0x9400_0000_u32.to_le_bytes() {
            return None;
        }
        let mut wrapped =
            Vec::with_capacity(original.len() + self.restore.len() + self.reenter.len());
        wrapped.extend_from_slice(prefix);
        wrapped.extend_from_slice(&self.restore);
        wrapped.extend_from_slice(tail);
        wrapped.extend_from_slice(&self.reenter);
        Some(wrapped)
    }

    pub(crate) fn extra_byte_count(&self) -> usize {
        self.restore.len() + self.reenter.len()
    }
}

/// Write each instruction at its framed offset. Source offsets advance only over
/// instruction bytes, so empty rows retain their order beside returns.
pub(crate) struct FrameWriter<'a> {
    pub bytes: Vec<u8>, // Framed function byte buffer (prologue + body + epilogues).
    pub source_offset: u64, // Unframed byte offset; excludes prologue/epilogue bytes.
    pub frame: FunctionAppliedFrameProtocol, // Recorded prologue and per-return epilogue spans.
    epilogue: &'a [u8], // Shared epilogue bytes inserted before every return or tail call.
    dit_foreign_call_wrap: Option<Aarch64DitForeignCallWrap>,
}

impl<'a> FrameWriter<'a> {
    pub(crate) fn new(
        machine: MachineId,
        size: u64,
        prologue: &[u8],
        epilogue: &'a [u8],
    ) -> Result<Self, FunctionFragmentFrameApplicationError> {
        // Framed functions must supply both prologue and epilogue; frameless functions supply neither.
        if prologue.is_empty() != epilogue.is_empty() {
            return Err(FunctionFragmentFrameApplicationError::UnsupportedFramedControl(machine));
        }
        let capacity = usize::try_from(size)
            .ok()
            .and_then(|size| size.checked_add(prologue.len()))
            .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
        let initial_capacity = capacity.checked_add(epilogue.len()).unwrap_or(capacity);
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(initial_capacity)
            .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
        bytes.extend_from_slice(prologue);
        Ok(Self {
            bytes,
            source_offset: 0,
            epilogue,
            dit_foreign_call_wrap: None,
            frame: FunctionAppliedFrameProtocol {
                machine,
                prologue_function_offset: 0,
                prologue_byte_count: prologue.len() as u64,
                epilogues: Vec::new(),
            },
        })
    }

    pub(crate) fn with_aarch64_dit_foreign_call_wrap(
        mut self,
        wrap: Option<Aarch64DitForeignCallWrap>,
    ) -> Self {
        self.dit_foreign_call_wrap = wrap;
        self
    }

    pub(crate) fn dit_foreign_call_wrap(&self) -> Option<&Aarch64DitForeignCallWrap> {
        self.dit_foreign_call_wrap.as_ref()
    }

    pub(crate) fn write_dit_wrapped_foreign_call(
        &mut self,
        bytes: &[u8],
        bl_row_offset: usize,
    ) -> Result<(u64, machine_code::InstructionBytes, u64), FunctionFragmentFrameApplicationError>
    {
        let wrap = self
            .dit_foreign_call_wrap
            .as_ref()
            .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
        let wrapped = wrap
            .wrap_bytes(bytes, bl_row_offset)
            .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
        let bl_shift = wrap.restore.len() as u64;
        self.source_offset = advance(self.source_offset, bytes.len())?;
        let offset = self.append(&wrapped)?;
        Ok((
            offset,
            machine_code::InstructionBytes::from_vec(wrapped),
            bl_shift,
        ))
    }

    pub(crate) fn write(
        &mut self,
        block: SelectedBlockId,
        instruction: SelectedInstructionId,
        control: &FunctionFragmentControlProvenance,
        bytes: &[u8],
        last: bool,
    ) -> Result<u64, FunctionFragmentFrameApplicationError> {
        use FunctionFragmentControlProvenance as Control;
        match control {
            Control::Return { psi_return_edge }
            | Control::TailCall {
                psi_return_edge, ..
            } => {
                if !last {
                    return Err(FunctionFragmentFrameApplicationError::MissingFinalReturn(
                        self.frame.machine,
                    ));
                }
                self.frame.epilogues.push(FunctionAppliedFrameEpilogue {
                    block,
                    return_instruction: instruction,
                    psi_return_edge: *psi_return_edge,
                    function_offset: self.bytes.len() as u64,
                    byte_count: self.epilogue.len() as u64,
                });
                if !self.epilogue.is_empty() {
                    self.append(self.epilogue)?;
                }
            }
            Control::HostedExitProcess { .. }
            | Control::OperationTrap { .. }
            | Control::EliminateEmpty { .. }
            | Control::Crash { .. }
            | Control::PrivilegeExit { .. }
            | Control::InternalCall {
                owner: target_vocabulary::CallSiteOwner::InvokeNoNormal(_),
                ..
            } if !last || bytes.is_empty() => {
                return Err(FunctionFragmentFrameApplicationError::MissingFinalReturn(
                    self.frame.machine,
                ));
            }
            Control::EliminateEmpty { .. }
            | Control::OperationTrap { .. }
            | Control::Crash { .. }
            | Control::PrivilegeExit { .. }
            | Control::HostedExitProcess { .. }
            | Control::None
            | Control::Jump { .. }
            | Control::InternalCall { .. }
            | Control::NormalizedForeignCall { .. }
            | Control::ConditionalBranch { .. } => {}
        }
        self.source_offset = advance(self.source_offset, bytes.len())?;
        self.append(bytes)
    }

    fn append(&mut self, bytes: &[u8]) -> Result<u64, FunctionFragmentFrameApplicationError> {
        let offset = self.bytes.len() as u64;
        if bytes.len() > self.bytes.capacity() - self.bytes.len() {
            self.bytes
                .try_reserve(bytes.len())
                .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
        }
        self.bytes.extend_from_slice(bytes);
        Ok(offset)
    }
}

pub(super) fn shift_row_fixups(
    row: &mut FunctionFragmentInstructionSpan,
    shift: u64,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    if shift == 0 {
        return Ok(());
    }
    if let Some(fixup) = row
        .internal_machine_fixup
        .as_mut()
        .map(std::sync::Arc::make_mut)
    {
        shift_fixup(fixup, shift)?;
    }
    if let Some(fixup) = row
        .normalized_foreign_call_fixup
        .as_mut()
        .map(std::sync::Arc::make_mut)
    {
        shift_foreign_fixup(fixup, shift)?;
    }
    if let Some(fixup) = row
        .image_address_fixup
        .as_mut()
        .map(std::sync::Arc::make_mut)
    {
        fixup.fields = fixup
            .fields
            .shifted(shift)
            .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    }
    Ok(())
}

fn shift_offset(offset: &mut u64, shift: u64) -> Result<(), FunctionFragmentFrameApplicationError> {
    *offset = offset
        .checked_add(shift)
        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    Ok(())
}

pub(super) fn shift_fixup(
    fixup: &mut FunctionFragmentInternalMachineFixup,
    shift: u64,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    if shift == 0 {
        return Ok(());
    }
    shift_offset(&mut fixup.opcode_function_offset, shift)?;
    shift_offset(&mut fixup.patch_function_offset, shift)?;
    shift_offset(&mut fixup.reference_function_offset, shift)?;
    Ok(())
}

pub(super) fn shift_foreign_fixup(
    fixup: &mut machine_code::FunctionFragmentNormalizedForeignCallFixup,
    shift: u64,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    if shift == 0 {
        return Ok(());
    }
    shift_offset(&mut fixup.opcode_function_offset, shift)?;
    shift_offset(&mut fixup.patch_function_offset, shift)?;
    shift_offset(&mut fixup.reference_function_offset, shift)?;
    for callback in &mut fixup.callbacks {
        shift_offset(&mut callback.code_function_offset, shift)?;
        match &mut callback.encoding {
            machine_code::FunctionFragmentCallbackMaterializationEncoding::X86_64Relative32 {
                patch_function_offset,
            } => shift_offset(patch_function_offset, shift)?,
            machine_code::FunctionFragmentCallbackMaterializationEncoding::Aarch64PageAddress {
                page_patch_function_offset,
                page_offset_patch_function_offset,
            } => {
                shift_offset(page_patch_function_offset, shift)?;
                shift_offset(page_offset_patch_function_offset, shift)?;
            }
        }
    }
    Ok(())
}
