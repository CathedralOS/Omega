// We encode each function's planned prologue and epilogue frame recipes into
// dense byte and unwind-step arenas alongside the body's import and provider bindings.
use calling_conventions::frame_unwind::FrameProtocolStep;
use frame_admission::frame_protocol::TargetFrameProtocolEncodingError;
use machine_code::{FrameProtocolByteSpan, FrameProtocolStepSpan};
use physical_recipes::frame_protocol::{FrameRecipe, PhysicalFrameProgram};
use register_environment::ValidatedTargetRegisterEnvironment;
use std::sync::Arc;
pub(crate) struct EncodedFunctionFrameProtocol {
    pub prologue: Vec<u8>,
    pub epilogue: Vec<u8>,
    pub prologue_steps: Vec<FrameProtocolStep>,
    pub epilogue_steps: Vec<FrameProtocolStep>,
}

pub(crate) fn encode_single_frame_protocol(
    recipe: &FrameRecipe,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<EncodedFunctionFrameProtocol, TargetFrameProtocolEncodingError> {
    let encoded = match recipe {
        FrameRecipe::X86(recipe) => {
            isa_x86_64::encode_planned_system_v_amd64_frame_protocol(environment.physical(), recipe)
                .map_err(TargetFrameProtocolEncodingError::X86)?
        }
        FrameRecipe::Aarch64(recipe) => {
            let encoded =
                isa_aarch64::encode_planned_aapcs64_frame_protocol(environment.physical(), recipe)
                    .map_err(TargetFrameProtocolEncodingError::Aarch64)?;
            if let Some(dit_offset) = recipe.dit_save_offset_bytes() {
                verify_emitted_aarch64_dit_frame(&encoded.prologue, &encoded.epilogue, dit_offset)?;
            }
            encoded
        }
    };
    Ok(EncodedFunctionFrameProtocol {
        prologue: encoded.prologue,
        epilogue: encoded.epilogue,
        prologue_steps: encoded.prologue_steps,
        epilogue_steps: encoded.epilogue_steps,
    })
}

/// Mandatory final-emission timing-state check (`wiki/spec/build/optimizations.md#timing-state-verification`):
/// independently decodes the emitted AArch64 prologue and epilogue instruction
/// words and drives `target::TimingStateTracker` to prove that:
/// - the prologue saves incoming `PSTATE.DIT` (`mrs x9, DIT`), spills it to
///   `[sp, #dit_offset]`, enables `PSTATE.DIT = 1` (`msr DIT, #1`), and completes
///   synchronization (`sb`) before the body begins;
/// - every epilogue reloads `[sp, #dit_offset]` into `x9` and unconditionally
///   restores `msr DIT, x9`, consuming the owned obligation cleanly; and
/// - neither prologue nor epilogue ever emits `msr DIT, #0`.
fn verify_emitted_aarch64_dit_frame(
    prologue: &[u8],
    epilogue: &[u8],
    dit_offset: u64,
) -> Result<(), TargetFrameProtocolEncodingError> {
    use target::{
        Architecture, SaveCarrier, TimingFeatureEvidence, TimingStateEvent, TimingStateTracker,
    };
    if !prologue.len().is_multiple_of(4) || !epilogue.len().is_multiple_of(4) {
        return Err(TargetFrameProtocolEncodingError::NonCanonicalEncoding);
    }
    let offset = u32::try_from(dit_offset)
        .map_err(|_| TargetFrameProtocolEncodingError::NonCanonicalEncoding)?;
    let expected_enter = isa_aarch64::encode_enter_dit_to_sp_displacement(offset)
        .map_err(|_| TargetFrameProtocolEncodingError::NonCanonicalEncoding)?;
    let expected_restore = isa_aarch64::encode_restore_dit_from_sp_displacement(offset)
        .map_err(|_| TargetFrameProtocolEncodingError::NonCanonicalEncoding)?;
    if !prologue.ends_with(&expected_enter) || !epilogue.starts_with(&expected_restore) {
        return Err(TargetFrameProtocolEncodingError::NonCanonicalEncoding);
    }
    let mut tracker = TimingStateTracker::new(
        Architecture::Aarch64,
        TimingFeatureEvidence::aarch64_full(),
        false,
    );
    let slot = SaveCarrier::FrameSlot(offset);
    let feed_words = |tracker: &mut TimingStateTracker,
                      bytes: &[u8],
                      is_prologue: bool|
     -> Result<(), TargetFrameProtocolEncodingError> {
        for chunk in bytes.as_chunks::<4>().0 {
            let word = u32::from_le_bytes(*chunk);
            if word == isa_aarch64::MSR_DIT_IMM0 {
                return Err(TargetFrameProtocolEncodingError::NonCanonicalEncoding);
            }
            if (word & 0xffff_ffe0) == isa_aarch64::MRS_DIT_BASE {
                let rt = u16::from((word & 31) as u8);
                tracker
                    .apply(TimingStateEvent::ReadState {
                        dest: SaveCarrier::Register(rt),
                    })
                    .map_err(|_| TargetFrameProtocolEncodingError::NonCanonicalEncoding)?;
                if is_prologue {
                    tracker
                        .apply(TimingStateEvent::MoveSave {
                            src: SaveCarrier::Register(rt),
                            dst: slot,
                        })
                        .map_err(|_| TargetFrameProtocolEncodingError::NonCanonicalEncoding)?;
                }
            } else if word == isa_aarch64::MSR_DIT_IMM1 {
                tracker
                    .apply(TimingStateEvent::EnableFromSave { save_source: slot })
                    .map_err(|_| TargetFrameProtocolEncodingError::NonCanonicalEncoding)?;
            } else if word == isa_aarch64::SB_BARRIER {
                tracker
                    .apply(TimingStateEvent::Synchronize)
                    .map_err(|_| TargetFrameProtocolEncodingError::NonCanonicalEncoding)?;
            } else if (word & 0xffff_ffe0) == isa_aarch64::MSR_DIT_REG_BASE {
                let rt = u16::from((word & 31) as u8);
                if !is_prologue {
                    tracker
                        .apply(TimingStateEvent::MoveSave {
                            src: slot,
                            dst: SaveCarrier::Register(rt),
                        })
                        .map_err(|_| TargetFrameProtocolEncodingError::NonCanonicalEncoding)?;
                }
                tracker
                    .apply(TimingStateEvent::RestoreFromSave {
                        save_source: SaveCarrier::Register(rt),
                    })
                    .map_err(|_| TargetFrameProtocolEncodingError::NonCanonicalEncoding)?;
            }
        }
        Ok(())
    };
    feed_words(&mut tracker, prologue, true)?;
    tracker
        .apply(TimingStateEvent::RequireProtectedUse)
        .map_err(|_| TargetFrameProtocolEncodingError::NonCanonicalEncoding)?;
    feed_words(&mut tracker, epilogue, false)?;
    tracker
        .apply(TimingStateEvent::NonTerminalExit)
        .map_err(|_| TargetFrameProtocolEncodingError::NonCanonicalEncoding)?;
    Ok(())
}

pub(crate) fn append_steps(
    arena: &mut Vec<FrameProtocolStep>,
    value: &[FrameProtocolStep],
) -> Result<FrameProtocolStepSpan, TargetFrameProtocolEncodingError> {
    let offset = u32::try_from(arena.len())
        .map_err(|_| TargetFrameProtocolEncodingError::ByteArenaOverflow)?;
    let length = u32::try_from(value.len())
        .map_err(|_| TargetFrameProtocolEncodingError::ByteArenaOverflow)?;
    arena.extend_from_slice(value);
    Ok(FrameProtocolStepSpan { offset, length })
}

pub(crate) fn append(
    arena: &mut Vec<u8>,
    value: &[u8],
) -> Result<FrameProtocolByteSpan, TargetFrameProtocolEncodingError> {
    let offset = u32::try_from(arena.len())
        .map_err(|_| TargetFrameProtocolEncodingError::ByteArenaOverflow)?;
    let length = u32::try_from(value.len())
        .map_err(|_| TargetFrameProtocolEncodingError::ByteArenaOverflow)?;
    arena
        .len()
        .checked_add(value.len())
        .ok_or(TargetFrameProtocolEncodingError::ByteArenaOverflow)?;
    arena.extend_from_slice(value);
    Ok(FrameProtocolByteSpan { offset, length })
}

#[derive(Debug)]
pub enum FunctionBodyEncodingError {
    Encoding(encoding_admission::OptimizedSelectedFormEncodingError),
    BodyContracts(&'static str),
    FrameProtocol(TargetFrameProtocolEncodingError),
    WindowsInternet(&'static str),
    FixedActivation(&'static str),
}

pub(crate) fn encode_body_bindings<FrameOrigin, ImportOrigin>(
    body: physical_recipes::frame_protocol::PlannedFunctionBody<FrameOrigin, ImportOrigin>,
) -> Result<
    (
        machine_code::import_code::EncodedBodyBindings,
        PhysicalFrameProgram<FrameOrigin>,
    ),
    FunctionBodyEncodingError,
> {
    let bindings = machine_code::import_code::EncodedBodyBindings {
        private_references: body.private_references.into(),
        imports: Arc::new(crate::encoding::entries::imports::encode_import_program(
            body.imports,
        )),
        windows_internet: body
            .windows_internet
            .map(crate::encoding::entries::windows_internet::encode_windows_internet_provider)
            .transpose()
            .map_err(FunctionBodyEncodingError::WindowsInternet)?
            .map(Arc::new),
    };
    Ok((bindings, body.frame))
}
