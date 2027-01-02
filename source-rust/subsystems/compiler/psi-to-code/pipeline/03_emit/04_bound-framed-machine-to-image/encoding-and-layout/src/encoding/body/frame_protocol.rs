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

/// Mandatory final-emission timing-state verification over the complete framed
/// AArch64 machine-code CFG (`wiki/spec/build/optimizations.md#timing-state-verification`).
///
/// Runs unconditionally after register allocation, post-allocation peepholes,
/// PGO block layout, frame application, and branch patching on every emitted
/// AArch64 function:
/// - Rejects `msr DIT, #0` anywhere in final bytes.
/// - Rejects any DIT instruction when `Feature::Dit` is disabled, and any `sb`
///   instruction when `Feature::Sb` is disabled.
/// - When the function contains any DIT instruction or an automatic DIT frame,
///   replays `target::TimingStateTracker` over the exact emitted AArch64 words
///   across prologue, body blocks, conditional/unconditional branches, foreign
///   calls, and epilogues before `ret`/`tail call`.
pub(crate) fn verify_final_aarch64_timing_state(
    fragment: &machine_code::FunctionFragment,
    applied_frame: &machine_code::FunctionAppliedFrameProtocol,
    aarch64_disabled_features: target::Aarch64FeatureSet,
    dit_save_offset_bytes: Option<u64>,
    has_secret_registers: bool,
) -> Result<(), crate::FunctionTextLayoutError> {
    use crate::FunctionTextLayoutError;
    use machine_code::{FunctionFragmentControlProvenance as Control, ResolvedBranchEvidence};
    use std::collections::{BTreeMap, VecDeque};
    use target::{
        Architecture, SaveCarrier, TimingFeatureEvidence, TimingStateEvent, TimingStateTracker,
    };

    let machine = fragment.machine;
    if !fragment.bytes.len().is_multiple_of(4) {
        return Err(FunctionTextLayoutError::InvalidAarch64TimingState {
            machine,
            offset: fragment.bytes.len() as u64,
            detail: "AArch64 function byte length is not 4-byte aligned",
        });
    }

    let dit_disabled = aarch64_disabled_features.contains(target::Aarch64TargetFeature::Dit);
    let sb_disabled = aarch64_disabled_features.contains(target::Aarch64TargetFeature::Sb);
    let mut has_dit_op = false;
    for (word_index, chunk) in fragment.bytes.as_chunks::<4>().0.iter().enumerate() {
        let word = u32::from_le_bytes(*chunk);
        let offset = (word_index * 4) as u64;
        if word == isa_aarch64::MSR_DIT_IMM0 {
            return Err(FunctionTextLayoutError::InvalidAarch64TimingState {
                machine,
                offset,
                detail: "forbidden AArch64 `msr DIT, #0` instruction in final emitted code",
            });
        }
        let is_dit = (word & 0xffff_ffe0) == isa_aarch64::MRS_DIT_BASE
            || word == isa_aarch64::MSR_DIT_IMM1
            || (word & 0xffff_ffe0) == isa_aarch64::MSR_DIT_REG_BASE;
        if is_dit {
            if dit_disabled {
                return Err(FunctionTextLayoutError::InvalidAarch64TimingState {
                    machine,
                    offset,
                    detail: "AArch64 DIT instruction emitted while `Feature::Dit` is disabled",
                });
            }
            has_dit_op = true;
        } else if word == isa_aarch64::SB_BARRIER && sb_disabled {
            return Err(FunctionTextLayoutError::InvalidAarch64TimingState {
                machine,
                offset,
                detail: "AArch64 `sb` instruction emitted while `Feature::Sb` is disabled",
            });
        }
    }

    if !has_dit_op && dit_save_offset_bytes.is_none() {
        if has_secret_registers {
            return Err(FunctionTextLayoutError::InvalidAarch64TimingState {
                machine,
                offset: 0,
                detail: "secret AArch64 function lacks required DIT timing-state protection in final emitted code",
            });
        }
        return Ok(());
    }

    #[derive(Clone)]
    struct FinalTimingState {
        tracker: TimingStateTracker,
        live_saves: Vec<SaveCarrier>,
    }

    fn apply_overwrite(
        state: &mut FinalTimingState,
        carrier: SaveCarrier,
        machine: semantic_vocabulary::MachineId,
        offset: u64,
    ) -> Result<(), FunctionTextLayoutError> {
        state
            .tracker
            .apply(TimingStateEvent::OverwriteCarrier { dst: carrier })
            .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                machine,
                offset,
                detail: "AArch64 final timing-state overwrite violation",
            })?;
        state.live_saves.retain(|&c| c != carrier);
        Ok(())
    }

    fn apply_aarch64_word(
        state: &mut FinalTimingState,
        word: u32,
        machine: semantic_vocabulary::MachineId,
        offset: u64,
    ) -> Result<(), FunctionTextLayoutError> {
        if word == isa_aarch64::MSR_DIT_IMM0 {
            return Err(FunctionTextLayoutError::InvalidAarch64TimingState {
                machine,
                offset,
                detail: "forbidden AArch64 `msr DIT, #0` instruction in final emitted code",
            });
        }
        if (word & 0xffff_ffe0) == isa_aarch64::MRS_DIT_BASE {
            let rt = u16::from((word & 31) as u8);
            let carrier = SaveCarrier::Register(rt);
            state
                .tracker
                .apply(TimingStateEvent::ReadState { dest: carrier })
                .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                    machine,
                    offset,
                    detail: "invalid AArch64 `mrs Xt, DIT` in final emitted code",
                })?;
            state.live_saves.retain(|&c| c != carrier);
            state.live_saves.push(carrier);
            return Ok(());
        }
        if word == isa_aarch64::MSR_DIT_IMM1 {
            let save_source = state.live_saves.last().copied().ok_or(
                FunctionTextLayoutError::InvalidAarch64TimingState {
                    machine,
                    offset,
                    detail: "AArch64 `msr DIT, #1` lacks a live saved DIT carrier in final emitted code",
                },
            )?;
            state
                .tracker
                .apply(TimingStateEvent::EnableFromSave { save_source })
                .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                    machine,
                    offset,
                    detail: "AArch64 `msr DIT, #1` rejected by final timing-state tracker",
                })?;
            return Ok(());
        }
        if word == isa_aarch64::SB_BARRIER {
            state
                .tracker
                .apply(TimingStateEvent::Synchronize)
                .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                    machine,
                    offset,
                    detail: "AArch64 `sb` rejected by final timing-state tracker",
                })?;
            return Ok(());
        }
        if (word & 0xffff_ffe0) == isa_aarch64::MSR_DIT_REG_BASE {
            let rt = u16::from((word & 31) as u8);
            let carrier = SaveCarrier::Register(rt);
            state
                .tracker
                .apply(TimingStateEvent::RestoreFromSave {
                    save_source: carrier,
                })
                .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                    machine,
                    offset,
                    detail: "AArch64 `msr DIT, Xt` does not match the innermost live DIT save in final emitted code",
                })?;
            state.live_saves.retain(|&c| c != carrier);
            return Ok(());
        }
        // 64-bit register move `mov Xd, Xn` (`orr Xd, xzr, Xn`).
        if (word & 0xffe0_ffe0) == 0xaa00_03e0 {
            let rd = u16::from((word & 31) as u8);
            let rm = u16::from(((word >> 16) & 31) as u8);
            if rd < 31 {
                let src = SaveCarrier::Register(rm);
                let dst = SaveCarrier::Register(rd);
                if state.live_saves.contains(&src) {
                    state
                        .tracker
                        .apply(TimingStateEvent::MoveSave { src, dst })
                        .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                            machine,
                            offset,
                            detail: "AArch64 DIT save register move failed final timing-state verification",
                        })?;
                    state.live_saves.retain(|&c| c != dst);
                    state.live_saves.push(dst);
                } else {
                    apply_overwrite(state, dst, machine, offset)?;
                }
            }
            return Ok(());
        }
        // 64-bit stack spill `str Xt, [sp, #imm12*8]`.
        if (word & 0xffc0_03e0) == 0xf900_03e0 {
            let rt = u16::from((word & 31) as u8);
            let slot_off = ((word >> 10) & 0xfff) * 8;
            let src = SaveCarrier::Register(rt);
            let dst = SaveCarrier::FrameSlot(slot_off);
            if state.live_saves.contains(&src) {
                state
                    .tracker
                    .apply(TimingStateEvent::MoveSave { src, dst })
                    .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                        machine,
                        offset,
                        detail: "AArch64 DIT save stack spill failed final timing-state verification",
                    })?;
                state.live_saves.retain(|&c| c != dst);
                state.live_saves.push(dst);
            } else {
                apply_overwrite(state, dst, machine, offset)?;
            }
            return Ok(());
        }
        // 64-bit stack reload `ldr Xt, [sp, #imm12*8]`.
        if (word & 0xffc0_03e0) == 0xf940_03e0 {
            let rt = u16::from((word & 31) as u8);
            let slot_off = ((word >> 10) & 0xfff) * 8;
            if rt < 31 {
                let src = SaveCarrier::FrameSlot(slot_off);
                let dst = SaveCarrier::Register(rt);
                if state.live_saves.contains(&src) {
                    state
                        .tracker
                        .apply(TimingStateEvent::MoveSave { src, dst })
                        .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                            machine,
                            offset,
                            detail: "AArch64 DIT save stack reload failed final timing-state verification",
                        })?;
                    state.live_saves.retain(|&c| c != dst);
                    state.live_saves.push(dst);
                } else {
                    apply_overwrite(state, dst, machine, offset)?;
                }
            }
            return Ok(());
        }
        // Conservative GPR-write tracking for all other AArch64 instructions.
        let op0 = (word >> 25) & 0xf;
        match op0 {
            // Data processing (immediate or register): writes `Rd` (`0..=30`).
            0b1000 | 0b1001 | 0b0101 | 0b1101 => {
                let rd = u16::from((word & 31) as u8);
                if rd < 31 {
                    apply_overwrite(state, SaveCarrier::Register(rd), machine, offset)?;
                }
            }
            // Load/store pair (GPR): `ldp` (bit 22 == 1) writes `Rt` and `Rt2`.
            0b0100 => {
                if ((word >> 22) & 1) == 1 {
                    let rt = u16::from((word & 31) as u8);
                    let rt2 = u16::from(((word >> 10) & 31) as u8);
                    if rt < 31 {
                        apply_overwrite(state, SaveCarrier::Register(rt), machine, offset)?;
                    }
                    if rt2 < 31 {
                        apply_overwrite(state, SaveCarrier::Register(rt2), machine, offset)?;
                    }
                }
            }
            // Load/store single register (GPR): non-store (`opc != 0`) writes `Rt`.
            0b1100 => {
                if ((word >> 22) & 3) != 0 {
                    let rt = u16::from((word & 31) as u8);
                    if rt < 31 {
                        apply_overwrite(state, SaveCarrier::Register(rt), machine, offset)?;
                    }
                }
            }
            // `bl` (`0x9400_0000..0x97ff_ffff`) or `blr` (`(word & 0xffff_fc1f) == 0xd63f_0000`):
            // clobbers AAPCS64 caller-saved GPRs (`x0..=x18`, `x30`).
            0b1010 | 0b1011 => {
                let is_call =
                    (word & 0xfc00_0000) == 0x9400_0000 || (word & 0xffff_fc1f) == 0xd63f_0000;
                if is_call {
                    for reg in (0u16..=18u16).chain(std::iter::once(30u16)) {
                        apply_overwrite(state, SaveCarrier::Register(reg), machine, offset)?;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn apply_slice(
        state: &mut FinalTimingState,
        bytes: &[u8],
        base_offset: u64,
        machine: semantic_vocabulary::MachineId,
    ) -> Result<(), FunctionTextLayoutError> {
        if !bytes.len().is_multiple_of(4) {
            return Err(FunctionTextLayoutError::InvalidAarch64TimingState {
                machine,
                offset: base_offset,
                detail: "AArch64 instruction span is not 4-byte aligned",
            });
        }
        for (idx, chunk) in bytes.as_chunks::<4>().0.iter().enumerate() {
            let word = u32::from_le_bytes(*chunk);
            apply_aarch64_word(state, word, machine, base_offset + (idx * 4) as u64)?;
        }
        Ok(())
    }

    if fragment.blocks.is_empty() {
        return Ok(());
    }

    let mut entry_state = FinalTimingState {
        tracker: TimingStateTracker::new(
            Architecture::Aarch64,
            TimingFeatureEvidence::aarch64_full(),
            false,
        ),
        live_saves: Vec::new(),
    };
    let prologue_start = usize::try_from(applied_frame.prologue_function_offset).map_err(|_| {
        FunctionTextLayoutError::InvalidAarch64TimingState {
            machine,
            offset: applied_frame.prologue_function_offset,
            detail: "AArch64 prologue offset overflow",
        }
    })?;
    let prologue_len = usize::try_from(applied_frame.prologue_byte_count).map_err(|_| {
        FunctionTextLayoutError::InvalidAarch64TimingState {
            machine,
            offset: applied_frame.prologue_function_offset,
            detail: "AArch64 prologue length overflow",
        }
    })?;
    let prologue_end = prologue_start.checked_add(prologue_len).ok_or(
        FunctionTextLayoutError::InvalidAarch64TimingState {
            machine,
            offset: applied_frame.prologue_function_offset,
            detail: "AArch64 prologue span overflow",
        },
    )?;
    let prologue_bytes = fragment.bytes.get(prologue_start..prologue_end).ok_or(
        FunctionTextLayoutError::InvalidAarch64TimingState {
            machine,
            offset: applied_frame.prologue_function_offset,
            detail: "AArch64 prologue span out of bounds",
        },
    )?;
    if let Some(dit_offset) = dit_save_offset_bytes {
        let offset = u32::try_from(dit_offset).map_err(|_| {
            FunctionTextLayoutError::InvalidAarch64TimingState {
                machine,
                offset: applied_frame.prologue_function_offset,
                detail: "AArch64 DIT save slot offset exceeds u32",
            }
        })?;
        let expected_enter =
            isa_aarch64::encode_enter_dit_to_sp_displacement(offset).map_err(|_| {
                FunctionTextLayoutError::InvalidAarch64TimingState {
                    machine,
                    offset: applied_frame.prologue_function_offset,
                    detail: "AArch64 DIT save slot offset is not 8-byte aligned",
                }
            })?;
        if !prologue_bytes.ends_with(&expected_enter) {
            return Err(FunctionTextLayoutError::InvalidAarch64TimingState {
                machine,
                offset: applied_frame.prologue_function_offset,
                detail: "AArch64 DIT prologue does not end with canonical save/enable/sb sequence",
            });
        }
        let prefix = &prologue_bytes[..prologue_bytes.len() - expected_enter.len()];
        apply_slice(
            &mut entry_state,
            prefix,
            applied_frame.prologue_function_offset,
            machine,
        )?;
        let slot = SaveCarrier::FrameSlot(offset);
        let reg9 = SaveCarrier::Register(9);
        entry_state
            .tracker
            .apply(TimingStateEvent::ReadState { dest: reg9 })
            .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                machine,
                offset: applied_frame.prologue_function_offset,
                detail: "AArch64 DIT prologue `mrs x9, DIT` failed final timing-state check",
            })?;
        entry_state
            .tracker
            .apply(TimingStateEvent::MoveSave {
                src: reg9,
                dst: slot,
            })
            .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                machine,
                offset: applied_frame.prologue_function_offset,
                detail: "AArch64 DIT prologue stack spill failed final timing-state check",
            })?;
        entry_state
            .tracker
            .apply(TimingStateEvent::EnableFromSave { save_source: slot })
            .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                machine,
                offset: applied_frame.prologue_function_offset,
                detail: "AArch64 DIT prologue `msr DIT, #1` failed final timing-state check",
            })?;
        entry_state
            .tracker
            .apply(TimingStateEvent::Synchronize)
            .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                machine,
                offset: applied_frame.prologue_function_offset,
                detail: "AArch64 DIT prologue `sb` failed final timing-state check",
            })?;
        entry_state.live_saves.push(slot);
        entry_state
            .tracker
            .apply(TimingStateEvent::RequireProtectedUse)
            .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                machine,
                offset: applied_frame.prologue_byte_count,
                detail: "AArch64 DIT prologue failed to establish synchronized protection before body",
            })?;
    } else {
        apply_slice(
            &mut entry_state,
            prologue_bytes,
            applied_frame.prologue_function_offset,
            machine,
        )?;
    }

    let mut block_index_by_id = BTreeMap::new();
    for (idx, block) in fragment.blocks.iter().enumerate() {
        block_index_by_id.insert(block.block, idx);
    }
    let mut epilogue_by_return = BTreeMap::new();
    for epilogue in &applied_frame.epilogues {
        epilogue_by_return.insert(
            (epilogue.block, epilogue.return_instruction),
            (epilogue.function_offset, epilogue.byte_count),
        );
    }

    let mut entry_states: Vec<Option<FinalTimingState>> = vec![None; fragment.blocks.len()];
    entry_states[0] = Some(entry_state);
    let mut worklist = VecDeque::new();
    worklist.push_back(0usize);

    while let Some(block_idx) = worklist.pop_front() {
        let mut state = entry_states[block_idx]
            .clone()
            .expect("queued block has final timing state");
        let block = &fragment.blocks[block_idx];
        let mut ended_block = false;
        let mut successors: Vec<usize> = Vec::new();

        for row in &block.instructions {
            match &row.control {
                Control::Return { .. } | Control::TailCall { .. } => {
                    if let Some(&(epi_off, epi_len)) =
                        epilogue_by_return.get(&(block.block, row.instruction))
                    {
                        let start = usize::try_from(epi_off).map_err(|_| {
                            FunctionTextLayoutError::InvalidAarch64TimingState {
                                machine,
                                offset: epi_off,
                                detail: "AArch64 epilogue offset overflow",
                            }
                        })?;
                        let len = usize::try_from(epi_len).map_err(|_| {
                            FunctionTextLayoutError::InvalidAarch64TimingState {
                                machine,
                                offset: epi_off,
                                detail: "AArch64 epilogue length overflow",
                            }
                        })?;
                        let end = start.checked_add(len).ok_or(
                            FunctionTextLayoutError::InvalidAarch64TimingState {
                                machine,
                                offset: epi_off,
                                detail: "AArch64 epilogue span overflow",
                            },
                        )?;
                        let epi_bytes = fragment.bytes.get(start..end).ok_or(
                            FunctionTextLayoutError::InvalidAarch64TimingState {
                                machine,
                                offset: epi_off,
                                detail: "AArch64 epilogue span out of bounds",
                            },
                        )?;
                        if let Some(dit_offset) = dit_save_offset_bytes {
                            let offset = u32::try_from(dit_offset).map_err(|_| {
                                FunctionTextLayoutError::InvalidAarch64TimingState {
                                    machine,
                                    offset: epi_off,
                                    detail: "AArch64 DIT save slot offset exceeds u32",
                                }
                            })?;
                            let expected_restore =
                                isa_aarch64::encode_restore_dit_from_sp_displacement(offset)
                                    .map_err(|_| {
                                        FunctionTextLayoutError::InvalidAarch64TimingState {
                                            machine,
                                            offset: epi_off,
                                            detail: "AArch64 DIT save slot offset is not 8-byte aligned",
                                        }
                                    })?;
                            if !epi_bytes.starts_with(&expected_restore) {
                                return Err(FunctionTextLayoutError::InvalidAarch64TimingState {
                                    machine,
                                    offset: epi_off,
                                    detail: "AArch64 DIT epilogue does not start with canonical reload/restore sequence",
                                });
                            }
                            let slot = SaveCarrier::FrameSlot(offset);
                            let reg9 = SaveCarrier::Register(9);
                            state
                                .tracker
                                .apply(TimingStateEvent::MoveSave {
                                    src: slot,
                                    dst: reg9,
                                })
                                .map_err(|_| {
                                    FunctionTextLayoutError::InvalidAarch64TimingState {
                                        machine,
                                        offset: epi_off,
                                        detail: "AArch64 DIT epilogue reload failed final timing-state check",
                                    }
                                })?;
                            state
                                .tracker
                                .apply(TimingStateEvent::RestoreFromSave { save_source: reg9 })
                                .map_err(|_| {
                                    FunctionTextLayoutError::InvalidAarch64TimingState {
                                        machine,
                                        offset: epi_off,
                                        detail: "AArch64 DIT epilogue `msr DIT, x9` failed final timing-state check",
                                    }
                                })?;
                            state.live_saves.retain(|&c| c != slot && c != reg9);
                            apply_slice(
                                &mut state,
                                &epi_bytes[expected_restore.len()..],
                                epi_off + expected_restore.len() as u64,
                                machine,
                            )?;
                        } else {
                            apply_slice(&mut state, epi_bytes, epi_off, machine)?;
                        }
                    }
                    apply_slice(&mut state, &row.bytes, row.offset, machine)?;
                    state
                        .tracker
                        .apply(TimingStateEvent::NonTerminalExit)
                        .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                            machine,
                            offset: row.offset,
                            detail: "AArch64 function exits with an unrestored DIT timing interval in final emitted code",
                        })?;
                    ended_block = true;
                }
                Control::Crash { .. }
                | Control::OperationTrap { .. }
                | Control::EliminateEmpty { .. }
                | Control::HostedExitProcess { .. }
                | Control::PrivilegeExit { .. }
                | Control::InternalCall {
                    owner: target_vocabulary::CallSiteOwner::InvokeNoNormal(_),
                    ..
                } => {
                    apply_slice(&mut state, &row.bytes, row.offset, machine)?;
                    state
                        .tracker
                        .apply(TimingStateEvent::TerminalExit)
                        .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                            machine,
                            offset: row.offset,
                            detail: "AArch64 terminal exit rejected by final timing-state tracker",
                        })?;
                    ended_block = true;
                }
                Control::NormalizedForeignCall { .. } => {
                    // If the normalized foreign call is wrapped with automatic DIT
                    // restore-before-call / re-enter-after-call, split verification at
                    // the `bl #0` instruction (`0x9400_0000`) so the restore closes the
                    // interval before the opaque call check and re-entry reopens a fresh
                    // synchronized interval afterward.
                    let bl_offset = row
                        .bytes
                        .as_chunks::<4>()
                        .0
                        .iter()
                        .position(|chunk| u32::from_le_bytes(*chunk) == 0x9400_0000)
                        .map(|word_index| word_index * 4);
                    if let Some(bl_off) = bl_offset {
                        apply_slice(&mut state, &row.bytes[..bl_off], row.offset, machine)?;
                        state
                            .tracker
                            .apply(TimingStateEvent::Call {
                                preserves_timing_state: false,
                            })
                            .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                                machine,
                                offset: row.offset + bl_off as u64,
                                detail: "opaque foreign call executed inside an open AArch64 DIT timing interval in final emitted code",
                            })?;
                        apply_slice(
                            &mut state,
                            &row.bytes[bl_off + 4..],
                            row.offset + (bl_off + 4) as u64,
                            machine,
                        )?;
                    } else {
                        apply_slice(&mut state, &row.bytes, row.offset, machine)?;
                        state
                            .tracker
                            .apply(TimingStateEvent::Call {
                                preserves_timing_state: false,
                            })
                            .map_err(|_| FunctionTextLayoutError::InvalidAarch64TimingState {
                                machine,
                                offset: row.offset,
                                detail: "opaque foreign call executed inside an open AArch64 DIT timing interval in final emitted code",
                            })?;
                    }
                }
                Control::Jump { .. } => {
                    apply_slice(&mut state, &row.bytes, row.offset, machine)?;
                    if let Some(ResolvedBranchEvidence::Jump(jump)) = row.branch.as_deref() {
                        if let Some(&target_idx) = block_index_by_id.get(&jump.target_block) {
                            successors.push(target_idx);
                        }
                        ended_block = true;
                    }
                }
                Control::ConditionalBranch { .. } => {
                    apply_slice(&mut state, &row.bytes, row.offset, machine)?;
                    if let Some(ResolvedBranchEvidence::Conditional(cond)) = row.branch.as_deref() {
                        if let Some(&taken_idx) = block_index_by_id.get(&cond.when_taken_block) {
                            successors.push(taken_idx);
                        }
                        if let Some(&fall_idx) = block_index_by_id.get(&cond.when_fallthrough_block)
                        {
                            successors.push(fall_idx);
                        }
                        ended_block = true;
                    }
                }
                Control::None | Control::InternalCall { .. } => {
                    if row.alternative.family
                        == selected_instructions::MachineAlternativeFamily::CpuFeatureProbe
                    {
                        // An inline AArch64 `CpuFeatureProbe` saves and restores all
                        // live GPRs around the hosted probe call, then loads its
                        // boolean result via `ldr x<dest>, [sp, #672]` before
                        // branching over its trailing ASCII sysctl name bytes.
                        for chunk in row.bytes.as_chunks::<4>().0 {
                            let word = u32::from_le_bytes(*chunk);
                            if (word & 0xffff_ffe0) == (0xf940_03e0 | (84 << 10)) {
                                let dest = u16::from((word & 31) as u8);
                                if dest < 31 {
                                    apply_overwrite(
                                        &mut state,
                                        SaveCarrier::Register(dest),
                                        machine,
                                        row.offset,
                                    )?;
                                }
                                break;
                            }
                        }
                    } else {
                        apply_slice(&mut state, &row.bytes, row.offset, machine)?;
                    }
                }
            }
        }

        if !ended_block && block_idx + 1 < fragment.blocks.len() {
            successors.push(block_idx + 1);
        }

        for succ_idx in successors {
            if let Some(existing) = &entry_states[succ_idx] {
                let joined_tracker = existing.tracker.join(&state.tracker).map_err(|_| {
                    FunctionTextLayoutError::InvalidAarch64TimingState {
                        machine,
                        offset: fragment.blocks[succ_idx].offset,
                        detail: "AArch64 control-flow join has mismatched DIT timing state in final emitted code",
                    }
                })?;
                let joined_live_saves: Vec<SaveCarrier> = existing
                    .live_saves
                    .iter()
                    .copied()
                    .filter(|carrier| state.live_saves.contains(carrier))
                    .collect();
                if joined_tracker != existing.tracker || joined_live_saves != existing.live_saves {
                    entry_states[succ_idx] = Some(FinalTimingState {
                        tracker: joined_tracker,
                        live_saves: joined_live_saves,
                    });
                    worklist.push_back(succ_idx);
                }
            } else {
                entry_states[succ_idx] = Some(state.clone());
                worklist.push_back(succ_idx);
            }
        }
    }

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

#[cfg(test)]
mod final_timing_state_tests {
    use super::verify_final_aarch64_timing_state;
    use machine_code::{
        FunctionAppliedFrameEpilogue, FunctionAppliedFrameProtocol, FunctionFragment,
        FunctionFragmentBlockSpan, FunctionFragmentControlProvenance as Control,
        FunctionFragmentInstructionSpan, FunctionFragmentSuccessorProvenance, InstructionBytes,
        ResolvedBranchEvidence, ResolvedConditionalBranchEvidence,
        ResolvedConditionalBranchPredicate, ResolvedJumpEvidence,
    };
    use selected_instructions::{
        MachineAlternativeFamily, MachineAlternativeKey, MachineEncodedEffects, SelectedBlockId,
        SelectedInstructionId, SelectedInstructionProvenance, SelectedSuccessorRole,
    };
    use semantic_vocabulary::{BlockId, EdgeId, InvocationSite, MachineId, OperationId};
    use std::sync::Arc;
    use target::{Aarch64FeatureSet, Aarch64TargetFeature};
    use target_vocabulary::TerminalPsiProvenance;

    fn words_to_bytes(words: &[u32]) -> Vec<u8> {
        words.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    fn dummy_provenance() -> TerminalPsiProvenance {
        TerminalPsiProvenance::default()
    }

    fn dummy_succ(
        block: SelectedBlockId,
        role: SelectedSuccessorRole,
    ) -> Arc<FunctionFragmentSuccessorProvenance> {
        Arc::new(FunctionFragmentSuccessorProvenance {
            role,
            psi_edge: Some(EdgeId::new(1).unwrap()),
            block,
            source_target: BlockId::new(1).unwrap(),
            bindings: Vec::new(),
            work: Vec::new(),
        })
    }

    fn row(
        id: u32,
        offset: u64,
        words: &[u32],
        control: Control,
        branch: Option<ResolvedBranchEvidence>,
    ) -> FunctionFragmentInstructionSpan {
        FunctionFragmentInstructionSpan {
            instruction: SelectedInstructionId(id),
            alternative: MachineAlternativeKey {
                family: MachineAlternativeFamily::CopyI64,
                variant: 0,
            },
            offset,
            bytes: InstructionBytes::from_slice(&words_to_bytes(words)),
            provenance: SelectedInstructionProvenance::default(),
            control,
            branch: branch.map(Arc::new),
            internal_machine_fixup: None,
            normalized_foreign_call_fixup: None,
            image_address_fixup: None,
        }
    }

    fn build_single_block_fragment(
        prologue: &[u8],
        body_rows: Vec<(Vec<u32>, Control)>,
        epilogue: &[u8],
    ) -> (FunctionFragment, FunctionAppliedFrameProtocol) {
        let machine = MachineId::new(1).unwrap();
        let block_id = SelectedBlockId(0);
        let mut bytes = prologue.to_vec();
        let mut rows = Vec::new();
        let mut epilogues = Vec::new();
        for (idx, (words, control)) in body_rows.into_iter().enumerate() {
            let inst_id = SelectedInstructionId(idx as u32);
            if matches!(control, Control::Return { .. } | Control::TailCall { .. })
                && !epilogue.is_empty()
            {
                epilogues.push(FunctionAppliedFrameEpilogue {
                    block: block_id,
                    return_instruction: inst_id,
                    psi_return_edge: EdgeId::new(1).unwrap(),
                    function_offset: bytes.len() as u64,
                    byte_count: epilogue.len() as u64,
                });
                bytes.extend_from_slice(epilogue);
            }
            let row_offset = bytes.len() as u64;
            let row_bytes = words_to_bytes(&words);
            bytes.extend_from_slice(&row_bytes);
            rows.push(row(idx as u32, row_offset, &words, control, None));
        }
        let byte_count = bytes.len() as u64;
        let fragment = FunctionFragment {
            machine,
            attachment: None,
            provenance: dummy_provenance(),
            byte_count,
            bytes,
            blocks: vec![FunctionFragmentBlockSpan {
                block: block_id,
                offset: prologue.len() as u64,
                byte_count: byte_count - prologue.len() as u64,
                instructions: rows,
            }],
        };
        let applied = FunctionAppliedFrameProtocol {
            machine,
            prologue_function_offset: 0,
            prologue_byte_count: prologue.len() as u64,
            epilogues,
        };
        (fragment, applied)
    }

    #[test]
    fn final_aarch64_dit_verifier_admits_automatic_small_and_large_frames_and_explicit_asm() {
        let ret_word = 0xd65f_03c0u32;
        let ret_ctrl = Control::Return {
            psi_return_edge: EdgeId::new(1).unwrap(),
        };
        // 1. Automatic DIT frame (small offset 16 and large offset 40960 > 32 KiB).
        for dit_offset in [16u32, 40960u32] {
            let pro = isa_aarch64::encode_enter_dit_to_sp_displacement(dit_offset).unwrap();
            let epi = isa_aarch64::encode_restore_dit_from_sp_displacement(dit_offset).unwrap();
            // Body clobbers x9 (`movz x9, #0`) and calls an internal helper (`bl #0`);
            // the DIT save survives in the stack slot.
            let (frag, frame) = build_single_block_fragment(
                &pro,
                vec![
                    (vec![0xd280_0009, 0x9400_0000], Control::None),
                    (vec![ret_word], ret_ctrl.clone()),
                ],
                &epi,
            );
            verify_final_aarch64_timing_state(
                &frag,
                &frame,
                Aarch64FeatureSet::EMPTY,
                Some(u64::from(dit_offset)),
                true,
            )
            .expect("canonical automatic DIT frame must pass final verifier");
        }

        // 2. Explicit inline-asm save, move, nested save, spill/reload, and LIFO restore.
        let mrs_x9 = isa_aarch64::MRS_DIT_BASE | 9;
        let mov_x10_x9 = 0xaa09_03eau32;
        let mrs_x11 = isa_aarch64::MRS_DIT_BASE | 11;
        let str_x11_sp8 = 0xf900_07ebu32;
        let movz_x11_0 = 0xd280_000bu32;
        let ldr_x12_sp8 = 0xf940_07ecu32;
        let msr_x12 = isa_aarch64::MSR_DIT_REG_BASE | 12;
        let msr_x10 = isa_aarch64::MSR_DIT_REG_BASE | 10;
        let (frag, frame) = build_single_block_fragment(
            &[],
            vec![
                (
                    vec![
                        mrs_x9,
                        mov_x10_x9,
                        isa_aarch64::MSR_DIT_IMM1,
                        mrs_x11,
                        str_x11_sp8,
                        isa_aarch64::MSR_DIT_IMM1,
                        isa_aarch64::SB_BARRIER,
                        movz_x11_0,
                        ldr_x12_sp8,
                        msr_x12,
                        msr_x10,
                    ],
                    Control::None,
                ),
                (vec![ret_word], ret_ctrl),
            ],
            &[],
        );
        verify_final_aarch64_timing_state(&frag, &frame, Aarch64FeatureSet::EMPTY, None, false)
            .expect("valid explicit nested DIT with move and stack spill/reload must pass");
    }

    #[test]
    fn final_aarch64_dit_verifier_rejects_tampering_and_policy_violations() {
        let ret_word = 0xd65f_03c0u32;
        let ret_ctrl = Control::Return {
            psi_return_edge: EdgeId::new(1).unwrap(),
        };
        let mrs_x9 = isa_aarch64::MRS_DIT_BASE | 9;
        let msr_x9 = isa_aarch64::MSR_DIT_REG_BASE | 9;
        let movz_x9_0 = 0xd280_0009u32;

        // 0. Stripped DIT frame on a secret AArch64 function must fail closed.
        let (stripped_frag, stripped_frame) = build_single_block_fragment(
            &[],
            vec![
                (vec![movz_x9_0], Control::None),
                (vec![ret_word], ret_ctrl.clone()),
            ],
            &[],
        );
        assert!(
            verify_final_aarch64_timing_state(
                &stripped_frag,
                &stripped_frame,
                Aarch64FeatureSet::EMPTY,
                None,
                true,
            )
            .is_err(),
            "secret AArch64 function without DIT protection must fail closed"
        );
        verify_final_aarch64_timing_state(
            &stripped_frag,
            &stripped_frame,
            Aarch64FeatureSet::EMPTY,
            None,
            false,
        )
        .expect("public AArch64 function without DIT ops remains admitted");

        // 1. Forbidden `msr DIT, #0`.
        let (frag, frame) = build_single_block_fragment(
            &[],
            vec![
                (vec![isa_aarch64::MSR_DIT_IMM0], Control::None),
                (vec![ret_word], ret_ctrl.clone()),
            ],
            &[],
        );
        assert!(
            verify_final_aarch64_timing_state(&frag, &frame, Aarch64FeatureSet::EMPTY, None, false)
                .is_err()
        );

        // 2. Disabled `Feature::Dit` and disabled `Feature::Sb`.
        let (valid_frag, valid_frame) = build_single_block_fragment(
            &[],
            vec![
                (
                    vec![
                        mrs_x9,
                        isa_aarch64::MSR_DIT_IMM1,
                        isa_aarch64::SB_BARRIER,
                        msr_x9,
                    ],
                    Control::None,
                ),
                (vec![ret_word], ret_ctrl.clone()),
            ],
            &[],
        );
        assert!(
            verify_final_aarch64_timing_state(
                &valid_frag,
                &valid_frame,
                Aarch64FeatureSet::EMPTY.with(Aarch64TargetFeature::Dit),
                None,
                false,
            )
            .is_err()
        );
        assert!(
            verify_final_aarch64_timing_state(
                &valid_frag,
                &valid_frame,
                Aarch64FeatureSet::EMPTY.with(Aarch64TargetFeature::Sb),
                None,
                false,
            )
            .is_err()
        );

        // 3. Overwritten save register before restore.
        let (frag, frame) = build_single_block_fragment(
            &[],
            vec![
                (
                    vec![
                        mrs_x9,
                        isa_aarch64::MSR_DIT_IMM1,
                        isa_aarch64::SB_BARRIER,
                        movz_x9_0,
                        msr_x9,
                    ],
                    Control::None,
                ),
                (vec![ret_word], ret_ctrl.clone()),
            ],
            &[],
        );
        assert!(
            verify_final_aarch64_timing_state(&frag, &frame, Aarch64FeatureSet::EMPTY, None, false)
                .is_err()
        );

        // 4. Unrestored return.
        let (frag, frame) = build_single_block_fragment(
            &[],
            vec![
                (
                    vec![mrs_x9, isa_aarch64::MSR_DIT_IMM1, isa_aarch64::SB_BARRIER],
                    Control::None,
                ),
                (vec![ret_word], ret_ctrl.clone()),
            ],
            &[],
        );
        assert!(
            verify_final_aarch64_timing_state(&frag, &frame, Aarch64FeatureSet::EMPTY, None, false)
                .is_err()
        );

        // 5. Opaque foreign call inside open DIT interval.
        let (frag, frame) = build_single_block_fragment(
            &[],
            vec![
                (
                    vec![mrs_x9, isa_aarch64::MSR_DIT_IMM1, isa_aarch64::SB_BARRIER],
                    Control::None,
                ),
                (
                    vec![0x9400_0000],
                    Control::NormalizedForeignCall {
                        invocation_site: InvocationSite::Operation(OperationId::new(1).unwrap()),
                        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                        ordinal: 0,
                    },
                ),
                (vec![msr_x9], Control::None),
                (vec![ret_word], ret_ctrl.clone()),
            ],
            &[],
        );
        assert!(
            verify_final_aarch64_timing_state(&frag, &frame, Aarch64FeatureSet::EMPTY, None, false)
                .is_err()
        );

        // 5b. Opaque foreign call wrapped with automatic DIT restore-before-call and
        //     re-enter-after-call around `bl #0` passes final timing-state verification.
        let dit_slot = 16u32;
        let prologue_wrapped = isa_aarch64::encode_enter_dit_to_sp_displacement(dit_slot).unwrap();
        let epilogue_wrapped =
            isa_aarch64::encode_restore_dit_from_sp_displacement(dit_slot).unwrap();
        let mut wrapped_call_bytes = Vec::new();
        wrapped_call_bytes.extend_from_slice(&epilogue_wrapped);
        wrapped_call_bytes.extend_from_slice(&0x9400_0000u32.to_le_bytes());
        wrapped_call_bytes.extend_from_slice(&prologue_wrapped);
        let wrapped_call_words: Vec<u32> = wrapped_call_bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|chunk| u32::from_le_bytes(*chunk))
            .collect();
        let (frag, frame) = build_single_block_fragment(
            &prologue_wrapped,
            vec![
                (
                    wrapped_call_words,
                    Control::NormalizedForeignCall {
                        invocation_site: InvocationSite::Operation(OperationId::new(1).unwrap()),
                        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                        ordinal: 0,
                    },
                ),
                (vec![ret_word], ret_ctrl.clone()),
            ],
            &epilogue_wrapped,
        );
        verify_final_aarch64_timing_state(
            &frag,
            &frame,
            Aarch64FeatureSet::EMPTY,
            Some(u64::from(dit_slot)),
            true,
        )
        .expect("DIT-wrapped opaque foreign call must pass final timing-state verification");

        // 6. Mismatched control-flow join (block 0 enables DIT -> branches to block 2 with
        //    active depth 1, falls through to block 1 which restores DIT -> jumps to block 2
        //    with active depth 0).
        let machine = MachineId::new(2).unwrap();
        let b0 = SelectedBlockId(0);
        let b1 = SelectedBlockId(1);
        let b2 = SelectedBlockId(2);
        let dummy_effects = Arc::new(MachineEncodedEffects::fallthrough_v1(
            Vec::new(),
            Vec::new(),
        ));
        let r0 = row(
            0,
            0,
            &[mrs_x9, isa_aarch64::MSR_DIT_IMM1, isa_aarch64::SB_BARRIER],
            Control::None,
            None,
        );
        let r1 = row(
            1,
            12,
            &[0x5400_0040],
            Control::ConditionalBranch {
                predicate: ResolvedConditionalBranchPredicate::ZeroV1,
                when_taken: dummy_succ(b2, SelectedSuccessorRole::Semantic),
                when_fallthrough: dummy_succ(b1, SelectedSuccessorRole::Semantic),
            },
            Some(ResolvedBranchEvidence::Conditional(
                ResolvedConditionalBranchEvidence {
                    predicate: ResolvedConditionalBranchPredicate::ZeroV1,
                    source_block: b0,
                    when_taken_edge: Some(EdgeId::new(1).unwrap()),
                    when_taken_block: b2,
                    when_taken_offset: 24,
                    when_fallthrough_edge: Some(EdgeId::new(2).unwrap()),
                    when_fallthrough_block: b1,
                    when_fallthrough_offset: 16,
                    byte_displacement: 12,
                    decoded_register_reads: Arc::from([]),
                    decoded_effects: Arc::clone(&dummy_effects),
                },
            )),
        );
        let r2 = row(2, 16, &[msr_x9], Control::None, None);
        let r3 = row(
            3,
            20,
            &[0x1400_0001],
            Control::Jump {
                successor: dummy_succ(b2, SelectedSuccessorRole::Semantic),
            },
            Some(ResolvedBranchEvidence::Jump(ResolvedJumpEvidence {
                source_block: b1,
                target_edge: Some(EdgeId::new(3).unwrap()),
                target_block: b2,
                target_offset: 24,
                byte_displacement: 4,
                decoded_effects: Arc::clone(&dummy_effects),
            })),
        );
        let r4 = row(4, 24, &[msr_x9], Control::None, None);
        let r5 = row(5, 28, &[ret_word], ret_ctrl.clone(), None);
        let mut all_bytes = Vec::new();
        for r in [&r0, &r1, &r2, &r3, &r4, &r5] {
            all_bytes.extend_from_slice(&r.bytes);
        }
        let join_frag = FunctionFragment {
            machine,
            attachment: None,
            provenance: dummy_provenance(),
            byte_count: all_bytes.len() as u64,
            bytes: all_bytes,
            blocks: vec![
                FunctionFragmentBlockSpan {
                    block: b0,
                    offset: 0,
                    byte_count: 16,
                    instructions: vec![r0, r1],
                },
                FunctionFragmentBlockSpan {
                    block: b1,
                    offset: 16,
                    byte_count: 8,
                    instructions: vec![r2, r3],
                },
                FunctionFragmentBlockSpan {
                    block: b2,
                    offset: 24,
                    byte_count: 8,
                    instructions: vec![r4, r5],
                },
            ],
        };
        let join_frame = FunctionAppliedFrameProtocol {
            machine,
            prologue_function_offset: 0,
            prologue_byte_count: 0,
            epilogues: Vec::new(),
        };
        assert!(
            verify_final_aarch64_timing_state(
                &join_frag,
                &join_frame,
                Aarch64FeatureSet::EMPTY,
                None,
                false,
            )
            .is_err()
        );

        // 7. Diamond CFG fixpoint: block 0 saves DIT in x9, moves a copy to x10, enables+sb,
        //    and branches to block 2 (x9 still live) or falls through to block 1 (clobbers x9,
        //    leaving only x10 live) -> jumps to block 2, which restores from x9.
        //    Re-queuing block 2 after the join intersection must catch the clobbered x9 restore.
        let mov_x10_x9 = 0xaa09_03eau32;
        let d0 = row(
            0,
            0,
            &[
                mrs_x9,
                mov_x10_x9,
                isa_aarch64::MSR_DIT_IMM1,
                isa_aarch64::SB_BARRIER,
            ],
            Control::None,
            None,
        );
        let d1 = row(
            1,
            16,
            &[0x5400_0040],
            Control::ConditionalBranch {
                predicate: ResolvedConditionalBranchPredicate::ZeroV1,
                when_taken: dummy_succ(b2, SelectedSuccessorRole::Semantic),
                when_fallthrough: dummy_succ(b1, SelectedSuccessorRole::Semantic),
            },
            Some(ResolvedBranchEvidence::Conditional(
                ResolvedConditionalBranchEvidence {
                    predicate: ResolvedConditionalBranchPredicate::ZeroV1,
                    source_block: b0,
                    when_taken_edge: Some(EdgeId::new(1).unwrap()),
                    when_taken_block: b2,
                    when_taken_offset: 28,
                    when_fallthrough_edge: Some(EdgeId::new(2).unwrap()),
                    when_fallthrough_block: b1,
                    when_fallthrough_offset: 20,
                    byte_displacement: 12,
                    decoded_register_reads: Arc::from([]),
                    decoded_effects: Arc::clone(&dummy_effects),
                },
            )),
        );
        let d2 = row(2, 20, &[movz_x9_0], Control::None, None);
        let d3 = row(
            3,
            24,
            &[0x1400_0001],
            Control::Jump {
                successor: dummy_succ(b2, SelectedSuccessorRole::Semantic),
            },
            Some(ResolvedBranchEvidence::Jump(ResolvedJumpEvidence {
                source_block: b1,
                target_edge: Some(EdgeId::new(3).unwrap()),
                target_block: b2,
                target_offset: 28,
                byte_displacement: 4,
                decoded_effects: dummy_effects,
            })),
        );
        let d4 = row(4, 28, &[msr_x9], Control::None, None);
        let d5 = row(5, 32, &[ret_word], ret_ctrl, None);
        let mut diamond_bytes = Vec::new();
        for r in [&d0, &d1, &d2, &d3, &d4, &d5] {
            diamond_bytes.extend_from_slice(&r.bytes);
        }
        let diamond_frag = FunctionFragment {
            machine,
            attachment: None,
            provenance: dummy_provenance(),
            byte_count: diamond_bytes.len() as u64,
            bytes: diamond_bytes,
            blocks: vec![
                FunctionFragmentBlockSpan {
                    block: b0,
                    offset: 0,
                    byte_count: 20,
                    instructions: vec![d0, d1],
                },
                FunctionFragmentBlockSpan {
                    block: b1,
                    offset: 20,
                    byte_count: 8,
                    instructions: vec![d2, d3],
                },
                FunctionFragmentBlockSpan {
                    block: b2,
                    offset: 28,
                    byte_count: 8,
                    instructions: vec![d4, d5],
                },
            ],
        };
        assert!(
            verify_final_aarch64_timing_state(
                &diamond_frag,
                &join_frame,
                Aarch64FeatureSet::EMPTY,
                None,
                false,
            )
            .is_err(),
            "diamond CFG join that narrows live saves must re-verify successor and reject clobbered restore"
        );
    }
}
