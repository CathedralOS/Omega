// We choose every prologue/epilogue save-restore instruction recipe and record
// its physical state effects from a validated target frame layout before encoding.
//
// `plan_target_frame_protocols` validates policy and root identities, selects the
// target codec (`X86_64` or `Aarch64`), and plans each function (in parallel when
// the worker budget allows). For each function we check return-address custody,
// reverse `unwind.restores` to build the prologue save slot list, delegate recipe
// construction to `target_x86_64` or `target_aarch64`, and compose the combined
// frame-allocation + save/restore `StateEffectsEvidence`. Bare leaf functions
// with zero committed bytes and no saves share one cached `PlannedFrameFunction`
// via `OnceLock` keyed on stack-probe interval so we do not replan identical
// empty prologues across a crate.

// Scope boundary: we turn an already-validated frame layout into target recipes
// and effect evidence. We do not compute stack geometry (`frame_layout`) or emit
// machine bytes (`native-encoding`).

// Provenance: unit tests for frame protocol effect planning live in `tests.rs`.

use frame_admission::frame_layout::{
    ValidatedTargetFrameLayout, committed_extent, frame_unwind_policy,
};
use frame_admission::frame_protocol::{
    FrameProtocolCodec, TargetFrameProtocolEncodingError, frame_protocol_codec,
};
use machine_code::TargetFrameProtocolEncodingPolicy;
use physical_recipes::frame_protocol as recipes;
use recipes::FrameProtocolInstructions;
use recipes::{FrameRecipe, PlannedFrameFunction};
use register_environment::ValidatedTargetRegisterEnvironment;
use target::Architecture;
pub type PlannedTargetFrameProtocols =
    recipes::PlannedTargetFrameProtocols<crate::FrameRecipeOrigin>;
pub(crate) fn plan_function_frame_protocol(
    function: &machine_code::FunctionTargetFrameLayout,
    environment: &ValidatedTargetRegisterEnvironment,
    bare_leaf: &mut Option<(u64, PlannedFrameFunction)>,
) -> Result<PlannedFrameFunction, TargetFrameProtocolEncodingError> {
    let codec = frame_protocol_codec(environment.target())
        .ok_or(TargetFrameProtocolEncodingError::UnsupportedTarget)?;
    let continuation = frame_unwind_policy(environment.target())
        .ok_or(TargetFrameProtocolEncodingError::UnsupportedTarget)?
        .continuation;
    plan_function_with_codec(function, environment, codec, continuation, bare_leaf)
}

fn plan_function_with_codec(
    function: &machine_code::FunctionTargetFrameLayout,
    environment: &ValidatedTargetRegisterEnvironment,
    codec: FrameProtocolCodec,
    continuation: frame_admission::frame_layout::FrameContinuationCustody,
    bare_leaf: &mut Option<(u64, PlannedFrameFunction)>,
) -> Result<PlannedFrameFunction, TargetFrameProtocolEncodingError> {
    let committed_bytes =
        committed_extent(function).ok_or(TargetFrameProtocolEncodingError::NonCanonicalEncoding)?;
    if !continuation.admits(function.return_address) {
        return Err(TargetFrameProtocolEncodingError::UnsupportedReturnAddressCustody);
    }
    let frameless = !function.contains_call
        && function.frame_size_bytes == 0
        && committed_bytes == 0
        && function.local_storage_slots.is_empty()
        && function.callee_save_slots.is_empty()
        && function.unwind.restores.is_empty()
        && function.stack_probe.touches == 0
        && function.aarch64_dit_save_offset_bytes.is_none();
    let interval = function.stack_probe.interval_bytes;
    if frameless
        && let Some((cached_interval, plan)) = bare_leaf.as_ref()
        && *cached_interval == interval
    {
        return Ok(PlannedFrameFunction {
            machine: function.machine,
            ..plan.clone()
        });
    }
    let recipe = match codec {
        FrameProtocolCodec::X86_64 => {
            // `unwind.restores` is ordered for epilogue restoration; prologue
            // saves visit the same slots in reverse order.
            let slots = function
                .unwind
                .restores
                .iter()
                .rev()
                .map(|restore| target_x86_64::X86_64FrameSlot {
                    view: restore.view,
                    offset_bytes: restore.frame_offset_bytes,
                    size_bytes: restore.size_bytes,
                })
                .collect::<Vec<_>>();
            FrameRecipe::X86(
                target_x86_64::plan_system_v_amd64_frame_protocol(
                    environment.physical(),
                    committed_bytes,
                    target_x86_64::X86_64StackProbe {
                        interval_bytes: function.stack_probe.interval_bytes,
                        touches: function.stack_probe.touches,
                    },
                    &slots,
                )
                .map_err(TargetFrameProtocolEncodingError::X86)?
                .with_vex_xmm_saves(function.use_vex_xmm_saves),
            )
        }
        FrameProtocolCodec::Aarch64 => {
            // `unwind.restores` is ordered for epilogue restoration; prologue
            // saves visit the same slots in reverse order.
            let slots = function
                .unwind
                .restores
                .iter()
                .rev()
                .map(|restore| target_aarch64::Aarch64FrameSlot {
                    view: restore.view,
                    offset_bytes: restore.frame_offset_bytes,
                    size_bytes: restore.size_bytes,
                })
                .collect::<Vec<_>>();
            FrameRecipe::Aarch64(
                target_aarch64::plan_aapcs64_frame_protocol(
                    environment.physical(),
                    committed_bytes,
                    target_aarch64::Aarch64StackProbe {
                        interval_bytes: function.stack_probe.interval_bytes,
                        touches: function.stack_probe.touches,
                    },
                    &slots,
                )
                .map_err(TargetFrameProtocolEncodingError::Aarch64)?
                .with_dit_save_offset(function.aarch64_dit_save_offset_bytes)
                .map_err(TargetFrameProtocolEncodingError::Aarch64)?,
            )
        }
    };
    let scratch = match &recipe {
        FrameRecipe::X86(_) => None,
        FrameRecipe::Aarch64(recipe) => recipe.address_scratch(),
    };
    let effects = plan_frame_protocol_effects(function, environment, scratch)
        .map_err(|_| TargetFrameProtocolEncodingError::NonCanonicalEncoding)?;
    let plan = PlannedFrameFunction {
        machine: function.machine,
        effects,
        recipe,
    };
    if frameless {
        bare_leaf.get_or_insert_with(|| (interval, plan.clone()));
    }
    Ok(plan)
}

pub(crate) fn plan_target_frame_protocols(
    frame: &ValidatedTargetFrameLayout,
    environment: &ValidatedTargetRegisterEnvironment,
    policy: TargetFrameProtocolEncodingPolicy,
) -> Result<PlannedTargetFrameProtocols, TargetFrameProtocolEncodingError> {
    if policy != TargetFrameProtocolEncodingPolicy::CanonicalFixedFrameV1 {
        return Err(TargetFrameProtocolEncodingError::UnsupportedPolicy);
    }
    if frame.plan().target != environment.target()
        || frame.plan().register_environment != environment.identity()
        || frame.plan().physical_register_model != environment.physical().identity()
    {
        return Err(TargetFrameProtocolEncodingError::RootMismatch);
    }
    let codec = frame_protocol_codec(environment.target())
        .ok_or(TargetFrameProtocolEncodingError::UnsupportedTarget)?;
    let continuation = frame_unwind_policy(environment.target())
        .ok_or(TargetFrameProtocolEncodingError::UnsupportedTarget)?
        .continuation;
    // All bare leaves in this target share one empty save/restore recipe.
    // Keep the canonical target plan and its effects for correspondence.
    use worker_budget::prelude::*;
    let functions = frame
        .plan()
        .functions
        .par_iter()
        .map_init(
            || None,
            |bare_leaf, function| {
                plan_function_with_codec(function, environment, codec, continuation, bare_leaf)
            },
        )
        .collect::<Result<Vec<_>, _>>()?;
    Ok(PlannedTargetFrameProtocols::from_planner(
        crate::FrameRecipeOrigin(()),
        FrameProtocolInstructions {
            frame_layout: frame.shared_plan(),
            register_environment: environment.identity(),
            physical_register_model: environment.physical().identity(),
            target: environment.target(),
            policy,
            functions,
        },
    ))
}

fn plan_frame_protocol_effects(
    function: &machine_code::FunctionTargetFrameLayout,
    environment: &ValidatedTargetRegisterEnvironment,
    address_scratch: Option<u8>,
) -> Result<calling_conventions::StateEffectsEvidence, &'static str> {
    use calling_conventions::MachineRegister as R;
    use post_allocation_machine::adapters::AdapterOperation as Op;
    let architecture = environment.target().architecture;
    let physical = environment.physical();
    let committed = committed_extent(function)
        .and_then(|bytes| u32::try_from(bytes).ok())
        .ok_or("frame effect has an invalid committed extent")?;
    let scratch = R::Aarch64X(address_scratch.unwrap_or(16));
    let mut effects = Op::Frame {
        bytes: committed,
        interval: function.stack_probe.interval_bytes,
        touches: function.stack_probe.touches,
        enter: true,
    }
    .effects(architecture);
    for restore in &function.unwind.restores {
        let register = match architecture {
            Architecture::X86_64 => target_x86_64::x86_64_machine_register(physical, restore.view),
            Architecture::Aarch64 => {
                target_aarch64::aarch64_machine_register(physical, restore.view)
            }
            Architecture::Alpha
            | Architecture::Riscv64
            | Architecture::Wasm32
            | Architecture::Wasm64 => None,
        }
        .ok_or("frame effect has an unsupported preserved register")?;
        let size = u8::try_from(restore.size_bytes).map_err(|_| "frame effect size exceeds u8")?;
        let offset = u32::try_from(restore.frame_offset_bytes)
            .map_err(|_| "frame effect offset exceeds u32")?;
        // Compose both the prologue store (`load = false`) and epilogue load
        // (`load = true`) so the evidence records every register read and write.
        for load in [false, true] {
            effects = effects.compose(
                &Op::FrameMemory {
                    register,
                    offset,
                    size,
                    load,
                    scratch,
                }
                .effects(architecture),
            );
        }
    }
    if architecture == Architecture::Aarch64
        && let Some(dit_offset) = function.aarch64_dit_save_offset_bytes
    {
        let offset =
            u32::try_from(dit_offset).map_err(|_| "AArch64 DIT frame offset exceeds u32")?;
        for load in [false, true] {
            effects = effects.compose(
                &Op::FrameMemory {
                    register: R::Aarch64X(9),
                    offset,
                    size: 8,
                    load,
                    scratch,
                }
                .effects(architecture),
            );
        }
    }
    Ok(effects)
}

#[cfg(test)]
mod tests;
