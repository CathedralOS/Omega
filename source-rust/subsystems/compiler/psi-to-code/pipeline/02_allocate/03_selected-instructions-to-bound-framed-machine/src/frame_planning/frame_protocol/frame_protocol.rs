//! Choose every frame register and save/restore recipe before encoding.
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
    let plan_one = |function: &machine_code::FunctionTargetFrameLayout| {
        let committed_bytes = committed_extent(function)
            .ok_or(TargetFrameProtocolEncodingError::NonCanonicalEncoding)?;
        if !continuation.admits(function.return_address) {
            return Err(TargetFrameProtocolEncodingError::UnsupportedReturnAddressCustody);
        }
        let recipe = match codec {
            FrameProtocolCodec::X86_64 => {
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
                    .map_err(TargetFrameProtocolEncodingError::X86)?,
                )
            }
            FrameProtocolCodec::Aarch64 => {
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
        Ok(PlannedFrameFunction {
            machine: function.machine,
            effects,
            recipe,
        })
    };
    let functions = if worker_budget::current_workers() > 1 && frame.plan().functions.len() >= 2 {
        use worker_budget::prelude::*;
        frame
            .plan()
            .functions
            .par_iter()
            .map(plan_one)
            .collect::<Result<Vec<_>, _>>()?
    } else {
        frame
            .plan()
            .functions
            .iter()
            .map(plan_one)
            .collect::<Result<Vec<_>, _>>()?
    };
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
    let model = environment.physical().model();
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
        let name = model
            .view(restore.view)
            .ok_or("frame effect names an unknown register")?
            .name
            .as_str();
        let register = match architecture {
            Architecture::X86_64 => match name {
                "rax" => Some(R::X86Rax),
                "rcx" => Some(R::X86Rcx),
                "rdx" => Some(R::X86Rdx),
                "rbx" => Some(R::X86Rbx),
                "rsp" => Some(R::X86Rsp),
                "rbp" => Some(R::X86Rbp),
                "rsi" => Some(R::X86Rsi),
                "rdi" => Some(R::X86Rdi),
                "r8" => Some(R::X86R8),
                "r9" => Some(R::X86R9),
                "r10" => Some(R::X86R10),
                "r11" => Some(R::X86R11),
                "r12" => Some(R::X86R12),
                "r13" => Some(R::X86R13),
                "r14" => Some(R::X86R14),
                "r15" => Some(R::X86R15),
                _ => name
                    .strip_prefix("xmm")
                    .and_then(|number| number.parse::<u8>().ok())
                    .filter(|number| *number < 16)
                    .map(R::X86Xmm),
            },
            Architecture::Aarch64 => name
                .strip_prefix('x')
                .and_then(|number| number.parse::<u8>().ok())
                .filter(|number| *number < 31)
                .map(R::Aarch64X)
                .or_else(|| {
                    name.strip_prefix('d')
                        .and_then(|number| number.parse::<u8>().ok())
                        .filter(|number| *number < 32)
                        .map(R::Aarch64V)
                }),
            Architecture::Alpha | Architecture::Wasm32 | Architecture::Wasm64 => None,
        }
        .ok_or("frame effect has an unsupported preserved register")?;
        let size = u8::try_from(restore.size_bytes).map_err(|_| "frame effect size exceeds u8")?;
        let offset = u32::try_from(restore.frame_offset_bytes)
            .map_err(|_| "frame effect offset exceeds u32")?;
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
    Ok(effects)
}

#[cfg(test)]
mod tests;
