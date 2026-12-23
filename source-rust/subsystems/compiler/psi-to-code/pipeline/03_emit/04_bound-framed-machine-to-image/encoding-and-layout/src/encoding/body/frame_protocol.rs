// We encode each function's planned prologue and epilogue frame recipes into
// dense byte and unwind-step arenas alongside the body's import and provider bindings.
use calling_conventions::frame_unwind::FrameProtocolStep;
use frame_admission::frame_protocol::TargetFrameProtocolEncodingError;
use machine_code::{
    FrameProtocolByteSpan, FrameProtocolStepSpan, FramedMachineProgram,
    FunctionTargetFrameProtocolEncoding, TargetFrameProtocolEncodingPlan,
};
use physical_recipes::frame_protocol::{
    FrameRecipe, PhysicalFrameProgram, PlannedTargetFrameProtocols,
};
use register_environment::ValidatedTargetRegisterEnvironment;
use std::sync::Arc;
pub(crate) fn encode_target_frame_protocols<Origin>(
    prepared: PlannedTargetFrameProtocols<Origin>,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<TargetFrameProtocolEncodingPlan, TargetFrameProtocolEncodingError> {
    if prepared.target() != environment.target()
        || prepared.register_environment() != environment.identity()
        || prepared.physical_register_model() != environment.physical().identity()
    {
        return Err(TargetFrameProtocolEncodingError::RootMismatch);
    }
    let planned = prepared.functions();
    let encode_one = |machine, recipe: &FrameRecipe| {
        let encoded = match recipe {
            FrameRecipe::X86(recipe) => isa_x86_64::encode_planned_system_v_amd64_frame_protocol(
                environment.physical(),
                recipe,
            )
            .map_err(TargetFrameProtocolEncodingError::X86)?,
            FrameRecipe::Aarch64(recipe) => {
                isa_aarch64::encode_planned_aapcs64_frame_protocol(environment.physical(), recipe)
                    .map_err(TargetFrameProtocolEncodingError::Aarch64)?
            }
        };
        Ok::<_, TargetFrameProtocolEncodingError>((machine, encoded))
    };
    let (functions, bytes, steps) = if worker_budget::current_workers() > 1 && planned.len() >= 2 {
        use worker_budget::prelude::*;
        let encoded_functions = planned
            .par_iter()
            .with_min_len(64)
            .map(|function| encode_one(function.machine(), function.recipe()))
            .collect::<Result<Vec<_>, _>>()?;
        let total_bytes: usize = encoded_functions
            .iter()
            .map(|(_, encoded)| encoded.prologue.len() + encoded.epilogue.len())
            .sum();
        let total_steps: usize = encoded_functions
            .iter()
            .map(|(_, encoded)| encoded.prologue_steps.len() + encoded.epilogue_steps.len())
            .sum();
        let mut bytes = Vec::with_capacity(total_bytes);
        let mut steps = Vec::with_capacity(total_steps);
        let mut functions = Vec::with_capacity(encoded_functions.len());
        for (machine, encoded) in encoded_functions {
            functions.push(FunctionTargetFrameProtocolEncoding {
                machine,
                prologue: append(&mut bytes, &encoded.prologue)?,
                epilogue: append(&mut bytes, &encoded.epilogue)?,
                prologue_steps: append_steps(&mut steps, &encoded.prologue_steps)?,
                epilogue_steps: append_steps(&mut steps, &encoded.epilogue_steps)?,
            });
        }
        (functions, bytes, steps)
    } else {
        let mut bytes = Vec::with_capacity(planned.len().saturating_mul(16));
        let mut steps = Vec::with_capacity(planned.len().saturating_mul(4));
        let mut functions = Vec::with_capacity(planned.len());
        for function in planned {
            let (machine, encoded) = encode_one(function.machine(), function.recipe())?;
            functions.push(FunctionTargetFrameProtocolEncoding {
                machine,
                prologue: append(&mut bytes, &encoded.prologue)?,
                epilogue: append(&mut bytes, &encoded.epilogue)?,
                prologue_steps: append_steps(&mut steps, &encoded.prologue_steps)?,
                epilogue_steps: append_steps(&mut steps, &encoded.epilogue_steps)?,
            });
        }
        (functions, bytes, steps)
    };
    let plan = TargetFrameProtocolEncodingPlan {
        frame_layout: prepared.frame_layout(),
        register_environment: prepared.register_environment(),
        physical_register_model: prepared.physical_register_model(),
        target: prepared.target(),
        policy: prepared.policy(),
        functions,
        bytes,
        steps,
    };
    Ok(plan)
}

fn append_steps(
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

fn append(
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

pub(super) fn encode_function_frame<FrameOrigin, ImportOrigin>(
    body: physical_recipes::frame_protocol::PlannedFunctionBody<FrameOrigin, ImportOrigin>,
    audit: bool,
) -> Result<FramedMachineProgram, FunctionBodyEncodingError> {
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
    let PhysicalFrameProgram {
        instructions: program,
        storage,
        frame: layout,
        protocols,
        entry_cpu: _,
    } = body.frame;
    let environment = &program.environment;
    let protocol = encode_target_frame_protocols(protocols, environment)
        .map_err(FunctionBodyEncodingError::FrameProtocol)?;
    if audit {
        encoding_admission::frame_protocol::validate_target_frame_protocol_encoding(
            &layout,
            environment,
            &protocol,
        )
        .map_err(FunctionBodyEncodingError::FrameProtocol)?;
    }
    Ok(FramedMachineProgram {
        bindings,
        fragment_origins: Arc::new(machine_code::fragment_origins::FragmentOrigins {
            psi: program.psi,
            work_schedule: program.work_schedule,
            selected: selected_instructions::SelectedInstructionPlanHandle::of(
                &program.machine.selected,
            ),
            target: program.target,
            entry: program.entry,
            functions: function_origins(&program.functions),
        }),
        frame_demands: layout.shared_demands(),
        instructions: program,
        storage,
        frame: layout.shared_plan(),
        protocol: Arc::new(protocol),
    })
}

// Origin records stay in selected order, including sparse machine identities.
pub(super) fn function_origins(
    functions: &selected_instructions::SelectedFunctions,
) -> Vec<machine_code::fragment_origins::FragmentFunctionOrigin> {
    use encoding_admission::fragment_origins::prepare_function_origin;
    if worker_budget::current_workers() > 1 && functions.len() >= 2 {
        use worker_budget::prelude::*;
        (0..functions.len())
            .into_par_iter()
            .map(|index| prepare_function_origin(&functions[index]))
            .collect()
    } else {
        functions.iter().map(prepare_function_origin).collect()
    }
}
