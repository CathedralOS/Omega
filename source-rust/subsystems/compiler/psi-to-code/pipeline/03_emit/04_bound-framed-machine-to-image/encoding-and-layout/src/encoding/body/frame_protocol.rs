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
            isa_aarch64::encode_planned_aapcs64_frame_protocol(environment.physical(), recipe)
                .map_err(TargetFrameProtocolEncodingError::Aarch64)?
        }
    };
    Ok(EncodedFunctionFrameProtocol {
        prologue: encoded.prologue,
        epilogue: encoded.epilogue,
        prologue_steps: encoded.prologue_steps,
        epilogue_steps: encoded.epilogue_steps,
    })
}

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
    let (functions, bytes, steps) = {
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
        frame_demands: layout.shared_demands(),
        instructions: program,
        storage,
        frame: layout.shared_plan(),
        protocol: Arc::new(protocol),
    })
}
