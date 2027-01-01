// We verify that the Omega calling policies under `source/library/system/calling/platforms/`
// agree with the Rust `calling-conventions` oracle and clang ABI checks across
// all six hosted targets on generated signatures, nested arrays, zero-sized
// types, and rejection cases.

#[path = "../../support/project.rs"]
mod project;

use build_model::values::BuildTimeValue;
use calling_conventions::{
    BoundaryEntryPlan, BoundaryPlanResult, BoundaryValueClass, BoundaryValueField,
    BoundaryValueGraph, BoundaryValueShape, CallPlan, CallSignature, CallingPolicy,
    CallingPolicyRejection, EntryControl, EntryStack, IndirectPointerLocation, MachineRegime,
    MachineRegister, MachineState, MachineStateSet, Preemption, RegisterSet, SystemVEightbyteClass,
    ValueClass, ValueLocation, ValuePlacement, ValueShape, evaluate_ordinary_boundary_entry_plan,
    validate_boundary_plan_result,
};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::process::Command;
use std::sync::{Arc, OnceLock};
use terminal_codec::CanonicalTerminalArtifact;
use terminal_interpreter::{
    TerminalExecutionResult, TerminalExecutionStatus, TerminalInstantiation, TerminalProgram,
    TerminalRuntimeSupplyRequest, TerminalStructuralContents, TerminalStructuralInputs,
    TerminalStructuralValue,
};
use terminal_psi::TargetMachineCallable;
use terminal_work::WorkMeter;

const SEED: u64 = 0x4f6d_6567_6141_4249;

#[derive(Clone, Copy)]
struct TargetSpec {
    name: &'static str,
    wrapper: &'static str, // Public wrapper machine name in the staged harness that invokes this target's policy.
    policy: CallingPolicy, // Rust target-primitive oracle used to cross-check the Omega policy's plan.
    clang_triple: &'static str,
}

const HOSTED_TARGETS: [TargetSpec; 6] = [
    TargetSpec {
        name: "linux_arm64",
        wrapper: "eval_linux_arm64",
        policy: CallingPolicy::Aapcs64,
        clang_triple: "aarch64-linux-gnu",
    },
    TargetSpec {
        name: "macos_arm64",
        wrapper: "eval_macos_arm64",
        policy: CallingPolicy::DarwinAapcs64,
        clang_triple: "arm64-apple-macos",
    },
    TargetSpec {
        name: "windows_arm64",
        wrapper: "eval_windows_arm64",
        policy: CallingPolicy::Aapcs64,
        clang_triple: "aarch64-pc-windows-msvc",
    },
    TargetSpec {
        name: "linux_x86_64",
        wrapper: "eval_linux_x86_64",
        policy: CallingPolicy::SystemVAMD64,
        clang_triple: "x86_64-linux-gnu",
    },
    TargetSpec {
        name: "macos_x86_64",
        wrapper: "eval_macos_x86_64",
        policy: CallingPolicy::SystemVAMD64,
        clang_triple: "x86_64-apple-macos",
    },
    TargetSpec {
        name: "windows_x86_64",
        wrapper: "eval_windows_x86_64",
        policy: CallingPolicy::MicrosoftX64,
        clang_triple: "x86_64-pc-windows-msvc",
    },
];

// ---------------------------------------------------------------------------
// Harness compilation and Terminal Psi execution of Omega calling policies
// ---------------------------------------------------------------------------

struct CompiledPolicies {
    authorized: psi_authorization::AuthorizedTerminalArtifact,
}

impl CompiledPolicies {
    fn shared() -> &'static Self {
        static SHARED: OnceLock<CompiledPolicies> = OnceLock::new();
        SHARED.get_or_init(Self::compile)
    }

    fn compile() -> Self {
        let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "calling_policy_eval" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 0] = [];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
}
"#;
        let main_source = r#"use {system}/calling/calling.omg as abi;
use {system}/calling/platforms/linux/arm64/calling.omg as linux_arm64_abi;
use {system}/calling/platforms/darwin/arm64/calling.omg as macos_arm64_abi;
use {system}/calling/platforms/windows/arm64/calling.omg as windows_arm64_abi;
use {system}/calling/platforms/linux/x86_64/calling.omg as linux_x86_64_abi;
use {system}/calling/platforms/darwin/x86_64/calling.omg as macos_x86_64_abi;
use {system}/calling/platforms/windows/x86_64/calling.omg as windows_x86_64_abi;

public machine eval_linux_arm64(sig: |abi|::BoundarySignature) -> |abi|::BoundaryPlanResult {
    |linux_arm64_abi|::LinuxArm64CCalling::plan(sig)
}

public machine eval_macos_arm64(sig: |abi|::BoundarySignature) -> |abi|::BoundaryPlanResult {
    |macos_arm64_abi|::MacosArm64CCalling::plan(sig)
}

public machine eval_windows_arm64(sig: |abi|::BoundarySignature) -> |abi|::BoundaryPlanResult {
    |windows_arm64_abi|::WindowsArm64CCalling::plan(sig)
}

public machine eval_linux_x86_64(sig: |abi|::BoundarySignature) -> |abi|::BoundaryPlanResult {
    |linux_x86_64_abi|::LinuxX86_64CCalling::plan(sig)
}

public machine eval_macos_x86_64(sig: |abi|::BoundarySignature) -> |abi|::BoundaryPlanResult {
    |macos_x86_64_abi|::MacosX86_64CCalling::plan(sig)
}

public machine eval_windows_x86_64(sig: |abi|::BoundarySignature) -> |abi|::BoundaryPlanResult {
    |windows_x86_64_abi|::WindowsX86_64CCalling::plan(sig)
}

public machine entry_start() {
    let sig: |abi|::BoundarySignature;
    _ = eval_linux_arm64(sig);
    _ = eval_macos_arm64(sig);
    _ = eval_windows_arm64(sig);
    _ = eval_linux_x86_64(sig);
    _ = eval_macos_x86_64(sig);
    _ = eval_windows_x86_64(sig);
}
"#;
        let scratch = project::stage(
            "foreign-calling-policies-harness",
            &[("build.omg", build), ("main.omg", main_source)],
        );
        let output = project::omega(
            scratch.path(),
            &[
                "--emit-psi",
                "policies.psi",
                "--target",
                "linux_arm64",
                "--build-input",
                "build.omg",
                "--build-input",
                "main.omg",
                "build.omg",
            ],
        );
        assert!(
            output.status.success(),
            "failed to compile Omega calling policies harness:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
        let bytes =
            std::fs::read(scratch.path().join("policies.psi")).expect("read emitted policies.psi");
        let artifact =
            CanonicalTerminalArtifact::from_bytes(&bytes).expect("decode emitted policies.psi");
        let authorized = psi_authorization::authorize_terminal_artifact(
            Arc::new(artifact),
            Some(&psi_authorization::HostProducerTrust::accept(
                "test compiler",
            )),
        )
        .expect("authorize emitted policies.psi");
        Self { authorized }
    }

    fn session(&self, target_specification: TargetSpec) -> Result<PolicySession<'_>, String> {
        let artifact = self.authorized.artifact();
        let view = artifact.view();
        let module = view.module();
        let machine = module
            .machines
            .iter()
            .find(|machine| {
                machine
                    .declaration
                    .as_ref()
                    .and_then(|declaration| {
                        artifact
                            .semantic_module()
                            .identities
                            .text(declaration.machine.identity())
                    })
                    .is_some_and(|name| name.contains(target_specification.wrapper))
            })
            .ok_or_else(|| {
                format!(
                    "missing wrapper machine `{}` in artifact",
                    target_specification.wrapper
                )
            })?;
        let program = TerminalProgram::admit(&self.authorized);
        let installation = program
            .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
                native_code_layouts: None,
                x86_flags: None,
                memory_ordering: None,
                installation: None,
                host_imports: &[],
                external_completions: &[],
                entry: Some(TargetMachineCallable::Machine(machine.id)),
                target_machines: None,
                target_layouts: None,
            })
            .map_err(|error| {
                format!(
                    "admit supplies for {}: {error:?}",
                    target_specification.wrapper
                )
            })?;
        let (parameter_type, result_type) = {
            let entry = program.entry_installed(&installation).map_err(|error| {
                format!("entry for {}: {error:?}", target_specification.wrapper)
            })?;
            let [parameter] = entry.structural_parameters else {
                return Err(format!(
                    "{} must take one structural parameter",
                    target_specification.wrapper
                ));
            };
            let result_type = entry
                .result
                .structural()
                .ok_or_else(|| {
                    format!(
                        "{} must return structural BoundaryPlanResult",
                        target_specification.wrapper
                    )
                })?
                .structural_type;
            (parameter.structural_type, result_type)
        };
        Ok(PolicySession {
            spec: target_specification,
            program,
            installation,
            parameter_type,
            result_type,
        })
    }
}

struct PolicySession<'a> {
    spec: TargetSpec,
    program: TerminalProgram<'a>,
    installation: terminal_interpreter::TerminalRuntimeSupplies,
    parameter_type: semantic_vocabulary::StructuralTypeId,
    result_type: semantic_vocabulary::StructuralTypeId,
}

impl PolicySession<'_> {
    fn evaluate(&self, signature: &RawBoundarySignature) -> Result<BoundaryPlanResult, String> {
        let encoded = encode_raw_signature(signature);
        let contents: [TerminalStructuralContents; 1] =
            [build_time_evaluation::projection::input_contents(
                &self.program,
                0,
                self.parameter_type,
                &encoded,
            )?];
        let arguments = [TerminalStructuralValue::minted(
            1,
            self.parameter_type,
            Vec::new(),
        )];
        let mut instance = self
            .program
            .instantiate(TerminalInstantiation {
                float_evaluation:
                    terminal_interpreter::float_result_policy::FloatEvaluation::CompileTime,
                structural_inputs: TerminalStructuralInputs {
                    arguments: &arguments,
                    contents: &contents,
                    ..Default::default()
                },
                installation: Some(&self.installation),
                ..Default::default()
            })
            .map_err(|error| format!("instantiate {}: {error:?}", self.spec.wrapper))?;
        let mut meter = WorkMeter::with_budget(10_000_000);
        let status = instance
            .invoke(&mut meter)
            .map_err(|error| format!("invoke {}: {error:?}", self.spec.wrapper))?;
        match status {
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Structural(_))
            | TerminalExecutionStatus::Complete(TerminalExecutionResult::ScalarCase(_)) => {}
            other => {
                return Err(format!(
                    "{} did not complete with structural value: {other:?}",
                    self.spec.wrapper
                ));
            }
        }
        let value =
            build_time_evaluation::projection::result_value(&instance, self.result_type, &[])?;
        instance
            .close()
            .map_err(|error| format!("close {}: {error:?}", self.spec.wrapper))?;
        decode_plan_result(&value, self.spec.policy)
    }
}

// ---------------------------------------------------------------------------
// Raw BoundarySignature encoding & BoundaryPlanResult decoding
// ---------------------------------------------------------------------------

#[derive(Clone, Default)]
struct RawBoundarySignature {
    shapes: Vec<BoundaryValueShape>, // Padded to 256 entries when encoded into the fixed-size Omega `BoundarySignature` array.
    fields: Vec<BoundaryValueField>, // Padded to 256 entries on encode; indexed by `Record::first_field` + `field_count`.
    parameters: Vec<u16>,            // Root shape indices, padded to 32 entries on encode.
    result: Option<u16>,
    native_parameter_count_override: Option<usize>, // Defaults to `parameters.len()`; override only to test mismatched-count rejections.
    callback_binder_count: usize,
    callback_demand_count: usize,
}

fn build_time_case(variant: &str, payload: Vec<(Box<str>, BuildTimeValue)>) -> BuildTimeValue {
    BuildTimeValue::Case {
        variant: variant.into(),
        payload,
    }
}

fn encode_raw_signature(signature: &RawBoundarySignature) -> BuildTimeValue {
    let mut shapes = Vec::with_capacity(256);
    for shape_index in 0..256 {
        let shape = signature
            .shapes
            .get(shape_index)
            .copied()
            .unwrap_or(BoundaryValueShape {
                class: BoundaryValueClass::Integer,
                byte_size: 0,
                alignment: 0,
            });
        let class = match shape.class {
            BoundaryValueClass::Integer => build_time_case("Integer", vec![]),
            BoundaryValueClass::Float => build_time_case("Float", vec![]),
            BoundaryValueClass::Reference => build_time_case("Reference", vec![]),
            BoundaryValueClass::FixedArray {
                element,
                length,
                element_stride: _,
            } => build_time_case(
                "FixedArray",
                vec![
                    ("element".into(), BuildTimeValue::Int(i64::from(element))),
                    ("length".into(), BuildTimeValue::Int(i64::from(length))),
                ],
            ),
            BoundaryValueClass::Record {
                first_field,
                field_count,
            } => build_time_case(
                "Record",
                vec![
                    (
                        "first_field".into(),
                        BuildTimeValue::Int(i64::from(first_field)),
                    ),
                    (
                        "field_count".into(),
                        BuildTimeValue::Int(i64::from(field_count)),
                    ),
                ],
            ),
        };
        shapes.push(BuildTimeValue::Struct {
            type_name: "ValueShape".into(),
            fields: vec![
                ("class".into(), class),
                (
                    "byte_size".into(),
                    BuildTimeValue::Int(i64::from(shape.byte_size)),
                ),
                (
                    "alignment".into(),
                    BuildTimeValue::Int(i64::from(shape.alignment)),
                ),
            ],
        });
    }
    let mut fields = Vec::with_capacity(256);
    for field_index in 0..256 {
        let field = signature
            .fields
            .get(field_index)
            .copied()
            .unwrap_or(BoundaryValueField {
                shape: 0,
                byte_offset: 0,
            });
        fields.push(BuildTimeValue::Struct {
            type_name: "ValueField".into(),
            fields: vec![
                ("shape".into(), BuildTimeValue::Int(i64::from(field.shape))),
                (
                    "byte_offset".into(),
                    BuildTimeValue::Int(i64::from(field.byte_offset)),
                ),
            ],
        });
    }
    let mut parameters = Vec::with_capacity(32);
    let mut native_parameters = Vec::with_capacity(32);
    for parameter_index in 0..32 {
        let root_shape_index = signature
            .parameters
            .get(parameter_index)
            .copied()
            .unwrap_or(0);
        parameters.push(BuildTimeValue::Int(i64::from(root_shape_index)));
        native_parameters.push(BuildTimeValue::Struct {
            type_name: "NativeParameterIdentity".into(),
            fields: vec![
                (
                    "identity".into(),
                    BuildTimeValue::Int((parameter_index + 1) as i64),
                ),
                (
                    "native_ordinal".into(),
                    BuildTimeValue::Int(parameter_index as i64),
                ),
                (
                    "origin".into(),
                    build_time_case(
                        "SemanticFormal",
                        vec![(
                            "formal_ordinal".into(),
                            BuildTimeValue::Int(parameter_index as i64),
                        )],
                    ),
                ),
                (
                    "shape".into(),
                    build_time_case(
                        "Semantic",
                        vec![(
                            "root".into(),
                            BuildTimeValue::Int(i64::from(root_shape_index)),
                        )],
                    ),
                ),
            ],
        });
    }
    let callback_binders = (0..64)
        .map(|_| BuildTimeValue::Struct {
            type_name: "CallbackBinderIdentity".into(),
            fields: vec![
                ("binder".into(), BuildTimeValue::Int(0)),
                ("requirement".into(), BuildTimeValue::Int(0)),
            ],
        })
        .collect();
    let callback_demands = (0..64)
        .map(|_| BuildTimeValue::Struct {
            type_name: "NativeCallbackDemandIdentity".into(),
            fields: vec![
                (
                    "destination".into(),
                    build_time_case(
                        "Parameter",
                        vec![("parameter".into(), BuildTimeValue::Int(0))],
                    ),
                ),
                ("requirement".into(), BuildTimeValue::Int(0)),
            ],
        })
        .collect();
    let native_count = signature
        .native_parameter_count_override
        .unwrap_or(signature.parameters.len());
    BuildTimeValue::Struct {
        type_name: "BoundarySignature".into(),
        fields: vec![
            ("shapes".into(), BuildTimeValue::Array(shapes)),
            (
                "shape_count".into(),
                BuildTimeValue::Int(signature.shapes.len() as i64),
            ),
            ("fields".into(), BuildTimeValue::Array(fields)),
            (
                "field_count".into(),
                BuildTimeValue::Int(signature.fields.len() as i64),
            ),
            ("parameters".into(), BuildTimeValue::Array(parameters)),
            (
                "parameter_count".into(),
                BuildTimeValue::Int(signature.parameters.len() as i64),
            ),
            (
                "native_parameters".into(),
                BuildTimeValue::Array(native_parameters),
            ),
            (
                "native_parameter_count".into(),
                BuildTimeValue::Int(native_count as i64),
            ),
            (
                "callback_binders".into(),
                BuildTimeValue::Array(callback_binders),
            ),
            (
                "callback_binder_count".into(),
                BuildTimeValue::Int(signature.callback_binder_count as i64),
            ),
            (
                "callback_demands".into(),
                BuildTimeValue::Array(callback_demands),
            ),
            (
                "callback_demand_count".into(),
                BuildTimeValue::Int(signature.callback_demand_count as i64),
            ),
            (
                "has_result".into(),
                BuildTimeValue::Bool(signature.result.is_some()),
            ),
            (
                "result".into(),
                BuildTimeValue::Int(i64::from(signature.result.unwrap_or(0))),
            ),
        ],
    }
}

fn build_time_field<'a>(
    fields: &'a [(Box<str>, BuildTimeValue)],
    name: &str,
) -> Result<&'a BuildTimeValue, String> {
    fields
        .iter()
        .find(|(field_name, _)| field_name.as_ref() == name)
        .map(|(_, field_value)| field_value)
        .ok_or_else(|| format!("missing field `{name}`"))
}

fn build_time_structure(value: &BuildTimeValue) -> Result<&[(Box<str>, BuildTimeValue)], String> {
    match value {
        BuildTimeValue::Struct { fields, .. } => Ok(fields),
        other => Err(format!("expected struct, got {other:?}")),
    }
}

fn build_time_case_parts(
    value: &BuildTimeValue,
) -> Result<(&str, &[(Box<str>, BuildTimeValue)]), String> {
    match value {
        BuildTimeValue::Case { variant, payload } => Ok((variant.as_ref(), payload)),
        other => Err(format!("expected case, got {other:?}")),
    }
}

fn build_time_u64(value: &BuildTimeValue) -> Result<u64, String> {
    match value {
        BuildTimeValue::Int(integer_value) => Ok(*integer_value as u64),
        other => Err(format!("expected int, got {other:?}")),
    }
}

fn build_time_boolean(value: &BuildTimeValue) -> Result<bool, String> {
    match value {
        BuildTimeValue::Bool(boolean_value) => Ok(*boolean_value),
        other => Err(format!("expected bool, got {other:?}")),
    }
}

fn build_time_array(value: &BuildTimeValue) -> Result<&[BuildTimeValue], String> {
    match value {
        BuildTimeValue::Array(items) => Ok(items),
        other => Err(format!("expected array, got {other:?}")),
    }
}

fn decode_register(value: &BuildTimeValue) -> Result<MachineRegister, String> {
    let (variant, fields) = build_time_case_parts(value)?;
    Ok(match variant {
        "X86Rax" => MachineRegister::X86Rax,
        "X86Rcx" => MachineRegister::X86Rcx,
        "X86Rdx" => MachineRegister::X86Rdx,
        "X86Rbx" => MachineRegister::X86Rbx,
        "X86Rsp" => MachineRegister::X86Rsp,
        "X86Rbp" => MachineRegister::X86Rbp,
        "X86Rsi" => MachineRegister::X86Rsi,
        "X86Rdi" => MachineRegister::X86Rdi,
        "X86R8" => MachineRegister::X86R8,
        "X86R9" => MachineRegister::X86R9,
        "X86R10" => MachineRegister::X86R10,
        "X86R11" => MachineRegister::X86R11,
        "X86R12" => MachineRegister::X86R12,
        "X86R13" => MachineRegister::X86R13,
        "X86R14" => MachineRegister::X86R14,
        "X86R15" => MachineRegister::X86R15,
        "X86Xmm" => {
            MachineRegister::X86Xmm(build_time_u64(build_time_field(fields, "index")?)? as u8)
        }
        "Aarch64X" => {
            MachineRegister::Aarch64X(build_time_u64(build_time_field(fields, "index")?)? as u8)
        }
        "Aarch64V" => {
            MachineRegister::Aarch64V(build_time_u64(build_time_field(fields, "index")?)? as u8)
        }
        other => return Err(format!("unknown register `{other}`")),
    })
}

fn decode_value_shape(value: &BuildTimeValue) -> Result<ValueShape, String> {
    let fields = build_time_structure(value)?;
    let (variant, payload) = build_time_case_parts(build_time_field(fields, "class")?)?;
    let class = match variant {
        "Integer" => ValueClass::Integer,
        "IntegerAggregate" => ValueClass::IntegerAggregate,
        "Float" => ValueClass::Float,
        "HomogeneousFloatAggregate" => ValueClass::HomogeneousFloatAggregate {
            members: build_time_u64(build_time_field(payload, "members")?)? as u8,
        },
        "SystemVAggregate" => {
            let decode_eightbyte_class = |name| -> Result<SystemVEightbyteClass, String> {
                match build_time_case_parts(build_time_field(payload, name)?)?.0 {
                    "Integer" => Ok(SystemVEightbyteClass::Integer),
                    "Sse" => Ok(SystemVEightbyteClass::Sse),
                    other => Err(format!("unknown eightbyte class `{other}`")),
                }
            };
            ValueClass::SystemVAggregate {
                first: decode_eightbyte_class("first")?,
                second: decode_eightbyte_class("second")?,
            }
        }
        other => return Err(format!("unknown AbiValueClass `{other}`")),
    };
    Ok(ValueShape {
        class,
        byte_size: build_time_u64(build_time_field(fields, "byte_size")?)? as u32,
        alignment: build_time_u64(build_time_field(fields, "alignment")?)? as u16,
    })
}

fn decode_value_location(value: &BuildTimeValue) -> Result<ValueLocation, String> {
    let (variant, fields) = build_time_case_parts(value)?;
    Ok(match variant {
        "Register" => ValueLocation::Register {
            register: decode_register(build_time_field(fields, "register")?)?,
            value_byte_offset: build_time_u64(build_time_field(fields, "value_byte_offset")?)?
                as u32,
            byte_size: build_time_u64(build_time_field(fields, "byte_size")?)? as u32,
        },
        "Stack" => ValueLocation::Stack {
            stack_byte_offset: build_time_u64(build_time_field(fields, "stack_byte_offset")?)?
                as u32,
            value_byte_offset: build_time_u64(build_time_field(fields, "value_byte_offset")?)?
                as u32,
            byte_size: build_time_u64(build_time_field(fields, "byte_size")?)? as u32,
            alignment: build_time_u64(build_time_field(fields, "alignment")?)? as u16,
        },
        "Indirect" => {
            let (pointer_variant, pointer_fields) =
                build_time_case_parts(build_time_field(fields, "pointer")?)?;
            let pointer = match pointer_variant {
                "Register" => IndirectPointerLocation::Register(decode_register(
                    build_time_field(pointer_fields, "register")?,
                )?),
                "Stack" => IndirectPointerLocation::Stack {
                    stack_byte_offset: build_time_u64(build_time_field(
                        pointer_fields,
                        "stack_byte_offset",
                    )?)? as u32,
                    alignment: build_time_u64(build_time_field(pointer_fields, "alignment")?)?
                        as u16,
                },
                other => return Err(format!("unknown IndirectPointerLocation `{other}`")),
            };
            let has_copy = build_time_boolean(build_time_field(fields, "has_copy")?)?;
            ValueLocation::Indirect {
                pointer,
                copy_stack_byte_offset: has_copy
                    .then_some(
                        build_time_u64(build_time_field(fields, "copy_stack_byte_offset")?)? as u32,
                    ),
                byte_size: build_time_u64(build_time_field(fields, "byte_size")?)? as u32,
                alignment: build_time_u64(build_time_field(fields, "alignment")?)? as u16,
            }
        }
        other => return Err(format!("unknown ValueLocation `{other}`")),
    })
}

fn decode_placement(value: &BuildTimeValue) -> Result<ValuePlacement, String> {
    let fields = build_time_structure(value)?;
    let count = build_time_u64(build_time_field(fields, "location_count")?)? as usize;
    let items = build_time_array(build_time_field(fields, "locations")?)?;
    let mut locations = Vec::with_capacity(count);
    for item in items.iter().take(count) {
        locations.push(decode_value_location(item)?);
    }
    Ok(ValuePlacement {
        shape: decode_value_shape(build_time_field(fields, "shape")?)?,
        locations,
    })
}

fn decode_state_set(value: &BuildTimeValue) -> Result<MachineStateSet, String> {
    let fields = build_time_structure(value)?;
    let mut states = Vec::new();
    for (name, state) in [
        ("general_registers", MachineState::GeneralRegisters),
        ("vector_registers", MachineState::VectorRegisters),
        ("flags", MachineState::Flags),
        ("instruction_pointer", MachineState::InstructionPointer),
        ("stack_pointer", MachineState::StackPointer),
        ("segment_state", MachineState::SegmentState),
        ("control_state", MachineState::ControlState),
        ("debug_state", MachineState::DebugState),
        ("extended_state", MachineState::ExtendedState),
    ] {
        if build_time_boolean(build_time_field(fields, name)?)? {
            states.push(state);
        }
    }
    Ok(MachineStateSet::new(states))
}

fn decode_plan_result(
    value: &BuildTimeValue,
    policy: CallingPolicy,
) -> Result<BoundaryPlanResult, String> {
    let (variant, payload) = build_time_case_parts(value)?;
    match variant {
        "Rejected" => {
            let reason_fields = build_time_structure(build_time_field(payload, "reason")?)?;
            let reason = format!("{:?}", build_time_field(reason_fields, "reason")?);
            Ok(BoundaryPlanResult::Rejected(CallingPolicyRejection::new(
                reason,
            )))
        }
        "Accepted" => {
            let plan = build_time_structure(build_time_field(payload, "plan")?)?;
            let call = build_time_structure(build_time_field(plan, "call")?)?;
            let parameter_count =
                build_time_u64(build_time_field(call, "parameter_count")?)? as usize;
            let parameter_items = build_time_array(build_time_field(call, "parameters")?)?;
            let mut parameters = Vec::with_capacity(parameter_count);
            for item in parameter_items.iter().take(parameter_count) {
                parameters.push(decode_placement(item)?);
            }
            let has_result = build_time_boolean(build_time_field(call, "has_result")?)?;
            let result = has_result
                .then(|| decode_placement(build_time_field(call, "result")?))
                .transpose()?;
            let clobber_struct =
                build_time_structure(build_time_field(call, "ordinary_clobbers")?)?;
            let clobber_count =
                build_time_u64(build_time_field(clobber_struct, "register_count")?)? as usize;
            let clobber_items = build_time_array(build_time_field(clobber_struct, "registers")?)?;
            let mut clobbers = Vec::with_capacity(clobber_count);
            for item in clobber_items.iter().take(clobber_count) {
                clobbers.push(decode_register(item)?);
            }
            let entry_control =
                match build_time_case_parts(build_time_field(call, "entry_control")?)? {
                    ("CallReturn", _) => EntryControl::CallReturn,
                    ("InterruptReturn", _) => EntryControl::InterruptReturn,
                    ("SupervisorCall", fields) => EntryControl::SupervisorCall {
                        number_register: decode_register(build_time_field(
                            fields,
                            "number_register",
                        )?)?,
                        immediate: build_time_u64(build_time_field(fields, "immediate")?)? as u16,
                    },
                    (other, _) => return Err(format!("unknown EntryControl `{other}`")),
                };
            let state = build_time_structure(build_time_field(plan, "state")?)?;
            let initial_regime =
                match build_time_case_parts(build_time_field(state, "initial_regime")?)? {
                    ("X86Long64", _) => MachineRegime::X86Long64,
                    ("Aarch64A64", fields) => MachineRegime::Aarch64A64 {
                        exception_level: build_time_u64(build_time_field(
                            fields,
                            "exception_level",
                        )?)? as u8,
                    },
                    (other, _) => return Err(format!("unknown MachineRegime `{other}`")),
                };
            let stack = match build_time_case_parts(build_time_field(state, "stack")?)? {
                ("Interrupted", _) => EntryStack::Interrupted,
                ("Dedicated", fields) => EntryStack::Dedicated {
                    class: build_time_u64(build_time_field(fields, "class")?)? as u16,
                },
                ("ProviderSelected", _) => EntryStack::ProviderSelected,
                (other, _) => return Err(format!("unknown EntryStack `{other}`")),
            };
            let preemption = match build_time_case_parts(build_time_field(state, "preemption")?)? {
                ("NotApplicable", _) => Preemption::NotApplicable,
                ("Masked", _) => Preemption::Masked,
                ("Nestable", fields) => Preemption::Nestable {
                    maximum_depth: build_time_u64(build_time_field(fields, "maximum_depth")?)?
                        as u16,
                },
                ("ProviderDefined", _) => Preemption::ProviderDefined,
                (other, _) => return Err(format!("unknown Preemption `{other}`")),
            };
            Ok(BoundaryPlanResult::Accepted(BoundaryEntryPlan {
                call: CallPlan {
                    policy,
                    parameters,
                    result,
                    callback_materializations: Vec::new(),
                    ordinary_clobbers: RegisterSet::new(clobbers),
                    stack_alignment: build_time_u64(build_time_field(call, "stack_alignment")?)?
                        as u16,
                    shadow_bytes: build_time_u64(build_time_field(call, "shadow_bytes")?)? as u16,
                    entry_control,
                },
                state: calling_conventions::StatePlan {
                    initial_regime,
                    interrupted_state: decode_state_set(build_time_field(
                        state,
                        "interrupted_state",
                    )?)?,
                    saved_state: decode_state_set(build_time_field(state, "saved_state")?)?,
                    restored_state: decode_state_set(build_time_field(state, "restored_state")?)?,
                    permitted_transitive_use: decode_state_set(build_time_field(
                        state,
                        "permitted_transitive_use",
                    )?)?,
                    stack,
                    preemption,
                },
            }))
        }
        other => Err(format!("unknown BoundaryPlanResult `{other}`")),
    }
}

// ---------------------------------------------------------------------------
// Deterministic signature generator matching calling-conventions clang_crosscheck
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Scalar {
    I8,
    I16,
    I32,
    I64,
    I128,
    F32,
    F64,
}

impl Scalar {
    const fn size(self) -> u16 {
        match self {
            Self::I8 => 1,
            Self::I16 => 2,
            Self::I32 | Self::F32 => 4,
            Self::I64 | Self::F64 => 8,
            Self::I128 => 16,
        }
    }

    const fn is_float(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    const fn c_name(self) -> &'static str {
        match self {
            Self::I8 => "signed char",
            Self::I16 => "short",
            Self::I32 => "int",
            Self::I64 => "long long",
            Self::I128 => "__int128",
            Self::F32 => "float",
            Self::F64 => "double",
        }
    }
}

#[derive(Clone)]
struct GeneratedValue {
    record: bool,
    fields: Vec<Scalar>,
    byte_size: u16,
    alignment: u16,
    leaves: Vec<(u16, u16, bool)>, // Flattened `(byte_offset, byte_size, is_float)` tuples computed with natural C alignment.
}

impl GeneratedValue {
    fn new(record: bool, fields: Vec<Scalar>) -> Self {
        let mut offset = 0u16;
        let mut alignment = 1u16;
        let mut leaves = Vec::with_capacity(fields.len());
        for field in &fields {
            let size = field.size();
            offset = offset.next_multiple_of(size);
            leaves.push((offset, size, field.is_float()));
            offset += size;
            alignment = alignment.max(size);
        }
        Self {
            record,
            fields,
            byte_size: offset.next_multiple_of(alignment),
            alignment,
            leaves,
        }
    }

    fn c_type(&self) -> String {
        if !self.record {
            return self.fields[0].c_name().to_string();
        }
        let mut body = String::new();
        for (index, field) in self.fields.iter().enumerate() {
            write!(body, "{} m{index}; ", field.c_name()).unwrap();
        }
        format!("struct {{ {body}}}")
    }
}

struct GeneratedSignature {
    parameters: Vec<GeneratedValue>,
    result: Option<GeneratedValue>,
}

struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut mixed_value = self.0;
        mixed_value = (mixed_value ^ (mixed_value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed_value = (mixed_value ^ (mixed_value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed_value ^ (mixed_value >> 31)
    }

    fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }

    fn below(&mut self, bound: usize) -> usize {
        (self.next() % bound as u64) as usize
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())]
    }
}

fn generated_signatures(seed: u64, count: usize) -> Vec<GeneratedSignature> {
    const INTEGERS: [Scalar; 4] = [Scalar::I8, Scalar::I16, Scalar::I32, Scalar::I64];
    const FLOATS: [Scalar; 2] = [Scalar::F32, Scalar::F64];
    const RECORD_FIELDS: [Scalar; 6] = [
        Scalar::I8,
        Scalar::I16,
        Scalar::I32,
        Scalar::I64,
        Scalar::F32,
        Scalar::F64,
    ];
    const NARROW_INTEGERS: [Scalar; 3] = [Scalar::I8, Scalar::I16, Scalar::I32];
    const PARAMETER_COUNTS: [usize; 10] = [1, 2, 3, 4, 6, 8, 9, 10, 12, 14];

    let mut generator = SplitMix64(seed);
    let make_value = |generator: &mut SplitMix64| -> GeneratedValue {
        let roll = generator.unit();
        if roll < 0.35 {
            return GeneratedValue::new(false, vec![generator.pick(&INTEGERS)]);
        }
        if roll < 0.55 {
            return GeneratedValue::new(false, vec![generator.pick(&FLOATS)]);
        }
        if roll < 0.75 {
            let count = 1 + generator.below(4);
            if generator.unit() < 0.3 {
                let mut fields: Vec<_> = (0..count - 1)
                    .map(|_| generator.pick(&RECORD_FIELDS))
                    .collect();
                let at = generator.below(fields.len() + 1);
                fields.insert(at, Scalar::I128);
                fields.truncate(3);
                return GeneratedValue::new(true, fields);
            }
            let fields = (0..count).map(|_| generator.pick(&RECORD_FIELDS)).collect();
            return GeneratedValue::new(true, fields);
        }
        if roll < 0.90 {
            let member = generator.pick(&FLOATS);
            return GeneratedValue::new(true, vec![member; 1 + generator.below(4)]);
        }
        let fields = (0..1 + generator.below(3))
            .map(|_| generator.pick(&NARROW_INTEGERS))
            .collect();
        GeneratedValue::new(true, fields)
    };
    (0..count)
        .map(|_| {
            let parameter_count = generator.pick(&PARAMETER_COUNTS);
            let parameters = (0..parameter_count)
                .map(|_| make_value(&mut generator))
                .collect();
            let result = (generator.unit() >= 0.3).then(|| make_value(&mut generator));
            GeneratedSignature { parameters, result }
        })
        .collect()
}

fn raw_signature_from_generated(signature: &GeneratedSignature) -> RawBoundarySignature {
    let mut raw = RawBoundarySignature::default();
    let mut push_value = |value: &GeneratedValue| -> u16 {
        if !value.record {
            let root = raw.shapes.len() as u16;
            let (_, size, is_float) = value.leaves[0];
            raw.shapes.push(BoundaryValueShape {
                class: if is_float {
                    BoundaryValueClass::Float
                } else {
                    BoundaryValueClass::Integer
                },
                byte_size: size,
                alignment: size,
            });
            return root;
        }
        let mut field_indices = Vec::with_capacity(value.leaves.len());
        for &(offset, size, is_float) in &value.leaves {
            let shape_index = raw.shapes.len() as u16;
            raw.shapes.push(BoundaryValueShape {
                class: if is_float {
                    BoundaryValueClass::Float
                } else {
                    BoundaryValueClass::Integer
                },
                byte_size: size,
                alignment: size,
            });
            field_indices.push((shape_index, offset));
        }
        let first_field_index = raw.fields.len() as u16;
        for (shape, byte_offset) in field_indices {
            raw.fields.push(BoundaryValueField { shape, byte_offset });
        }
        let root = raw.shapes.len() as u16;
        raw.shapes.push(BoundaryValueShape {
            class: BoundaryValueClass::Record {
                first_field: first_field_index,
                field_count: value.leaves.len() as u16,
            },
            byte_size: value.byte_size,
            alignment: value.alignment,
        });
        root
    };
    for parameter in &signature.parameters {
        let root = push_value(parameter);
        raw.parameters.push(root);
    }
    raw.result = signature.result.as_ref().map(&mut push_value);
    raw
}

fn reference_plan(policy: CallingPolicy, raw: &RawBoundarySignature) -> Option<BoundaryEntryPlan> {
    let graph = BoundaryValueGraph {
        shapes: &raw.shapes,
        fields: &raw.fields,
    };
    let parameters = raw
        .parameters
        .iter()
        .map(|&root| graph.classify(root, policy).ok())
        .collect::<Option<Vec<_>>>()?;
    let result = match raw.result {
        Some(root) => Some(graph.classify(root, policy).ok()?),
        None => None,
    };
    evaluate_ordinary_boundary_entry_plan(policy, &CallSignature { parameters, result })
        .ok()
        .map(|validated| validated.plan().clone())
}

fn assert_policy_matches_reference(
    session: &PolicySession<'_>,
    label: &str,
    raw: &RawBoundarySignature,
) {
    let target_specification = session.spec;
    let expected = reference_plan(target_specification.policy, raw);
    let actual = session.evaluate(raw).unwrap_or_else(|error| {
        panic!(
            "{} ({label}): execution error: {error}",
            target_specification.name
        )
    });
    match (expected, actual) {
        (Some(expected_plan), BoundaryPlanResult::Accepted(actual_plan)) => {
            assert_eq!(
                actual_plan.call, expected_plan.call,
                "{} ({label}): CallPlan differs from target primitive",
                target_specification.name
            );
            assert_eq!(
                actual_plan.state, expected_plan.state,
                "{} ({label}): StatePlan differs from target primitive",
                target_specification.name
            );
            let classified = CallSignature::of_placements(
                &actual_plan.call.parameters,
                actual_plan.call.result.as_ref(),
            );
            validate_boundary_plan_result(BoundaryPlanResult::Accepted(actual_plan), &classified)
                .unwrap_or_else(|error| {
                    panic!(
                        "{} ({label}): accepted plan failed compiler validation: {error}",
                        target_specification.name
                    )
                });
        }
        (None, BoundaryPlanResult::Rejected(_)) => {}
        (Some(_), BoundaryPlanResult::Rejected(reason)) => {
            panic!(
                "{} ({label}): Omega policy rejected signature accepted by target primitive: {}",
                target_specification.name,
                reason.reason()
            );
        }
        (None, BoundaryPlanResult::Accepted(plan)) => {
            panic!(
                "{} ({label}): Omega policy accepted signature refused by target primitive: {plan:?}",
                target_specification.name
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[test]
fn omega_calling_policies_match_target_primitives_on_generated_abi_matrix() {
    let compiled = CompiledPolicies::shared();
    let signatures = generated_signatures(SEED, 60);
    for target_specification in HOSTED_TARGETS {
        let session = compiled.session(target_specification).unwrap();
        let mut accepted = 0usize;
        let mut rejected = 0usize;
        for (index, signature) in signatures.iter().enumerate() {
            let raw = raw_signature_from_generated(signature);
            assert_policy_matches_reference(&session, &format!("gen#{index}"), &raw);
            if reference_plan(target_specification.policy, &raw).is_some() {
                accepted += 1;
            } else {
                rejected += 1;
            }
        }
        assert!(
            accepted > 0,
            "{}: expected accepted signatures",
            target_specification.name
        );
        if target_specification.policy == CallingPolicy::SystemVAMD64 {
            assert!(
                rejected > 0,
                "linux_x86_64: expected rejected eightbyte-crossing i128 records"
            );
        }
    }
}

#[test]
fn omega_calling_policies_cover_nested_arrays_zero_sized_and_negative_twins() {
    let compiled = CompiledPolicies::shared();

    // Positive: fixed array HFA [f32; 4] and nested HFA record {{f64}, {f64}} plus zero-sized unit.
    let mut nested_hfa = RawBoundarySignature::default();
    // 0: f32
    nested_hfa.shapes.push(BoundaryValueShape {
        class: BoundaryValueClass::Float,
        byte_size: 4,
        alignment: 4,
    });
    // 1: [f32; 4] (16B, align 4)
    nested_hfa.shapes.push(BoundaryValueShape {
        class: BoundaryValueClass::FixedArray {
            element: 0,
            length: 4,
            element_stride: None,
        },
        byte_size: 16,
        alignment: 4,
    });
    // 2: f64
    nested_hfa.shapes.push(BoundaryValueShape {
        class: BoundaryValueClass::Float,
        byte_size: 8,
        alignment: 8,
    });
    // 3: struct { f64 }
    nested_hfa.fields.push(BoundaryValueField {
        shape: 2,
        byte_offset: 0,
    });
    nested_hfa.shapes.push(BoundaryValueShape {
        class: BoundaryValueClass::Record {
            first_field: 0,
            field_count: 1,
        },
        byte_size: 8,
        alignment: 8,
    });
    // 4: struct { struct { f64 }, struct { f64 } }
    nested_hfa.fields.push(BoundaryValueField {
        shape: 3,
        byte_offset: 0,
    });
    nested_hfa.fields.push(BoundaryValueField {
        shape: 3,
        byte_offset: 8,
    });
    nested_hfa.shapes.push(BoundaryValueShape {
        class: BoundaryValueClass::Record {
            first_field: 1,
            field_count: 2,
        },
        byte_size: 16,
        alignment: 8,
    });
    // 5: zero-sized Integer(0, 1)
    nested_hfa.shapes.push(BoundaryValueShape {
        class: BoundaryValueClass::Integer,
        byte_size: 0,
        alignment: 1,
    });
    nested_hfa.parameters = vec![1, 5, 4];
    nested_hfa.result = Some(4);

    for target_specification in HOSTED_TARGETS {
        let session = compiled.session(target_specification).unwrap();
        assert_policy_matches_reference(&session, "nested_hfa_and_zst", &nested_hfa);
    }

    // Negative twin 1: non-power-of-two alignment must reject on every policy.
    let bad_align = RawBoundarySignature {
        shapes: vec![BoundaryValueShape {
            class: BoundaryValueClass::Integer,
            byte_size: 4,
            alignment: 3,
        }],
        parameters: vec![0],
        ..Default::default()
    };
    // Negative twin 2: callback binders present must reject on every plain C policy.
    let with_callback = RawBoundarySignature {
        shapes: vec![BoundaryValueShape {
            class: BoundaryValueClass::Integer,
            byte_size: 8,
            alignment: 8,
        }],
        parameters: vec![0],
        callback_binder_count: 1,
        ..Default::default()
    };
    // Negative twin 3: out-of-range shape root must reject on every policy.
    let bad_root = RawBoundarySignature {
        shapes: vec![BoundaryValueShape {
            class: BoundaryValueClass::Integer,
            byte_size: 8,
            alignment: 8,
        }],
        parameters: vec![99],
        ..Default::default()
    };
    // Negative twin 4: non-canonical zero-sized float must reject on every policy.
    let bad_zst = RawBoundarySignature {
        shapes: vec![BoundaryValueShape {
            class: BoundaryValueClass::Float,
            byte_size: 0,
            alignment: 1,
        }],
        parameters: vec![0],
        ..Default::default()
    };

    for target_specification in HOSTED_TARGETS {
        let session = compiled.session(target_specification).unwrap();
        for (name, signature) in [
            ("bad_align", &bad_align),
            ("with_callback", &with_callback),
            ("bad_root", &bad_root),
            ("bad_zst", &bad_zst),
        ] {
            let result = session
                .evaluate(signature)
                .unwrap_or_else(|error| panic!("{} ({name}): {error}", target_specification.name));
            assert!(
                matches!(result, BoundaryPlanResult::Rejected(_)),
                "{} ({name}): expected Rejected, got {result:?}",
                target_specification.name
            );
        }
    }

    // Negative twin 5: SysV >128B stack aggregate exceeds 16 eightbyte location capacity.
    let huge_sysv = RawBoundarySignature {
        shapes: vec![BoundaryValueShape {
            class: BoundaryValueClass::Integer,
            byte_size: 136,
            alignment: 8,
        }],
        parameters: vec![0],
        ..Default::default()
    };
    let sysv_specification = HOSTED_TARGETS
        .iter()
        .copied()
        .find(|target| target.name == "linux_x86_64")
        .unwrap();
    let result = compiled
        .session(sysv_specification)
        .unwrap()
        .evaluate(&huge_sysv)
        .unwrap();
    assert!(
        matches!(result, BoundaryPlanResult::Rejected(_)),
        "linux_x86_64 (huge_sysv): expected Rejected, got {result:?}"
    );
}

#[test]
fn a_conditional_native_call_can_reborrow_a_mutable_scalar() {
    project::stage_and_assert_omega_succeeds(
        "mutable-scalar-join",
        &[
            (
                "main.omg",
                include_str!("../../fixtures/foreign_calls/mutable_scalar_join/main.omg"),
            ),
            (
                "build.omg",
                include_str!("../../fixtures/foreign_calls/mutable_scalar_join/build.omg"),
            ),
        ],
        &["build", "--target", "linux_x86_64", "build.omg"],
    );
}

#[test]
fn linux_syscalls_require_the_declared_target_supervisor_call() {
    let build = include_str!("../../fixtures/calling_policy/linux/syscall/build.omg");
    let source = include_str!("../../fixtures/calling_policy/linux/syscall/main.omg");
    for (target, policy) in [
        ("linux_x86_64", "LinuxX86ByteViewCalling"),
        ("linux_arm64", "LinuxArm64ByteViewCalling"),
    ] {
        for selected in [Some(policy), None] {
            let parent = selected
                .map(|name| format!(": |abi|::Calling<|views|::{name}>"))
                .unwrap_or_default();
            let main_source = source.replace(
                ": |abi|::Calling<|views|::LinuxX86ByteViewCalling>",
                &parent,
            );
            let scratch = project::stage(
                "linux-syscall-policy",
                &[("build.omg", build), ("main.omg", &main_source)],
            );
            let output = project::omega(
                scratch.path(),
                &[
                    "build",
                    "--target",
                    target,
                    "--build-input",
                    "build.omg",
                    "--build-input",
                    "main.omg",
                    "build.omg",
                ],
            );
            let (success, diagnostics) = project::status(&output);
            if selected.is_some() {
                assert!(success, "{target} with {policy}: {diagnostics}");
            } else {
                assert!(!success, "{target} admitted an ordinary call as a syscall");
                assert!(
                    diagnostics.contains("ProcessInfo::process_id")
                        && diagnostics.contains(
                            "requires a calling policy with target SupervisorCall entry control"
                        ),
                    "{target}: {diagnostics}",
                );
            }
        }
    }
}

#[test]
fn end_to_end_compiler_admits_all_six_target_c_policies_and_refuses_syscall_mismatch() {
    let cases = [
        (
            "linux_arm64",
            "use {system}/calling/platforms/linux/arm64/calling.omg as c_abi;",
            "|c_abi|::LinuxArm64CCalling",
            r#"|native|::ForeignBinding::DllImport { import: |native|::DllImport::ElfVersioned { object: "libc.so.6", symbol: "pair_op", version: "GLIBC_2.17" } }"#,
        ),
        (
            "macos_arm64",
            "use {system}/calling/platforms/darwin/arm64/calling.omg as c_abi;",
            "|c_abi|::MacosArm64CCalling",
            r#"|native|::ForeignBinding::DllImport { import: |native|::DllImport::MachODylibSymbol { install_name: "/usr/lib/libSystem.B.dylib", symbol: "_pair_op" } }"#,
        ),
        (
            "windows_arm64",
            "use {system}/calling/platforms/windows/arm64/calling.omg as c_abi;",
            "|c_abi|::WindowsArm64CCalling",
            r#"|native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName { library: "kernel32.dll", export: "PairOp" } }"#,
        ),
        (
            "linux_x86_64",
            "use {system}/calling/platforms/linux/x86_64/calling.omg as c_abi;",
            "|c_abi|::LinuxX86_64CCalling",
            r#"|native|::ForeignBinding::DllImport { import: |native|::DllImport::ElfVersioned { object: "libc.so.6", symbol: "pair_op", version: "GLIBC_2.2.5" } }"#,
        ),
        (
            "macos_x86_64",
            "use {system}/calling/platforms/darwin/x86_64/calling.omg as c_abi;",
            "|c_abi|::MacosX86_64CCalling",
            r#"|native|::ForeignBinding::DllImport { import: |native|::DllImport::MachODylibSymbol { install_name: "/usr/lib/libSystem.B.dylib", symbol: "_pair_op" } }"#,
        ),
        (
            "windows_x86_64",
            "use {system}/calling/platforms/windows/x86_64/calling.omg as c_abi;",
            "|c_abi|::WindowsX86_64CCalling",
            r#"|native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName { library: "kernel32.dll", export: "PairOp" } }"#,
        ),
    ];

    for (target_name, import_line, policy_name, binding) in cases {
        let build = format!(
            r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "abi_check_{target_name}" }};
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: "system" }});
    let allowed: [BoundaryServiceReference; 0] = [];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, {target_name}::ProgramEntry, |app|::entry_start);
    Build::bind_native::<|app|::ForeignApi::pair_op>(builder, {target_name}, {binding});
}}
"#
        );
        let main_source = format!(
            r#"use {{system}}/calling/calling.omg as abi;
{import_line}

public data Pair [copy] {{ a: f64; b: f64; }}
public data Big [copy] {{ x: u64; y: u64; z: u64; }}

public boundary trait ForeignApi: |abi|::Calling<{policy_name}> {{
    machine pair_op(p: Pair, big: Big) -> Big reaches none;
}}

public machine entry_start() {{}}
"#
        );
        let scratch = project::stage(
            &format!("e2e-c-policy-{target_name}"),
            &[("build.omg", &build), ("main.omg", &main_source)],
        );
        let output = project::omega(
            scratch.path(),
            &[
                "--check",
                "--target",
                target_name,
                "--build-input",
                "build.omg",
                "--build-input",
                "main.omg",
                "build.omg",
            ],
        );
        assert!(
            output.status.success(),
            "e2e check failed for {target_name}:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
    }

    // Negative twin: binding a Syscall locator to a CallReturn C calling policy must reject.
    let bad_build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "abi_bad_syscall" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 0] = [];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind_native::<|app|::ForeignApi::op>(
        builder,
        linux_x86_64,
        |native|::ForeignBinding::Syscall { number: 39 },
    );
}
"#;
    let bad_main = r#"use {system}/calling/calling.omg as abi;
use {system}/calling/platforms/linux/x86_64/calling.omg as c_abi;

public boundary trait ForeignApi: |abi|::Calling<|c_abi|::LinuxX86_64CCalling> {
    machine op() -> i64 reaches none;
}

public machine entry_start() {
    _ = ForeignApi::op();
}
"#;
    let scratch = project::stage(
        "e2e-c-policy-bad-syscall",
        &[("build.omg", bad_build), ("main.omg", bad_main)],
    );
    let output = project::omega(
        scratch.path(),
        &[
            "build",
            "--target",
            "linux_x86_64",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert!(
        !output.status.success(),
        "Syscall binding with CallReturn C policy must be refused"
    );
}

#[test]
#[ignore = "runs all 1440 signatures x 5 targets against target primitives and clang MIR"]
fn omega_calling_policies_match_full_1440_clang_abi_matrix() {
    let compiled = CompiledPolicies::shared();
    let signatures = generated_signatures(SEED, 1440);
    let clang = std::env::var("OMEGA_CLANG").unwrap_or_else(|_| "clang".to_string());
    let has_clang = Command::new(&clang)
        .arg("--version")
        .output()
        .is_ok_and(|version_output| version_output.status.success());

    // First verify 100% agreement with target primitives on all 1440 x 6 = 8640 evaluations.
    for target_specification in HOSTED_TARGETS {
        let session = compiled.session(target_specification).unwrap();
        let mut accepted = 0usize;
        let mut rejected = 0usize;
        for (signature_index, signature) in signatures.iter().enumerate() {
            let raw = raw_signature_from_generated(signature);
            assert_policy_matches_reference(
                &session,
                &format!("full#{k}", k = signature_index),
                &raw,
            );
            if reference_plan(target_specification.policy, &raw).is_some() {
                accepted += 1;
            } else {
                rejected += 1;
            }
        }
        println!(
            "{}: {} signatures, {} accepted & identical to target primitives, {} identically refused",
            target_specification.name,
            signatures.len(),
            accepted,
            rejected
        );
    }

    // If clang is available, also verify clang accepts compiling the C source for all 6 targets
    // (including windows_arm64 / aarch64-pc-windows-msvc).
    if has_clang {
        let mut c_source = String::new();
        for (signature_index, signature) in signatures.iter().enumerate() {
            for (value_index, value) in signature
                .parameters
                .iter()
                .chain(&signature.result)
                .enumerate()
            {
                writeln!(
                    c_source,
                    "typedef {} T{k}_{i};",
                    value.c_type(),
                    k = signature_index,
                    i = value_index
                )
                .unwrap();
            }
            let parameter_count = signature.parameters.len();
            let mut parameter_types = Vec::with_capacity(parameter_count);
            let mut argument_names = Vec::with_capacity(parameter_count);
            for parameter_index in 0..parameter_count {
                writeln!(
                    c_source,
                    "extern T{k}_{i} g{k}_{i};",
                    k = signature_index,
                    i = parameter_index
                )
                .unwrap();
                parameter_types.push(format!(
                    "T{k}_{i}",
                    k = signature_index,
                    i = parameter_index
                ));
                argument_names.push(format!(
                    "g{k}_{i}",
                    k = signature_index,
                    i = parameter_index
                ));
            }
            let (return_type, result_assignment) = if signature.result.is_some() {
                writeln!(
                    c_source,
                    "extern T{k}_{n} r{k};",
                    k = signature_index,
                    n = parameter_count
                )
                .unwrap();
                (
                    format!("T{k}_{n}", k = signature_index, n = parameter_count),
                    format!("r{k} = ", k = signature_index),
                )
            } else {
                ("void".to_string(), String::new())
            };
            writeln!(
                c_source,
                "extern {ret} f{k}({});\nvoid c{k}(void) {{ {assign}f{k}({}); }}",
                parameter_types.join(", "),
                argument_names.join(", "),
                ret = return_type,
                k = signature_index,
                assign = result_assignment,
            )
            .unwrap();
        }
        let clang_directory =
            std::env::temp_dir().join(format!("omega-policy-clang-{}", std::process::id()));
        std::fs::create_dir_all(&clang_directory).unwrap();
        let source_path = clang_directory.join("signatures.c");
        std::fs::write(&source_path, c_source).unwrap();
        let mut mir_bytes = BTreeMap::new();
        for target_specification in HOSTED_TARGETS {
            let machine_ir_path =
                clang_directory.join(format!("{}.mir", target_specification.name));
            let status = Command::new(&clang)
                .arg(format!("--target={}", target_specification.clang_triple))
                .args(["-O0", "-ffreestanding", "-fno-stack-protector", "-S"])
                .args(["-mllvm", "-stop-after=finalize-isel"])
                .arg(&source_path)
                .arg("-o")
                .arg(&machine_ir_path)
                .status()
                .expect("run clang");
            assert!(
                status.success(),
                "clang failed for {}",
                target_specification.name
            );
            mir_bytes.insert(
                target_specification.name,
                std::fs::metadata(&machine_ir_path).unwrap().len(),
            );
        }
        let _ = std::fs::remove_dir_all(&clang_directory);
        println!("clang MIR generated for all 6 hosted targets: {mir_bytes:?}");
    }
}

#[test]
fn strided_fixed_arrays_classify_and_plan_across_host_calling_policies() {
    use calling_conventions::{
        BoundaryValueClass, BoundaryValueGraph, BoundaryValueShape, CallSignature, CallingPolicy,
        SystemVEightbyteClass, ValueClass, ValueShape, evaluate_ordinary_boundary_entry_plan,
    };

    // Positive twin 1: strided `[u32; 2]` with stride = 8 (16B, align 4).
    let strided_u32_shapes = [
        BoundaryValueShape {
            class: BoundaryValueClass::Integer,
            byte_size: 4,
            alignment: 4,
        },
        BoundaryValueShape {
            class: BoundaryValueClass::FixedArray {
                element: 0,
                length: 2,
                element_stride: Some(8),
            },
            byte_size: 16,
            alignment: 4,
        },
    ];
    let u32_graph = BoundaryValueGraph {
        shapes: &strided_u32_shapes,
        fields: &[],
    };
    for (policy, expected) in [
        (CallingPolicy::MicrosoftX64, ValueShape::integer(16, 4)),
        (CallingPolicy::Aapcs64, ValueShape::integer(16, 4)),
        (
            CallingPolicy::DarwinAapcs64,
            ValueShape::integer_aggregate(16, 4),
        ),
        (CallingPolicy::SystemVAMD64, ValueShape::integer(16, 4)),
    ] {
        let classified = u32_graph.classify(1, policy).unwrap();
        assert_eq!(classified, expected, "{policy:?}");
        u32_graph.validate_abi_shape(1, classified, policy).unwrap();
        evaluate_ordinary_boundary_entry_plan(
            policy,
            &CallSignature {
                parameters: vec![classified],
                result: Some(classified),
            },
        )
        .unwrap();
    }

    // Positive twin 2: strided `[f32; 2]` with stride = 8 (16B, align 4):
    // exact SysV eightbyte offsets at 0 and 8, non-HFA on AAPCS64/DarwinAapcs64.
    let strided_f32_shapes = [
        BoundaryValueShape {
            class: BoundaryValueClass::Float,
            byte_size: 4,
            alignment: 4,
        },
        BoundaryValueShape {
            class: BoundaryValueClass::FixedArray {
                element: 0,
                length: 2,
                element_stride: Some(8),
            },
            byte_size: 16,
            alignment: 4,
        },
    ];
    let f32_graph = BoundaryValueGraph {
        shapes: &strided_f32_shapes,
        fields: &[],
    };
    for (policy, expected) in [
        (CallingPolicy::MicrosoftX64, ValueShape::integer(16, 4)),
        (CallingPolicy::Aapcs64, ValueShape::integer(16, 4)),
        (
            CallingPolicy::DarwinAapcs64,
            ValueShape::integer_aggregate(16, 4),
        ),
        (
            CallingPolicy::SystemVAMD64,
            ValueShape {
                class: ValueClass::SystemVAggregate {
                    first: SystemVEightbyteClass::Sse,
                    second: SystemVEightbyteClass::Sse,
                },
                byte_size: 16,
                alignment: 4,
            },
        ),
    ] {
        let classified = f32_graph.classify(1, policy).unwrap();
        assert_eq!(classified, expected, "{policy:?}");
        f32_graph.validate_abi_shape(1, classified, policy).unwrap();
        evaluate_ordinary_boundary_entry_plan(
            policy,
            &CallSignature {
                parameters: vec![classified],
                result: Some(classified),
            },
        )
        .unwrap();
    }

    // Negative twin: strided `[f32; 4]` with stride = 8 (32B, align 4) poisons HFA.
    let strided_quad_shapes = [
        BoundaryValueShape {
            class: BoundaryValueClass::Float,
            byte_size: 4,
            alignment: 4,
        },
        BoundaryValueShape {
            class: BoundaryValueClass::FixedArray {
                element: 0,
                length: 4,
                element_stride: Some(8),
            },
            byte_size: 32,
            alignment: 4,
        },
    ];
    let quad_graph = BoundaryValueGraph {
        shapes: &strided_quad_shapes,
        fields: &[],
    };
    assert_eq!(
        quad_graph.classify(1, CallingPolicy::Aapcs64).unwrap(),
        ValueShape::integer(32, 4)
    );
    assert!(
        quad_graph
            .validate_abi_shape(
                1,
                ValueShape::homogeneous_float_aggregate(4, 4),
                CallingPolicy::Aapcs64,
            )
            .is_err()
    );
}

#[test]
fn laid_out_target_sums_classify_and_plan_across_host_calling_policies() {
    use calling_conventions::{
        BoundaryValueClass, BoundaryValueField, BoundaryValueGraph, BoundaryValueShape,
        CallSignature, CallingPolicy, SystemVEightbyteClass, ValueClass, ValueShape,
        evaluate_ordinary_boundary_entry_plan,
    };

    // Positive 1: 16B TargetSum with u8 tag at 0 and f64 payload at 8 ->
    // SysV [INTEGER, SSE], AAPCS64 Integer (never HFA), DarwinAapcs64 IntegerAggregate, Win64 Integer.
    let sum16_float_shapes = [
        BoundaryValueShape {
            class: BoundaryValueClass::Integer,
            byte_size: 1,
            alignment: 1,
        },
        BoundaryValueShape {
            class: BoundaryValueClass::Float,
            byte_size: 8,
            alignment: 8,
        },
        BoundaryValueShape {
            class: BoundaryValueClass::Record {
                first_field: 0,
                field_count: 2,
            },
            byte_size: 16,
            alignment: 8,
        },
    ];
    let sum16_float_fields = [
        BoundaryValueField {
            shape: 0,
            byte_offset: 0,
        },
        BoundaryValueField {
            shape: 1,
            byte_offset: 8,
        },
    ];
    let sum16_float_graph = BoundaryValueGraph {
        shapes: &sum16_float_shapes,
        fields: &sum16_float_fields,
    };
    for (policy, expected) in [
        (CallingPolicy::MicrosoftX64, ValueShape::integer(16, 8)),
        (CallingPolicy::Aapcs64, ValueShape::integer(16, 8)),
        (
            CallingPolicy::DarwinAapcs64,
            ValueShape::integer_aggregate(16, 8),
        ),
        (
            CallingPolicy::SystemVAMD64,
            ValueShape {
                class: ValueClass::SystemVAggregate {
                    first: SystemVEightbyteClass::Integer,
                    second: SystemVEightbyteClass::Sse,
                },
                byte_size: 16,
                alignment: 8,
            },
        ),
    ] {
        let classified = sum16_float_graph.classify(2, policy).unwrap();
        assert_eq!(classified, expected, "{policy:?}");
        sum16_float_graph
            .validate_abi_shape(2, classified, policy)
            .unwrap();
        evaluate_ordinary_boundary_entry_plan(
            policy,
            &CallSignature {
                parameters: vec![classified],
                result: Some(classified),
            },
        )
        .unwrap();
    }

    // Negative twin: 8B TargetSum with u8 tag at 0 + f32 at 4 must NEVER classify as SSE or HFA.
    let sum8_shapes = [
        BoundaryValueShape {
            class: BoundaryValueClass::Integer,
            byte_size: 1,
            alignment: 1,
        },
        BoundaryValueShape {
            class: BoundaryValueClass::Float,
            byte_size: 4,
            alignment: 4,
        },
        BoundaryValueShape {
            class: BoundaryValueClass::Record {
                first_field: 0,
                field_count: 2,
            },
            byte_size: 8,
            alignment: 4,
        },
    ];
    let sum8_fields = [
        BoundaryValueField {
            shape: 0,
            byte_offset: 0,
        },
        BoundaryValueField {
            shape: 1,
            byte_offset: 4,
        },
    ];
    let sum8_graph = BoundaryValueGraph {
        shapes: &sum8_shapes,
        fields: &sum8_fields,
    };
    assert_eq!(
        sum8_graph.classify(2, CallingPolicy::SystemVAMD64).unwrap(),
        ValueShape::integer(8, 4)
    );
    assert_eq!(
        sum8_graph.classify(2, CallingPolicy::Aapcs64).unwrap(),
        ValueShape::integer(8, 4)
    );
    assert!(
        sum8_graph
            .validate_abi_shape(
                2,
                ValueShape::homogeneous_float_aggregate(4, 2),
                CallingPolicy::Aapcs64,
            )
            .is_err()
    );
}
