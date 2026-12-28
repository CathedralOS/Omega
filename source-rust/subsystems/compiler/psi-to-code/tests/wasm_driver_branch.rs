// We test the native driver's Wasm branch (`Wasm32Freestanding` and
// `Wasm32WasiP2`), verifying register-stage bypass, validation, and Wasmtime execution.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;

use native_artifact::RequestedNativeArtifact;
use native_compiler::wasm::validate::{
    ComponentValidationContract, ValidationContract, validate_wasm_binary,
    validate_wasm_component_binary,
};
use native_compiler::{SavedProgramTarget, TargetProviderInstallation};
use psi_authorization::{HostProducerTrust, authorize_terminal_artifact};
use psi_publication_records::{ExportedMachine, PublishedEntryMetadata, TerminalMachineProvenance};
use semantic_vocabulary::compiler_evaluation::{
    CompilerEvaluationDeclaration, CompilerEvaluationEffects, DeclarationCustody,
};
use semantic_vocabulary::{
    BlockId, ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, OperationId,
    ScalarType, ValueId,
};
use target::{
    ForeignSharedLibraryExportRequest, ForeignSharedLibraryExportTarget,
    ForeignSharedLibraryRequest, NativeApplicationMetadata, TargetProfile,
};
use terminal_codec::CanonicalTerminalArtifact;
use terminal_psi::{
    Block, BoundaryParameterKind, MachineContract, Operation, OperationKind, OperationResult,
    ProofCallableAssociation, ProofCallableHeader, ProofDeclarationId, SuccessorEdge,
    TargetMachineCallable, TerminalMachine, TerminalMachineResult, TerminalModule, Terminator,
    TrappingIntegerOperation, ValueDeclaration,
};

#[path = "support/wasmtime.rs"]
mod wasmtime;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "omega_wasm_driver_test_{}_{}_{:?}",
            tag,
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn i64_ty() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap())
}

fn val_decl(id: u64, scalar_type: ScalarType) -> ValueDeclaration {
    ValueDeclaration {
        id: ValueId::new(id).unwrap(),
        scalar_type,
        qualifications: Default::default(),
    }
}

fn op(id: u64, result: ValueDeclaration, kind: OperationKind) -> Operation {
    Operation::unsuspended(
        OperationId::new(id).unwrap(),
        OperationResult::Scalar(result),
        kind,
    )
}

fn empty_successor(edge: u64, target: u64) -> SuccessorEdge {
    SuccessorEdge {
        edge: EdgeId::new(edge).unwrap(),
        target: BlockId::new(target).unwrap(),
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments: Vec::new().into(),
        cleanup_actions: Vec::new().into(),
    }
}

/// Builds a `TerminalModule` containing `fact(n: i64) -> i64` implemented
/// with multi-block control flow, signed checked integer arithmetic, and recursion.
fn build_recursive_factorial_module() -> TerminalModule {
    let entry_id = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(entry_id);

    let factorial_input = val_decl(1, i64_ty());
    let one = val_decl(2, i64_ty());
    let base_condition = val_decl(
        3,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    let base_result = val_decl(4, i64_ty());
    let decremented_input = val_decl(5, i64_ty());
    let recursive_result = val_decl(6, i64_ty());
    let factorial_product = val_decl(7, i64_ty());

    let fact_machine = TerminalMachine {
        id: entry_id,
        attachment: None,
        structural_places: Default::default(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        entry: BlockId::new(1).unwrap(),
        blocks: vec![
            Block {
                assembly_exit: None,
                id: BlockId::new(1).unwrap(),
                parameters: vec![factorial_input].into(),
                erased_scalar_formals: Vec::new().into(),
                erased_proof_formals: Vec::new().into(),
                structural_parameters: Default::default(),
                operations: vec![
                    op(
                        1,
                        one,
                        OperationKind::IntegerConstant {
                            value: IntegerValue::Signed(1),
                        },
                    ),
                    op(
                        2,
                        base_condition,
                        OperationKind::IntegerLessOrEqual {
                            left: factorial_input.id,
                            right: one.id,
                        },
                    ),
                ]
                .into(),
                terminator: Terminator::Conditional {
                    condition: base_condition.id,
                    when_true: empty_successor(1, 2).into(),
                    when_false: empty_successor(2, 3).into(),
                },
            },
            Block {
                assembly_exit: None,
                id: BlockId::new(2).unwrap(),
                parameters: Default::default(),
                erased_scalar_formals: Vec::new().into(),
                erased_proof_formals: Vec::new().into(),
                structural_parameters: Default::default(),
                operations: vec![op(
                    3,
                    base_result,
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Signed(1),
                    },
                )]
                .into(),
                terminator: Terminator::Return {
                    edge: EdgeId::new(3).unwrap(),
                    value: base_result.id,
                    cleanup_actions: Vec::new().into(),
                },
            },
            Block {
                assembly_exit: None,
                id: BlockId::new(3).unwrap(),
                parameters: Default::default(),
                erased_scalar_formals: Vec::new().into(),
                erased_proof_formals: Vec::new().into(),
                structural_parameters: Default::default(),
                operations: vec![
                    op(
                        4,
                        decremented_input,
                        OperationKind::TrappingInteger {
                            operation: TrappingIntegerOperation::Subtract {
                                left: factorial_input.id,
                                right: one.id,
                            },
                        },
                    ),
                    op(
                        5,
                        recursive_result,
                        OperationKind::Call {
                            callee: entry_id,
                            arguments: vec![decremented_input.id].into(),
                            erased_arguments: Vec::new().into(),
                            erased_proof_arguments: Vec::new().into(),
                            requirement_obligations: Vec::new().into(),
                            crash_continuations: Vec::new().into(),
                        },
                    ),
                    op(
                        6,
                        factorial_product,
                        OperationKind::TrappingInteger {
                            operation: TrappingIntegerOperation::Multiply {
                                left: factorial_input.id,
                                right: recursive_result.id,
                            },
                        },
                    ),
                ]
                .into(),
                terminator: Terminator::Return {
                    edge: EdgeId::new(4).unwrap(),
                    value: factorial_product.id,
                    cleanup_actions: Vec::new().into(),
                },
            },
        ]
        .into(),
        ranked_scc: None,
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        contract: MachineContract {
            selected_application: Default::default(),
            declaration: None,
            parameters: vec![factorial_input],
            parameter_order: vec![BoundaryParameterKind::Scalar],
            structural_parameters: Vec::new(),
            entry_claims: Vec::new(),
            content_entry_claims: Vec::new(),
            result: TerminalMachineResult::Scalar(val_decl(0x100, i64_ty())),
            declared_service_reach: None,
            closed_reach_application: Default::default(),
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
    };

    let decl_id = ProofDeclarationId(0);
    let mut id_builder = terminal_psi::TerminalIdentityTableBuilder::default();
    let callable_text = id_builder.intern("fact");
    module.identities = id_builder.build();
    let scope = &mut module.scalars.scalar_applications.proof_scope;
    scope.callables.insert(ProofCallableAssociation::Callable {
        declaration: decl_id,
        callable: TargetMachineCallable::Machine(entry_id),
    });
    scope.callable_headers.insert(ProofCallableHeader {
        declaration: decl_id,
        callable: Ok(callable_text),
        package: None,
        product_eligible: true,
        supplies_checked_body: true,
        type_parameter_count: 0,
        compiler_evaluation: Ok(CompilerEvaluationDeclaration {
            name: "fact".into(),
            custody: DeclarationCustody::Toolchain,
            effects: CompilerEvaluationEffects::default(),
            local_terminates: true,
            entry_requires: false,
            linear_carrier: None,
            invocation_refusal: None,
            selections: Ok(Vec::new()),
        }),
        synchronous_invocations: Ok(Vec::new()),
    });

    module.machines = vec![fact_machine];
    module
}

#[test]
fn driver_produce_branches_to_wasm_and_runs_in_wasmtime() {
    use native_compiler::test_support::{NativePipelineUnit, native_pipeline_invocations};

    let first = native_pipeline_invocations().len();
    let module = build_recursive_factorial_module();
    let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();

    let mut provenance = TerminalMachineProvenance::default();
    provenance.name(MachineId::new(1).unwrap(), "fact".to_owned(), None);
    let profile = TargetProfile::Wasm32Freestanding;
    let metadata =
        PublishedEntryMetadata::new(provenance, false, Vec::new(), Ok(Vec::new()), Vec::new())
            .with_exported_machines(vec![ExportedMachine {
                target: profile.target_name().into(),
                declaration_path: "fact".into(),
                machine: MachineId::new(1).unwrap(),
            }]);

    let artifact = CanonicalTerminalArtifact::from_parts(module, record, None)
        .unwrap()
        .with_publication(Arc::new(metadata), None)
        .unwrap();
    let identity = artifact.manifest().identity();
    let trust = HostProducerTrust::accept("wasm driver branch integration test");
    let program = authorize_terminal_artifact(Arc::new(artifact), Some(&trust)).unwrap();

    let settings = Default::default();
    let application = NativeApplicationMetadata {
        name: Some("fact_module".to_owned()),
        foreign_shared_library: Some(ForeignSharedLibraryRequest {
            library_name: b"fact_module".to_vec(),
            file_name: "fact_module.wasm".to_owned(),
            exports: vec![ForeignSharedLibraryExportRequest {
                declaration_path: "fact".to_owned(),
                target: ForeignSharedLibraryExportTarget::Function { machine_id: 1 },
                export_name: b"fact".to_vec(),
                ordinal: None,
                section: Vec::new(),
            }],
        }),
        ..Default::default()
    };

    let target = SavedProgramTarget {
        profile,
        installation: TargetProviderInstallation::new(identity, profile, Default::default()),
        requested_boundaries: Vec::new(),
        application,
        optimizations: &settings,
        behavior_exclusions: &[],
        x86_features: target::X86FeatureSet::EMPTY,
        x86_scalar_fma_provider: None,
    };

    let emission = native_compiler::prepare_saved_program(program, target)
        .expect("prepare_saved_program for wasm32_freestanding")
        .emit(&[], &Default::default())
        .expect("emit wasm module via driver branch");

    // Stack emission must complete admission without entering register stages.
    let invocations = native_pipeline_invocations();
    let root = invocations[first..]
        .iter()
        .find(|event| event.profile == profile && event.unit == NativePipelineUnit::Application)
        .expect("observed Wasm application");
    assert!(root.completed);
    assert_eq!(root.stages, [1, 0, 0, 0, 0, 0, 0]);

    let (requested, _) = emission.image.parts();
    let RequestedNativeArtifact::Wasm(wasm_artifact) = requested else {
        panic!("expected RequestedNativeArtifact::Wasm, got another artifact kind");
    };
    assert_eq!(
        wasm_artifact.target_profile(),
        TargetProfile::Wasm32Freestanding
    );
    assert_eq!(wasm_artifact.file_name(), "fact_module.wasm");
    assert!(
        wasm_artifact
            .exported_symbols()
            .iter()
            .any(|symbol| symbol.as_ref() == "fact")
    );
    assert!(!wasm_artifact.is_memory64());

    // Validate structurally via native-compiler's wasm validator with zero ambient imports.
    validate_wasm_binary(
        wasm_artifact.wasm_bytes(),
        &ValidationContract {
            expect_memory64: false,
            expected_imports: Vec::new(),
        },
    )
    .expect("in-process structural validator");

    let Some(wasmtime_path) = wasmtime::discover_wasmtime() else {
        return;
    };

    let tmp = TempDirGuard::new("driver_fact");
    let wasm_path = tmp.path().join("fact_module.wasm");
    let cwasm_path = tmp.path().join("fact_module.cwasm");
    std::fs::write(&wasm_path, wasm_artifact.wasm_bytes()).unwrap();

    let compile_out = Command::new(&wasmtime_path)
        .arg("compile")
        .arg("-o")
        .arg(&cwasm_path)
        .arg(&wasm_path)
        .output()
        .expect("run wasmtime compile");
    assert!(
        compile_out.status.success(),
        "wasmtime compile failed: {}",
        String::from_utf8_lossy(&compile_out.stderr)
    );

    let run_out = Command::new(&wasmtime_path)
        .arg("run")
        .arg("--invoke")
        .arg("fact")
        .arg(&wasm_path)
        .arg("6")
        .output()
        .expect("run wasmtime fact 6");
    assert!(
        run_out.status.success(),
        "wasmtime run failed: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    assert_eq!(
        stdout.trim(),
        "720",
        "expected fact(6) == 720, got {stdout:?}"
    );
}

#[test]
fn driver_produce_branches_to_wasm32_wasi_p2_component_and_wit() {
    let module = build_recursive_factorial_module();
    let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();

    let mut provenance = TerminalMachineProvenance::default();
    provenance.name(MachineId::new(1).unwrap(), "fact".to_owned(), None);
    let profile = TargetProfile::Wasm32WasiP2;
    let metadata =
        PublishedEntryMetadata::new(provenance, false, Vec::new(), Ok(Vec::new()), Vec::new())
            .with_exported_machines(vec![ExportedMachine {
                target: profile.target_name().into(),
                declaration_path: "fact".into(),
                machine: MachineId::new(1).unwrap(),
            }]);

    let artifact = CanonicalTerminalArtifact::from_parts(module, record, None)
        .unwrap()
        .with_publication(Arc::new(metadata), None)
        .unwrap();
    let identity = artifact.manifest().identity();
    let trust = HostProducerTrust::accept("wasm32_wasi_p2 driver branch integration test");
    let program = authorize_terminal_artifact(Arc::new(artifact), Some(&trust)).unwrap();

    let settings = Default::default();
    let application = NativeApplicationMetadata {
        name: Some("fact_p2".to_owned()),
        foreign_shared_library: Some(ForeignSharedLibraryRequest {
            library_name: b"fact_p2".to_vec(),
            file_name: "fact_p2.wasm".to_owned(),
            exports: vec![ForeignSharedLibraryExportRequest {
                declaration_path: "fact".to_owned(),
                target: ForeignSharedLibraryExportTarget::Function { machine_id: 1 },
                export_name: b"fact".to_vec(),
                ordinal: None,
                section: Vec::new(),
            }],
        }),
        ..Default::default()
    };

    let target = SavedProgramTarget {
        profile,
        installation: TargetProviderInstallation::new(identity, profile, Default::default()),
        requested_boundaries: Vec::new(),
        application,
        optimizations: &settings,
        behavior_exclusions: &[],
        x86_features: target::X86FeatureSet::EMPTY,
        x86_scalar_fma_provider: None,
    };

    let emission = native_compiler::prepare_saved_program(program, target)
        .expect("prepare_saved_program for wasm32_wasi_p2")
        .emit(&[], &Default::default())
        .expect("emit wasm32_wasi_p2 component via driver branch");

    let (requested, _) = emission.image.parts();
    let RequestedNativeArtifact::Wasm(wasm_artifact) = requested else {
        panic!("expected RequestedNativeArtifact::Wasm, got another artifact kind");
    };
    assert_eq!(wasm_artifact.target_profile(), TargetProfile::Wasm32WasiP2);
    assert_eq!(wasm_artifact.file_name(), "fact_p2.wasm");
    assert_eq!(&wasm_artifact.wasm_bytes()[..8], b"\0asm\x0d\0\x01\0");
    assert!(!wasm_artifact.is_memory64());

    let wit = wasm_artifact
        .wit_text()
        .expect("companion WIT text emitted for SharedLibrary component");
    assert!(
        wit.contains("package omega:fact-p2@0.1.0;"),
        "unexpected WIT package header: {wit}"
    );
    assert!(
        !wit.contains("wasi:cli/run"),
        "SharedLibrary WIT should not export wasi:cli/run: {wit}"
    );
    assert!(
        wit.contains("fact: func(") && wit.contains("-> s64;"),
        "expected fact: func(...) -> s64 in WIT, got: {wit}"
    );

    validate_wasm_component_binary(
        wasm_artifact.wasm_bytes(),
        &ComponentValidationContract::default(),
    )
    .expect("structural component validator with zero ambient imports");

    let Some(wasmtime_path) = wasmtime::discover_wasmtime() else {
        return;
    };

    let tmp = TempDirGuard::new("driver_fact_p2");
    let wasm_path = tmp.path().join("fact_p2.wasm");
    let cwasm_path = tmp.path().join("fact_p2.cwasm");
    std::fs::write(&wasm_path, wasm_artifact.wasm_bytes()).unwrap();

    let compile_out = Command::new(&wasmtime_path)
        .arg("compile")
        .arg("-W")
        .arg("component-model=y")
        .arg("-o")
        .arg(&cwasm_path)
        .arg(&wasm_path)
        .output()
        .expect("run wasmtime compile -W component-model=y");
    assert!(
        compile_out.status.success(),
        "wasmtime component compile failed: {}",
        String::from_utf8_lossy(&compile_out.stderr)
    );

    let run_out = Command::new(&wasmtime_path)
        .arg("run")
        .arg("-W")
        .arg("component-model=y")
        .arg("--invoke")
        .arg("fact(6)")
        .arg(&wasm_path)
        .output()
        .expect("run wasmtime component fact(6)");
    assert!(
        run_out.status.success(),
        "wasmtime component run failed: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    assert_eq!(
        stdout.trim(),
        "720",
        "expected fact(6) == 720, got {stdout:?}"
    );
}
