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
use psi_publication_records::{PublishedEntryMetadata, TerminalMachineProvenance};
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
        arguments: Vec::new(),
        erased_arguments: Vec::new(),
        erased_proof_arguments: Vec::new(),
        structural_arguments: Vec::new(),
        cleanup_actions: Vec::new(),
    }
}

/// Builds a `TerminalModule` containing `fact(n: i64) -> i64` implemented
/// with multi-block control flow, signed checked integer arithmetic, and recursion.
fn build_recursive_factorial_module() -> TerminalModule {
    let entry_id = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(entry_id);

    let n = val_decl(1, i64_ty());
    let one = val_decl(2, i64_ty());
    let cond = val_decl(3, ScalarType::Boolean);
    let one_ret = val_decl(4, i64_ty());
    let n_minus_1 = val_decl(5, i64_ty());
    let rec = val_decl(6, i64_ty());
    let prod = val_decl(7, i64_ty());

    let fact_machine = TerminalMachine {
        id: entry_id,
        attachment: None,
        structural_places: Vec::new(),
        call_formations: Vec::new(),
        block_entry_claims: Vec::new(),
        loan_completions: Vec::new(),
        entry: BlockId::new(1).unwrap(),
        blocks: vec![
            Block {
                assembly_exit: None,
                id: BlockId::new(1).unwrap(),
                parameters: vec![n],
                erased_scalar_formals: Vec::new(),
                erased_proof_formals: Vec::new(),
                structural_parameters: Vec::new(),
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
                        cond,
                        OperationKind::IntegerLessOrEqual {
                            left: n.id,
                            right: one.id,
                        },
                    ),
                ],
                terminator: Terminator::Conditional {
                    condition: cond.id,
                    when_true: empty_successor(1, 2),
                    when_false: empty_successor(2, 3),
                },
            },
            Block {
                assembly_exit: None,
                id: BlockId::new(2).unwrap(),
                parameters: Vec::new(),
                erased_scalar_formals: Vec::new(),
                erased_proof_formals: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![op(
                    3,
                    one_ret,
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Signed(1),
                    },
                )],
                terminator: Terminator::Return {
                    edge: EdgeId::new(3).unwrap(),
                    value: one_ret.id,
                    cleanup_actions: Vec::new(),
                },
            },
            Block {
                assembly_exit: None,
                id: BlockId::new(3).unwrap(),
                parameters: Vec::new(),
                erased_scalar_formals: Vec::new(),
                erased_proof_formals: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![
                    op(
                        4,
                        n_minus_1,
                        OperationKind::TrappingInteger {
                            operation: TrappingIntegerOperation::Subtract {
                                left: n.id,
                                right: one.id,
                            },
                        },
                    ),
                    op(
                        5,
                        rec,
                        OperationKind::Call {
                            callee: entry_id,
                            arguments: vec![n_minus_1.id],
                            erased_arguments: Vec::new(),
                            erased_proof_arguments: Vec::new(),
                            requirement_obligations: Vec::new(),
                            crash_continuations: Vec::new(),
                        },
                    ),
                    op(
                        6,
                        prod,
                        OperationKind::TrappingInteger {
                            operation: TrappingIntegerOperation::Multiply {
                                left: n.id,
                                right: rec.id,
                            },
                        },
                    ),
                ],
                terminator: Terminator::Return {
                    edge: EdgeId::new(4).unwrap(),
                    value: prod.id,
                    cleanup_actions: Vec::new(),
                },
            },
        ],
        ranked_scc: None,
        content_identity_reshuffles: Vec::new(),
        content_partition_compositions: Vec::new(),
        contract: MachineContract {
            selected_application: None,
            declaration: None,
            parameters: vec![n],
            parameter_order: vec![BoundaryParameterKind::Scalar],
            structural_parameters: Vec::new(),
            entry_claims: Vec::new(),
            content_entry_claims: Vec::new(),
            result: TerminalMachineResult::Scalar(val_decl(0x100, i64_ty())),
            declared_service_reach: None,
            closed_reach_application: None,
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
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
            name: "fact".to_owned(),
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
    let metadata =
        PublishedEntryMetadata::new(provenance, false, Vec::new(), Ok(Vec::new()), Vec::new());

    let artifact = CanonicalTerminalArtifact::from_parts(module, record, None)
        .unwrap()
        .with_publication(Arc::new(metadata), None)
        .unwrap();
    let identity = artifact.manifest().identity();
    let trust = HostProducerTrust::accept("wasm driver branch integration test");
    let program = authorize_terminal_artifact(Arc::new(artifact), Some(&trust)).unwrap();

    let profile = TargetProfile::Wasm32Freestanding;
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
            .contains(&"fact".to_owned())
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
    let metadata =
        PublishedEntryMetadata::new(provenance, false, Vec::new(), Ok(Vec::new()), Vec::new());

    let artifact = CanonicalTerminalArtifact::from_parts(module, record, None)
        .unwrap()
        .with_publication(Arc::new(metadata), None)
        .unwrap();
    let identity = artifact.manifest().identity();
    let trust = HostProducerTrust::accept("wasm32_wasi_p2 driver branch integration test");
    let program = authorize_terminal_artifact(Arc::new(artifact), Some(&trust)).unwrap();

    let profile = TargetProfile::Wasm32WasiP2;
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

#[test]
fn wasm64_byte_run_initialize_zeroed_bytes_slice_and_retire_roundtrip() {
    use language_core::sealed_intrinsics::{ByteRunOperation, RunSliceOperation};
    use semantic_vocabulary::{
        BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind, ObligationId, PlaceId,
        StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        BindingRelevance, BoundaryDeclarationRole, BoundaryMachineDeclaration,
        BoundaryMachineResult, BoundaryStructuralResultDeclaration, ByteSequenceCarrier,
        CheckedBoundaryCallable, CheckedBoundaryExecution, CheckedMachineDeclaration,
        NominalDeclarationIdentity, RecordFieldInitializer, RecordFieldValue, StructuralAccess,
        StructuralArgument, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralOperationResult, StructuralParameterDeclaration,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex, TerminalIdentityTableBuilder,
    };

    let entry_id = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(entry_id);
    let mut ids = TerminalIdentityTableBuilder::default();
    let extent_name = ids.intern("toolchain::Extent");
    let run_name = ids.intern("toolchain::Run");
    let view_name = ids.intern("ByteView");
    let base_name = ids.intern("base");
    let length_name = ids.intern("length");
    let storage_name = ids.intern("storage");
    let count_name = ids.intern("count");
    let grow_name = ids.intern("WasmMemory::grow_pages");
    let init_name = ids.intern("Run::initialize_zeroed_bytes");
    let slice_name = ids.intern("Run::as_slice");
    let retire_name = ids.intern("Run::retire_byte_run");
    let callable_text = ids.intern("check_byte_run");
    let placeholder = ids.intern("placeholder");

    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u8_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let addr64_ty = ScalarType::Integer(IntegerType::address(64).unwrap());

    let extent_ty_id = StructuralTypeId::new(1).unwrap();
    let run_ty_id = StructuralTypeId::new(2).unwrap();
    let view_ty_id = StructuralTypeId::new(3).unwrap();
    let make_type = |id, identity, multiplicity, shape| StructuralTypeDeclaration {
        requires: Vec::new(),
        quotient_carrier: None,
        id,
        identity,
        declaration_identity: identity,
        owns_linear_claim: false,
        multiplicity,
        no_code_affine_cleanup: multiplicity == StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
    };
    let field = |id, identity, field_type| StructuralFieldDeclaration {
        id: StructuralFieldId::new(id).unwrap(),
        identity,
        declaration_identity: identity,
        relevance: BindingRelevance::Relevant,
        storage: None,
        field_type,
        inline_carrier: None,
    };
    module.types.structural_types = vec![
        make_type(
            extent_ty_id,
            extent_name,
            StructuralMultiplicity::Linear,
            StructuralTypeShape::Record {
                fields: vec![
                    field(1, base_name, StructuralFieldType::Scalar(addr64_ty)),
                    field(2, length_name, StructuralFieldType::Scalar(u64_ty)),
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        make_type(
            run_ty_id,
            run_name,
            StructuralMultiplicity::Linear,
            StructuralTypeShape::Record {
                fields: vec![
                    field(
                        1,
                        storage_name,
                        StructuralFieldType::Structural(extent_ty_id),
                    ),
                    field(2, count_name, StructuralFieldType::Scalar(u64_ty)),
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        make_type(
            view_ty_id,
            view_name,
            StructuralMultiplicity::Unrestricted,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None }),
        ),
    ];

    let make_boundary = |id: u64,
                         identity: TerminalIdentityIndex,
                         execution: CheckedBoundaryExecution,
                         parameter_order: Vec<BoundaryParameterKind>,
                         scalar_parameters: Vec<ScalarType>,
                         structural_parameters: Vec<StructuralParameterDeclaration>,
                         result: BoundaryMachineResult| {
        BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(id).unwrap(),
            declaration: Some(CheckedBoundaryCallable {
                service_declaration: [0u8; 32],
                source: CheckedMachineDeclaration {
                    crypto_round: None,
                    machine: NominalDeclarationIdentity::new(identity),
                    state: NominalDeclarationIdentity::new(TerminalIdentityIndex::ABSENT),
                    semantic_declaration: identity,
                    parameter_types: Vec::new(),
                    callable: placeholder,
                    result_type: placeholder,
                    contract: [1u8; 32],
                    published_may_suspend: false,
                    published_may_block: false,
                    specialization: None,
                },
                execution,
                method_arguments: Vec::new(),
            }),
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Machine,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            identity,
            owner: NominalDeclarationIdentity::new(TerminalIdentityIndex::ABSENT),
            attachment: None,
            parameter_order,
            scalar_parameters,
            crash_routes: Vec::new(),
            structural_parameters,
            result,
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        }
    };
    let struct_param = |structural_type, multiplicity, access| StructuralParameterDeclaration {
        place: PlaceId::new(1).unwrap(),
        position: 0,
        structural_type,
        multiplicity,
        access,
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
        additional_input_qualifications: Vec::new(),
    };
    let struct_boundary_result = |structural_type, multiplicity| {
        BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
            structural_type,
            multiplicity,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        })
    };

    let init_boundary = BoundaryMachineId::new(1).unwrap();
    let slice_boundary = BoundaryMachineId::new(2).unwrap();
    let retire_boundary = BoundaryMachineId::new(3).unwrap();
    let mut slice_decl = make_boundary(
        2,
        slice_name,
        CheckedBoundaryExecution::RunSlice(RunSliceOperation::Shared),
        vec![BoundaryParameterKind::Structural],
        Vec::new(),
        vec![struct_param(
            run_ty_id,
            StructuralMultiplicity::Linear,
            StructuralAccess::SharedBorrow,
        )],
        struct_boundary_result(view_ty_id, StructuralMultiplicity::Unrestricted),
    );
    slice_decl.result_reference_regions = vec![terminal_psi::TerminalDynamicReferenceRegion {
        path: Vec::new(),
        origin: terminal_psi::TerminalDynamicReferenceOrigin::Parameter { argument_index: 0 },
        source_path: Vec::new(),
        access: StructuralAccess::SharedBorrow,
    }];
    module.interfaces.boundary_machines = vec![
        make_boundary(
            1,
            init_name,
            CheckedBoundaryExecution::ByteRun(ByteRunOperation::InitializeZeroedBytes),
            vec![BoundaryParameterKind::Structural],
            Vec::new(),
            vec![struct_param(
                extent_ty_id,
                StructuralMultiplicity::Linear,
                StructuralAccess::Owned,
            )],
            struct_boundary_result(run_ty_id, StructuralMultiplicity::Linear),
        ),
        slice_decl,
        make_boundary(
            3,
            retire_name,
            CheckedBoundaryExecution::ByteRun(ByteRunOperation::RetireByteRun),
            vec![BoundaryParameterKind::Structural],
            Vec::new(),
            vec![struct_param(
                run_ty_id,
                StructuralMultiplicity::Linear,
                StructuralAccess::Owned,
            )],
            struct_boundary_result(extent_ty_id, StructuralMultiplicity::Linear),
        ),
    ];

    let struct_result = |place_id, structural_type, multiplicity| {
        OperationResult::Structural(Box::new(StructuralOperationResult {
            place: PlaceId::new(place_id).unwrap(),
            structural_type,
            multiplicity,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
            claims: Vec::new(),
        }))
    };

    let _ = grow_name;
    let base_addr = val_decl(6, addr64_ty);
    let len_32 = val_decl(7, u64_ty);
    let zero_idx = val_decl(8, u64_ty);
    let view_len = val_decl(9, u64_ty);
    let first_byte = val_decl(10, u8_ty);
    let first_byte_u64 = val_decl(11, u64_ty);
    let sum_u64 = val_decl(12, u64_ty);

    let extent_place = PlaceId::new(1).unwrap();
    let run_place = PlaceId::new(2).unwrap();
    let view_place = PlaceId::new(3).unwrap();

    let entry_machine = TerminalMachine {
        id: entry_id,
        attachment: None,
        structural_places: vec![
            terminal_psi::StructuralPlaceDeclaration {
                id: extent_place,
                kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(8).unwrap(),
                    structural_type: extent_ty_id,
                },
            },
            terminal_psi::StructuralPlaceDeclaration {
                id: run_place,
                kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(9).unwrap(),
                    structural_type: run_ty_id,
                },
            },
            terminal_psi::StructuralPlaceDeclaration {
                id: view_place,
                kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(10).unwrap(),
                    structural_type: view_ty_id,
                },
            },
            terminal_psi::StructuralPlaceDeclaration {
                id: PlaceId::new(4).unwrap(),
                kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(15).unwrap(),
                    structural_type: extent_ty_id,
                },
            },
        ],
        call_formations: Vec::new(),
        block_entry_claims: Vec::new(),
        loan_completions: Vec::new(),
        entry: BlockId::new(1).unwrap(),
        blocks: vec![Block {
            assembly_exit: None,
            id: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            structural_parameters: Vec::new(),
            operations: vec![
                op(
                    6,
                    base_addr,
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(8192),
                    },
                ),
                op(
                    7,
                    len_32,
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(32),
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(8).unwrap(),
                    struct_result(1, extent_ty_id, StructuralMultiplicity::Linear),
                    OperationKind::EstablishRecord {
                        fields: vec![
                            RecordFieldInitializer {
                                field: StructuralFieldId::new(1).unwrap(),
                                value: RecordFieldValue::Scalar {
                                    value: base_addr.id,
                                    range_obligation: None,
                                },
                            },
                            RecordFieldInitializer {
                                field: StructuralFieldId::new(2).unwrap(),
                                value: RecordFieldValue::Scalar {
                                    value: len_32.id,
                                    range_obligation: None,
                                },
                            },
                        ],
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(9).unwrap(),
                    struct_result(2, run_ty_id, StructuralMultiplicity::Linear),
                    OperationKind::BoundaryCall {
                        boundary: init_boundary,
                        arguments: Vec::new(),
                        structural_arguments: vec![StructuralArgument::whole(
                            extent_place,
                            StructuralAccess::Owned,
                        )],
                        completion_receipts: Vec::new(),
                        requirement_obligations: Vec::new(),
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(10).unwrap(),
                    struct_result(3, view_ty_id, StructuralMultiplicity::Unrestricted),
                    OperationKind::BoundaryCall {
                        boundary: slice_boundary,
                        arguments: Vec::new(),
                        structural_arguments: vec![StructuralArgument::whole(
                            run_place,
                            StructuralAccess::SharedBorrow,
                        )],
                        completion_receipts: Vec::new(),
                        requirement_obligations: Vec::new(),
                    },
                ),
                op(
                    11,
                    view_len,
                    OperationKind::ByteSequenceLength {
                        source: StructuralArgument::whole(
                            view_place,
                            StructuralAccess::SharedBorrow,
                        ),
                    },
                ),
                op(
                    12,
                    zero_idx,
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(0),
                    },
                ),
                op(
                    13,
                    first_byte,
                    OperationKind::ByteSequenceRead {
                        source: StructuralArgument::whole(
                            view_place,
                            StructuralAccess::SharedBorrow,
                        ),
                        index: zero_idx.id,
                        length: view_len.id,
                        obligation: ObligationId::new(1).unwrap(),
                    },
                ),
                op(
                    14,
                    first_byte_u64,
                    OperationKind::IntegerWiden {
                        operand: first_byte.id,
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(15).unwrap(),
                    struct_result(4, extent_ty_id, StructuralMultiplicity::Linear),
                    OperationKind::BoundaryCall {
                        boundary: retire_boundary,
                        arguments: Vec::new(),
                        structural_arguments: vec![StructuralArgument::whole(
                            run_place,
                            StructuralAccess::Owned,
                        )],
                        completion_receipts: Vec::new(),
                        requirement_obligations: Vec::new(),
                    },
                ),
                op(
                    16,
                    sum_u64,
                    OperationKind::TrappingInteger {
                        operation: TrappingIntegerOperation::Add {
                            left: view_len.id,
                            right: first_byte_u64.id,
                        },
                    },
                ),
            ],
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: sum_u64.id,
                cleanup_actions: Vec::new(),
            },
        }],
        ranked_scc: None,
        content_identity_reshuffles: Vec::new(),
        content_partition_compositions: Vec::new(),
        contract: MachineContract {
            selected_application: None,
            declaration: None,
            parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            entry_claims: Vec::new(),
            content_entry_claims: Vec::new(),
            result: TerminalMachineResult::Scalar(val_decl(0x100, u64_ty)),
            declared_service_reach: None,
            closed_reach_application: None,
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
    };

    let decl_id = ProofDeclarationId(0);
    module.identities = ids.build();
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
            name: "check_byte_run".to_owned(),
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
    module.machines = vec![entry_machine];

    let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let mut provenance = TerminalMachineProvenance::default();
    provenance.name(entry_id, "check_byte_run".to_owned(), None);
    let metadata =
        PublishedEntryMetadata::new(provenance, false, Vec::new(), Ok(Vec::new()), Vec::new());
    let artifact = CanonicalTerminalArtifact::from_parts(module, record, None)
        .unwrap()
        .with_publication(Arc::new(metadata), None)
        .unwrap();
    let identity = artifact.manifest().identity();
    let trust = HostProducerTrust::accept("wasm64 byte run test");
    let program = authorize_terminal_artifact(Arc::new(artifact), Some(&trust)).unwrap();

    let profile = TargetProfile::Wasm64Wasi;
    let settings = Default::default();
    let application = NativeApplicationMetadata {
        name: Some("byte_run_wasm64".to_owned()),
        foreign_shared_library: Some(ForeignSharedLibraryRequest {
            library_name: b"byte_run_wasm64".to_vec(),
            file_name: "byte_run_wasm64.wasm".to_owned(),
            exports: vec![ForeignSharedLibraryExportRequest {
                declaration_path: "check_byte_run".to_owned(),
                target: ForeignSharedLibraryExportTarget::Function { machine_id: 1 },
                export_name: b"check_byte_run".to_vec(),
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
        .expect("prepare_saved_program for wasm64_wasi byte run")
        .emit(&[], &Default::default())
        .expect("emit wasm64_wasi byte run module");
    let (requested, _) = emission.image.parts();
    let RequestedNativeArtifact::Wasm(wasm_artifact) = requested else {
        panic!("expected Wasm artifact");
    };
    assert!(wasm_artifact.is_memory64());
    validate_wasm_binary(
        wasm_artifact.wasm_bytes(),
        &ValidationContract {
            expect_memory64: true,
            expected_imports: Vec::new(),
        },
    )
    .expect("validate wasm64 byte-run binary");

    let Some(wasmtime_path) = wasmtime::discover_wasmtime() else {
        return;
    };
    let tmp = TempDirGuard::new("wasm64_byte_run");
    let wasm_path = tmp.path().join("byte_run_wasm64.wasm");
    std::fs::write(&wasm_path, wasm_artifact.wasm_bytes()).unwrap();
    let run_out = Command::new(&wasmtime_path)
        .arg("run")
        .arg("-W")
        .arg("memory64")
        .arg("--invoke")
        .arg("check_byte_run")
        .arg(&wasm_path)
        .output()
        .expect("run wasmtime check_byte_run");
    assert!(
        run_out.status.success(),
        "wasmtime check_byte_run failed: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    assert_eq!(stdout.trim(), "32", "expected 32, got {stdout:?}");
}
