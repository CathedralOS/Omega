//! Native backend data-oblivious public-twin integration test (`#30774`).
//!
//! Verifies that public instantiations (`ScalarSecrecy::Public`) keep full normal
//! optimization freedom and compile cleanly across x86-64, AArch64, and Wasm32.

use std::sync::Arc;

use native_compiler::{SavedProgramTarget, TargetProviderInstallation};
use optimization_core::OptimizationSelections;
use psi_authorization::{HostProducerTrust, authorize_terminal_artifact};
use psi_publication_records::{ExportedMachine, PublishedEntryMetadata, TerminalMachineProvenance};
use semantic_vocabulary::compiler_evaluation::{
    CompilerEvaluationDeclaration, CompilerEvaluationEffects, DeclarationCustody,
};
use semantic_vocabulary::{
    BlockId, ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, OperationId,
    ScalarSecrecy, ScalarType, ValueId,
};
use target::{
    ForeignSharedLibraryExportRequest, ForeignSharedLibraryExportTarget,
    ForeignSharedLibraryRequest, NativeApplicationMetadata, TargetProfile,
};
use terminal_codec::CanonicalTerminalArtifact;
use terminal_psi::{
    Block, BoundaryParameterKind, MachineContract, Operation, OperationKind, OperationResult,
    ProofCallableAssociation, ProofCallableHeader, ProofDeclarationId, TargetMachineCallable,
    TerminalMachine, TerminalMachineResult, TerminalModule, Terminator, ValueDeclaration,
};

fn u64_ty() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
}

fn val_decl(id: u64, scalar_type: ScalarType, secrecy: ScalarSecrecy) -> ValueDeclaration {
    ValueDeclaration {
        id: ValueId::new(id).unwrap(),
        scalar_type,
        qualifications: Default::default(),
        secrecy,
    }
}

fn op(id: u64, result: ValueDeclaration, kind: OperationKind) -> Operation {
    Operation::unsuspended(
        OperationId::new(id).unwrap(),
        OperationResult::Scalar(result),
        kind,
    )
}

fn build_public_add_module() -> TerminalModule {
    let entry_id = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(entry_id);

    let left = val_decl(1, u64_ty(), ScalarSecrecy::Public);
    let right = val_decl(2, u64_ty(), ScalarSecrecy::Public);
    let one = val_decl(3, u64_ty(), ScalarSecrecy::Public);
    let sum = val_decl(4, u64_ty(), ScalarSecrecy::Public);

    let machine = TerminalMachine {
        id: entry_id,
        attachment: None,
        structural_places: Default::default(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        entry: BlockId::new(1).unwrap(),
        blocks: vec![Block {
            assembly_exit: None,
            id: BlockId::new(1).unwrap(),
            parameters: vec![left, right].into(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![
                op(
                    1,
                    one,
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(1),
                    },
                ),
                op(
                    2,
                    sum,
                    OperationKind::WrappingIntegerAdd {
                        left: left.id,
                        right: one.id,
                    },
                ),
            ]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: sum.id,
                cleanup_actions: Vec::new().into(),
            },
        }]
        .into(),
        ranked_scc: None,
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        contract: MachineContract {
            parameter_order: vec![BoundaryParameterKind::Scalar, BoundaryParameterKind::Scalar],
            parameters: vec![left, right],
            result: TerminalMachineResult::Scalar(val_decl(0x100, u64_ty(), ScalarSecrecy::Public)),
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
    };

    let decl_id = ProofDeclarationId(0);
    let mut id_builder = terminal_psi::TerminalIdentityTableBuilder::default();
    let callable_text = id_builder.intern("add_public");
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
            name: "add_public".into(),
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
    module.machines = vec![machine];
    module
}

#[test]
fn public_twin_compiles_freely_on_x86_64_aarch64_and_wasm32() {
    let default_opts = OptimizationSelections::default_enabled();
    for profile in [
        TargetProfile::LinuxX64,
        TargetProfile::LinuxArm64,
        TargetProfile::Wasm32Freestanding,
    ] {
        let module = build_public_add_module();
        let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
        let mut provenance = TerminalMachineProvenance::default();
        provenance.name(MachineId::new(1).unwrap(), "add_public".to_owned(), None);
        let metadata =
            PublishedEntryMetadata::new(provenance, false, Vec::new(), Ok(Vec::new()), Vec::new())
                .with_exported_machines(vec![ExportedMachine {
                    target: profile.target_name().into(),
                    declaration_path: "add_public".into(),
                    machine: MachineId::new(1).unwrap(),
                }]);

        let artifact = CanonicalTerminalArtifact::from_parts(module, record, None)
            .unwrap()
            .with_publication(Arc::new(metadata), None)
            .unwrap();
        let identity = artifact.manifest().identity();
        let trust = HostProducerTrust::accept("secret data-oblivious backend test");
        let program = authorize_terminal_artifact(Arc::new(artifact), Some(&trust)).unwrap();

        let file_ext = if matches!(profile, TargetProfile::Wasm32Freestanding) {
            "wasm"
        } else {
            "so"
        };
        let application = NativeApplicationMetadata {
            name: Some("public_mod".to_owned()),
            foreign_shared_library: Some(ForeignSharedLibraryRequest {
                library_name: b"public_mod".to_vec(),
                file_name: format!("libpublic_mod.{file_ext}"),
                exports: vec![ForeignSharedLibraryExportRequest {
                    declaration_path: "add_public".to_owned(),
                    target: ForeignSharedLibraryExportTarget::Function { machine_id: 1 },
                    export_name: b"add_public".to_vec(),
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
            optimizations: &default_opts,
            behavior_exclusions: &[],
            x86_features: target::X86FeatureSet::EMPTY,
            x86_scalar_fma_provider: None,
        };

        let result = native_compiler::prepare_saved_program(program, target)
            .map_err(|err| format!("{err:?}"))
            .and_then(|prepared| {
                prepared
                    .emit(&[], &Default::default())
                    .map_err(|err| format!("{err:?}"))
            });
        assert!(
            result.is_ok(),
            "expected public twin to compile cleanly on {profile:?}, got: {:?}",
            result.err()
        );
    }
}

fn build_secret_select_module() -> TerminalModule {
    let entry_id = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(entry_id);

    let left = val_decl(1, u64_ty(), ScalarSecrecy::Secret);
    let right = val_decl(2, u64_ty(), ScalarSecrecy::Secret);
    let one = val_decl(3, u64_ty(), ScalarSecrecy::Public);
    let one_secret = val_decl(4, u64_ty(), ScalarSecrecy::Secret);
    let eq_flag = val_decl(5, ScalarType::UnsizedBoolean, ScalarSecrecy::Secret);
    let sum = val_decl(6, u64_ty(), ScalarSecrecy::Secret);
    let chosen = val_decl(7, u64_ty(), ScalarSecrecy::Secret);

    let machine = TerminalMachine {
        id: entry_id,
        attachment: None,
        structural_places: Default::default(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        entry: BlockId::new(1).unwrap(),
        blocks: vec![Block {
            assembly_exit: None,
            id: BlockId::new(1).unwrap(),
            parameters: Vec::new().into(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![
                op(
                    1,
                    one,
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(1),
                    },
                ),
                op(
                    2,
                    one_secret,
                    OperationKind::ScalarClassify { value: one.id },
                ),
                op(
                    3,
                    eq_flag,
                    OperationKind::IntegerEqual {
                        left: left.id,
                        right: right.id,
                    },
                ),
                op(
                    4,
                    sum,
                    OperationKind::WrappingIntegerAdd {
                        left: left.id,
                        right: one_secret.id,
                    },
                ),
                op(
                    5,
                    chosen,
                    OperationKind::ScalarSelect {
                        condition: eq_flag.id,
                        when_true: sum.id,
                        when_false: right.id,
                    },
                ),
            ]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: chosen.id,
                cleanup_actions: Vec::new().into(),
            },
        }]
        .into(),
        ranked_scc: None,
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        contract: MachineContract {
            parameter_order: vec![BoundaryParameterKind::Scalar, BoundaryParameterKind::Scalar],
            parameters: vec![left, right],
            result: TerminalMachineResult::Scalar(val_decl(0x100, u64_ty(), ScalarSecrecy::Secret)),
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
    };

    let decl_id = ProofDeclarationId(1);
    let mut id_builder = terminal_psi::TerminalIdentityTableBuilder::default();
    let callable_text = id_builder.intern("select_secret");
    module.identities = id_builder.build();
    let scope = &mut module.scalars.scalar_applications.proof_scope;
    scope
        .declarations
        .insert(terminal_psi::ProofScopeDeclaration::Nominal(callable_text));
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
            name: "select_secret".into(),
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
    module.machines = vec![machine];
    module
}

#[test]
fn format_341_reopened_secret_twin_compiles_on_x86_64_and_aarch64_and_refuses_wasm32() {
    use native_compiler::stage_validators::{StageValidationResult, StageValidatorRequest};

    let all_validators = StageValidatorRequest::from_exact_names([], true).unwrap();
    for (opt_label, opts) in [
        ("default_enabled", OptimizationSelections::default_enabled()),
        ("none", OptimizationSelections::new([]).unwrap()),
    ] {
        for (profile, expect_ok) in [
            (TargetProfile::LinuxX64, true),
            (TargetProfile::LinuxArm64, true),
            (TargetProfile::MacosArm64, true),
            (TargetProfile::Wasm32Freestanding, false),
            (TargetProfile::Wasm64Freestanding, false),
            (TargetProfile::LinuxRiscv64, false),
        ] {
            let module = build_secret_select_module();
            let record =
                terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
            let mut provenance = TerminalMachineProvenance::default();
            provenance.name(MachineId::new(1).unwrap(), "select_secret".to_owned(), None);
            let metadata = PublishedEntryMetadata::new(
                provenance,
                false,
                Vec::new(),
                Ok(Vec::new()),
                Vec::new(),
            )
            .with_exported_machines(vec![ExportedMachine {
                target: profile.target_name().into(),
                declaration_path: "select_secret".into(),
                machine: MachineId::new(1).unwrap(),
            }]);

            let encoded = CanonicalTerminalArtifact::from_parts(module, record, None)
                .unwrap()
                .with_publication(Arc::new(metadata), None)
                .unwrap()
                .to_bytes();
            // Round-trip through Format 341 bytes without source before native lowering.
            let reopened = CanonicalTerminalArtifact::from_bytes(&encoded)
                .expect("Format 341 secret artifact must reopen cleanly without source");
            assert_eq!(reopened.to_bytes(), encoded);
            let decoded_module = reopened.semantic_module().clone();
            let decoded_record =
                terminal_codec::build_identity_optimization_execution_record(&decoded_module)
                    .unwrap();
            let artifact =
                CanonicalTerminalArtifact::from_parts(decoded_module, decoded_record, None)
                    .unwrap()
                    .with_publication(reopened.publication_metadata().unwrap().clone(), None)
                    .unwrap();

            let identity = artifact.manifest().identity();
            let trust = HostProducerTrust::accept("format 341 secret backend test");
            let program = authorize_terminal_artifact(Arc::new(artifact), Some(&trust)).unwrap();

            let file_ext = match profile {
                TargetProfile::Wasm32Freestanding | TargetProfile::Wasm64Freestanding => "wasm",
                TargetProfile::MacosArm64 => "dylib",
                _ => "so",
            };
            let application = NativeApplicationMetadata {
                name: Some("secret_mod".to_owned()),
                foreign_shared_library: Some(ForeignSharedLibraryRequest {
                    library_name: b"secret_mod".to_vec(),
                    file_name: format!("libsecret_mod.{file_ext}"),
                    exports: vec![ForeignSharedLibraryExportRequest {
                        declaration_path: "select_secret".to_owned(),
                        target: ForeignSharedLibraryExportTarget::Function { machine_id: 1 },
                        export_name: b"select_secret".to_vec(),
                        ordinal: None,
                        section: Vec::new(),
                    }],
                }),
                ..Default::default()
            };

            let target = SavedProgramTarget {
                profile,
                installation: TargetProviderInstallation::new(
                    identity,
                    profile,
                    Default::default(),
                ),
                requested_boundaries: Vec::new(),
                application,
                optimizations: &opts,
                behavior_exclusions: &[],
                x86_features: target::X86FeatureSet::EMPTY,
                x86_scalar_fma_provider: None,
            };

            let result = native_compiler::prepare_saved_program(program, target)
                .map_err(|err| format!("{err:?}"))
                .and_then(|prepared| {
                    prepared
                        .emit(&[], &all_validators)
                        .map_err(|err| format!("{err:?}"))
                });
            if expect_ok {
                let emission = result.unwrap_or_else(|err| {
                    panic!(
                        "expected reopened Format 341 secret twin to compile cleanly on {profile:?} ({opt_label}), got: {err}"
                    )
                });
                assert!(
                    emission
                        .validations
                        .iter()
                        .all(|row| row.result == StageValidationResult::Passed),
                    "expected all stage validators to pass on {profile:?} ({opt_label}), got: {:?}",
                    emission.validations
                );
            } else {
                assert!(
                    result.is_err(),
                    "expected reopened Format 341 secret twin to fail closed on {profile:?} ({opt_label})"
                );
            }
        }
    }
}
