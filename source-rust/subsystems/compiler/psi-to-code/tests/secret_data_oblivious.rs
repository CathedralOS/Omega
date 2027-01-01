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
