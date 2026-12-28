// Unit tests separating `theorem_implication_key` from `mathematical_carrier_key`, checking assumption-grant enforcement and forwarded theorem slots.

use super::*;
use mathematical_kernel::{Declaration, Level, Sort, Term};

fn constant(arena: &mut TermArena, declaration: u32) -> mathematical_kernel::TermHandle {
    arena.insert(Term::Constant {
        declaration,
        levels: Vec::new(),
    })
}

#[test]
fn theorem_type_identity_and_assumption_grants_use_their_own_signatures() {
    let mut arena = TermArena::new();
    let strict = arena.insert(Term::Sort(Sort::Strict(Level::Constant(0))));
    let proposition = constant(&mut arena, 0);
    let required = MathematicalProofEvidence::with_signature(
        vec![Declaration::assumption(0, strict)],
        Vec::new(),
        proposition,
        proposition,
    );
    let key = theorem_implication_key(&arena, &required).unwrap();
    let witness = constant(&mut arena, 1);
    let supplied = MathematicalProofEvidence::with_signature(
        vec![
            Declaration::assumption(0, strict),
            Declaration::assumption(0, proposition),
        ],
        Vec::new(),
        witness,
        proposition,
    );
    assert_eq!(theorem_implication_key(&arena, &supplied).unwrap(), key);
    let authorized_key = mathematical_carrier_key(&arena, &supplied).unwrap();
    assert_ne!(authorized_key, key);
    let actual = ProofTerm::Mathematical {
        type_identity: "required-P".into(),
        proof_evidence: encode_mathematical_proof_evidence(&arena, &supplied).unwrap(),
    };
    let declared = terminal_psi::TerminalMathematicalCarrier {
        type_identity: terminal_psi::TerminalIdentityIndex(1),
        carrier_key: key.clone(),
    };
    let source_carrier = theorem_grant_carrier(&actual, "required-P", &declared).unwrap();
    assert_eq!(source_carrier.carrier_key, authorized_key);
    let trusted_grants = [0, 1];
    verify_mathematical_proof_actual(
        &actual,
        "required-P",
        &authorized_key,
        &trusted_grants,
        &mut Budget::default(),
    )
    .unwrap();
    let mut different_signature = supplied.clone();
    different_signature.signature[1] = Declaration::assumption(0, strict);
    let different_key = mathematical_carrier_key(&arena, &different_signature).unwrap();
    assert_eq!(
        theorem_implication_key(&arena, &different_signature).unwrap(),
        key
    );
    assert!(matches!(
        verify_mathematical_proof_actual(
            &actual,
            "required-P",
            &different_key,
            &trusted_grants,
            &mut Budget::default(),
        ),
        Err(MathematicalProofActualError::KernelCarrierMismatch)
    ));
    assert!(matches!(
        verify_mathematical_proof_actual(
            &actual, "required-P", &authorized_key, &[0], &mut Budget::default(),
        ),
        Err(MathematicalProofActualError::UngrantedAssumptions(missing)) if missing == vec![1]
    ));
}

#[test]
fn forwarded_theorem_uses_the_source_calls_exact_proof_dependency() {
    use terminal_psi::{ErasedProofFormal, ProofFormalSource, TerminalIdentityIndex};
    let source = [2, 4].map(|header_position| ErasedProofFormal {
        source: ProofFormalSource::GenericParameter(header_position),
        type_identity: TerminalIdentityIndex(1),
    });
    let first = ProofTerm::InvocationFormal { position: 0 };
    let second = ProofTerm::InvocationFormal { position: 1 };
    let block = ProofTerm::Formal { position: 0 };
    let named = ProofTerm::Mathematical {
        type_identity: "same-implication".into(),
        proof_evidence: vec![],
    };
    let check = |received: &ProofTerm, trusted: &ProofTerm| {
        forwarded_proof_formal(&source[0], received, trusted, &source, &source)
    };
    assert_eq!(check(&first, &first).unwrap(), &source[0]);
    assert_eq!(check(&second, &second).unwrap(), &source[1]);
    for (received, trusted) in [(&first, &second), (&first, &named), (&block, &first)] {
        assert!(matches!(
            check(received, trusted),
            Err(MathematicalProofActualError::SourceCarrierMismatch)
        ));
    }
}

#[test]
fn distinct_opaque_declarations_keep_their_original_positions() {
    let mut arena = TermArena::new();
    let strict = arena.insert(Term::Sort(Sort::Strict(Level::Constant(0))));
    let left = constant(&mut arena, 0);
    let right = constant(&mut arena, 1);
    let signature = vec![
        Declaration::assumption(0, strict),
        Declaration::assumption(0, strict),
    ];
    let carrier =
        |ty| MathematicalProofEvidence::with_signature(signature.clone(), Vec::new(), ty, ty);
    assert_ne!(
        theorem_implication_key(&arena, &carrier(left)).unwrap(),
        theorem_implication_key(&arena, &carrier(right)).unwrap(),
        "unused-prefix removal must never rename P and Q to the same constant"
    );
    let foreign = constant(&mut arena, 2);
    assert!(theorem_implication_key(&arena, &carrier(foreign)).is_err());
}

fn mathematical_carrier_fixture(
    carrier_key: Vec<u8>,
) -> (
    terminal_psi::TerminalModule,
    terminal_psi::TerminalIdentityIndex,
) {
    use semantic_vocabulary::MachineId;
    use terminal_psi::{
        ErasedProofFormal, ProofFormalSource, TerminalIdentityTableBuilder,
        TerminalMathematicalCarrier, TerminalModule,
    };

    let mut ids = TerminalIdentityTableBuilder::default();
    let carrier_id = ids.intern("PropP");
    let machine_one_name = ids.intern("machine_one");
    let machine_two_name = ids.intern("machine_two");
    let state_name = ids.intern("state");
    let declaration_name = ids.intern("decl");

    let mut module = TerminalModule::declarations();
    module.identities = ids.build();
    module
        .types
        .mathematical_carriers
        .push(TerminalMathematicalCarrier {
            type_identity: carrier_id,
            carrier_key,
        });

    let mut callee = crate::semantic_module::entry_tests::unit_machine(MachineId::new(1).unwrap());
    if let Some(declaration) = callee.contract.declaration.as_mut() {
        declaration.semantic_declaration = declaration_name;
        declaration.machine = terminal_psi::NominalDeclarationIdentity::new(machine_one_name);
        declaration.state = terminal_psi::NominalDeclarationIdentity::new(state_name);
    }
    callee
        .contract
        .erased_proof_formals
        .push(ErasedProofFormal {
            type_identity: carrier_id,
            source: ProofFormalSource::GenericParameter(0),
        });

    let mut caller = crate::semantic_module::entry_tests::unit_machine(MachineId::new(2).unwrap());
    if let Some(declaration) = caller.contract.declaration.as_mut() {
        declaration.semantic_declaration = declaration_name;
        declaration.machine = terminal_psi::NominalDeclarationIdentity::new(machine_two_name);
        declaration.state = terminal_psi::NominalDeclarationIdentity::new(state_name);
    }
    caller
        .contract
        .erased_proof_formals
        .push(ErasedProofFormal {
            type_identity: carrier_id,
            source: ProofFormalSource::GenericParameter(0),
        });

    module.machines = vec![callee, caller];
    (module, carrier_id)
}

#[test]
fn verify_module_mathematical_actuals_rejects_unproved_call_structural_case_and_cleanup_edges() {
    use semantic_vocabulary::{
        BlockId, EdgeId, MachineId, OperationId, PlaceId, StructuralCaseId, StructuralTypeId,
    };
    use terminal_psi::{
        Block, ErasedProofFormal, Operation, OperationKind, OperationResult,
        OwnedCleanupInvocation, ProofFormalSource, StructuralAccess, StructuralArgument,
        StructuralCaseSuccessorEdge, TerminalAffineCleanupAction, Terminator,
    };

    let mut arena = TermArena::new();
    let strict = arena.insert(Term::Sort(Sort::Strict(Level::Constant(0))));
    let prop = constant(&mut arena, 0);
    let required = MathematicalProofEvidence::with_signature(
        vec![Declaration::assumption(0, strict)],
        Vec::new(),
        prop,
        prop,
    );
    let key = theorem_implication_key(&arena, &required).unwrap();
    let (base, carrier_id) = mathematical_carrier_fixture(key);

    // Positive baseline: identical uncalled mathematical rosters pass.
    verify_module_mathematical_actuals(&base, &base, |_| Ok(vec![0]), &mut Budget::default())
        .unwrap();

    // Negative 1: CallStructural invoking a callee with mathematical proof formals.
    let mut call_structural = base.clone();
    call_structural.machines[1].blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::CallStructural {
                callee: MachineId::new(1).unwrap(),
                structural_arguments: Vec::new().into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
                selected_evidence: Vec::new().into(),
            },
        ));
    assert!(matches!(
        verify_module_mathematical_actuals(
            &call_structural,
            &call_structural,
            |_| Ok(vec![0]),
            &mut Budget::default(),
        ),
        Err(MathematicalProofActualError::SourceCarrierMismatch)
    ));

    // Negative 2: StructuralCase jumping into a block with mathematical proof formals.
    let mut case_dispatch = base.clone();
    let target_block_id = BlockId::new(2).unwrap();
    case_dispatch.machines[1].blocks[0].terminator = Terminator::StructuralCase {
        source: PlaceId::new(1).unwrap(),
        path: Vec::new(),
        cases: vec![StructuralCaseSuccessorEdge {
            edge: EdgeId::new(2).unwrap(),
            target: target_block_id,
            case: StructuralCaseId::new(1).unwrap(),
            payload_fields: Vec::new(),
            structural_arguments: Vec::new(),
            cleanup_actions: Vec::new().into(),
        }],
    };
    case_dispatch.machines[1].blocks.push(Block {
        assembly_exit: None,
        id: target_block_id,
        parameters: Default::default(),
        erased_scalar_formals: Vec::new().into(),
        erased_proof_formals: vec![ErasedProofFormal {
            type_identity: carrier_id,
            source: ProofFormalSource::GenericParameter(0),
        }]
        .into(),
        structural_parameters: Default::default(),
        operations: Default::default(),
        terminator: Terminator::ReturnUnit {
            edge: EdgeId::new(3).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    });
    assert!(matches!(
        verify_module_mathematical_actuals(
            &case_dispatch,
            &case_dispatch,
            |_| Ok(vec![0]),
            &mut Budget::default(),
        ),
        Err(MathematicalProofActualError::SourceCarrierMismatch)
    ));

    // Negative 3: InvokeOwned cleanup invoking a machine with mathematical proof formals.
    let mut owned_cleanup = base;
    owned_cleanup.machines[1].blocks[0].terminator = Terminator::ReturnUnit {
        edge: EdgeId::new(1).unwrap(),
        cleanup_actions: vec![TerminalAffineCleanupAction::InvokeOwned(
            OwnedCleanupInvocation {
                subject: StructuralArgument::whole(
                    PlaceId::new(1).unwrap(),
                    StructuralAccess::Owned,
                ),
                structural_type: StructuralTypeId::new(1).unwrap(),
                cleanup_machine: MachineId::new(1).unwrap(),
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
            },
        )]
        .into(),
    };
    assert!(matches!(
        verify_module_mathematical_actuals(
            &owned_cleanup,
            &owned_cleanup,
            |_| Ok(vec![0]),
            &mut Budget::default(),
        ),
        Err(MathematicalProofActualError::SourceCarrierMismatch)
    ));
}

#[test]
fn verify_module_mathematical_actuals_rejects_tampered_carrier_key_on_forwarded_and_uncalled_formals()
 {
    use semantic_vocabulary::{MachineId, OperationId};
    use terminal_psi::{Operation, OperationKind, OperationResult};

    let mut arena = TermArena::new();
    let strict = arena.insert(Term::Sort(Sort::Strict(Level::Constant(0))));
    let prop_p = constant(&mut arena, 0);
    let prop_q = constant(&mut arena, 1);
    let signature = vec![
        Declaration::assumption(0, strict),
        Declaration::assumption(0, strict),
    ];
    let key_p = theorem_implication_key(
        &arena,
        &MathematicalProofEvidence::with_signature(signature.clone(), Vec::new(), prop_p, prop_p),
    )
    .unwrap();
    let key_q = theorem_implication_key(
        &arena,
        &MathematicalProofEvidence::with_signature(signature, Vec::new(), prop_q, prop_q),
    )
    .unwrap();
    assert_ne!(key_p, key_q);

    // Uncalled mathematical formal with tampered carrier key in received module must be rejected.
    let (expected_uncalled, _) = mathematical_carrier_fixture(key_p.clone());
    let mut tampered_uncalled = expected_uncalled.clone();
    tampered_uncalled.types.mathematical_carriers[0].carrier_key = key_q.clone();
    assert!(matches!(
        verify_module_mathematical_actuals(
            &tampered_uncalled,
            &expected_uncalled,
            |_| Ok(vec![0]),
            &mut Budget::default(),
        ),
        Err(MathematicalProofActualError::KernelCarrierMismatch)
    ));

    // Forwarded InvocationFormal: valid when carrier keys agree, rejected when received key differs.
    let mut expected_forwarded = expected_uncalled;
    expected_forwarded.machines[1].blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: MachineId::new(1).unwrap(),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: vec![ProofTerm::InvocationFormal { position: 0 }].into(),
                structural_arguments: Vec::new().into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        ));
    verify_module_mathematical_actuals(
        &expected_forwarded,
        &expected_forwarded,
        |_| Ok(vec![0]),
        &mut Budget::default(),
    )
    .unwrap();

    let mut tampered_forwarded = expected_forwarded.clone();
    tampered_forwarded.types.mathematical_carriers[0].carrier_key = key_q;
    assert!(matches!(
        verify_module_mathematical_actuals(
            &tampered_forwarded,
            &expected_forwarded,
            |_| Ok(vec![0]),
            &mut Budget::default(),
        ),
        Err(MathematicalProofActualError::KernelCarrierMismatch)
    ));
}
