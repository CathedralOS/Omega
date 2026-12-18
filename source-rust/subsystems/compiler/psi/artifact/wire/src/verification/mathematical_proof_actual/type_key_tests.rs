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
