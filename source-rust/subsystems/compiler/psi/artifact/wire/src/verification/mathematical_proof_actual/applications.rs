// Verifies `ProofTerm::MathematicalApplication` arguments by peeling Pi domains against source and kernel carriers before batch replay.

use mathematical_kernel::{
    Budget, Context, Term, check_signature, infer_sort, weak_head_normalize,
};
use semantic_vocabulary::{MathematicalArgument, ScalarTerm};
use terminal_psi::{
    ErasedProofFormal, TerminalIdentityIndex, TerminalMathematicalCarrier, TerminalModule,
};

use super::{MathematicalProofActualError as Error, mathematical_carrier_key};

fn find_carrier_by_type_identity(
    carriers: &[TerminalMathematicalCarrier],
    sorted: bool,
    type_identity: TerminalIdentityIndex,
) -> Option<&TerminalMathematicalCarrier> {
    if sorted {
        let carrier_index = carriers.partition_point(|row| row.type_identity < type_identity);
        carriers
            .get(carrier_index)
            .filter(|row| row.type_identity == type_identity)
    } else {
        carriers
            .iter()
            .find(|row| row.type_identity == type_identity)
    }
}

pub(crate) fn prepare(
    module: &TerminalModule,
    caller: &[ErasedProofFormal],
    expected: &TerminalModule,
    trusted_caller: &[ErasedProofFormal],
    proof_evidence: &[u8],
    arguments: &[MathematicalArgument],
    expected_result_key: &[u8],
    slot: &super::slots::Slot<'_>,
    trusted_slot: &super::slots::Slot<'_>,
    budget: &mut Budget,
) -> Result<crate::DecodedMathematicalProofEvidence, Error> {
    if arguments.is_empty() {
        return Err(Error::SourceCarrierMismatch);
    }
    let mut decoded =
        crate::decode_mathematical_proof_evidence(proof_evidence).map_err(Error::Wire)?;
    if decoded.proof_evidence.level_arity != 0 || !decoded.proof_evidence.context.is_empty() {
        return Err(Error::OpenContext);
    }
    let expected_carriers = expected.types.mathematical_carriers.as_slice();
    let actual_carriers = module.types.mathematical_carriers.as_slice();
    let expected_carriers_sorted =
        expected_carriers.len() > 8 && expected_carriers.is_sorted_by_key(|row| row.type_identity);
    let actual_carriers_sorted =
        actual_carriers.len() > 8 && actual_carriers.is_sorted_by_key(|row| row.type_identity);
    let signature = check_signature(
        &mut decoded.arena,
        &decoded.proof_evidence.signature,
        budget,
    )
    .map_err(Error::Kernel)?;
    let context = Context::empty().with_signature(signature);
    let original_term = decoded.proof_evidence.term;
    let original_expected = decoded.proof_evidence.expected;
    let mut result = original_expected;
    for argument in arguments {
        let carrier = match argument {
            MathematicalArgument::Formal { position } => {
                let source = caller
                    .get(*position as usize)
                    .ok_or(Error::SourceCarrierMismatch)?;
                let trusted = trusted_caller
                    .get(*position as usize)
                    .ok_or(Error::SourceCarrierMismatch)?;
                let identity = expected
                    .identities
                    .text(trusted.type_identity)
                    .filter(|identity| !identity.is_empty())
                    .ok_or(Error::SourceCarrierMismatch)?;
                if module.identities.text(source.type_identity) != Some(identity) {
                    return Err(Error::SourceCarrierMismatch);
                }
                let carrier = find_carrier_by_type_identity(
                    expected_carriers,
                    expected_carriers_sorted,
                    trusted.type_identity,
                )
                .ok_or(Error::KernelCarrierMismatch)?;
                let actual_carrier = find_carrier_by_type_identity(
                    actual_carriers,
                    actual_carriers_sorted,
                    source.type_identity,
                )
                .ok_or(Error::KernelCarrierMismatch)?;
                if actual_carrier.carrier_key != carrier.carrier_key {
                    return Err(Error::KernelCarrierMismatch);
                }
                carrier
            }
            MathematicalArgument::Scalar {
                type_identity,
                term,
            } => {
                let ScalarTerm::Value { id, scalar_type } = term else {
                    return Err(Error::SourceCarrierMismatch);
                };
                for scope in [slot, trusted_slot] {
                    let mut found = false;
                    for value in scope.owner.parameters.iter().chain(scope.block_parameters) {
                        if value.id == *id {
                            if value.scalar_type != *scalar_type {
                                return Err(Error::SourceCarrierMismatch);
                            }
                            found = true;
                        }
                    }
                    if !found {
                        return Err(Error::SourceCarrierMismatch);
                    }
                }
                let carrier = expected_carriers
                    .iter()
                    .find(|row| {
                        expected.identities.text(row.type_identity) == Some(type_identity.as_ref())
                    })
                    .ok_or(Error::KernelCarrierMismatch)?;
                let actual_carrier = actual_carriers
                    .iter()
                    .find(|row| {
                        module.identities.text(row.type_identity) == Some(type_identity.as_ref())
                    })
                    .ok_or(Error::KernelCarrierMismatch)?;
                if actual_carrier.carrier_key != carrier.carrier_key {
                    return Err(Error::KernelCarrierMismatch);
                }
                carrier
            }
        };
        let function = weak_head_normalize(&mut decoded.arena, context.signature(), result, budget)
            .map_err(Error::Kernel)?;
        let Term::Pi { domain, codomain } = decoded.arena.get(function) else {
            return Err(Error::KernelCarrierMismatch);
        };
        // Temporarily point both `term` and `expected` at the peeled domain so
        // `mathematical_carrier_key` hashes the domain type under this exact signature.
        infer_sort(&mut decoded.arena, &context, domain, budget).map_err(Error::Kernel)?;
        decoded.proof_evidence.term = domain;
        decoded.proof_evidence.expected = domain;
        let key = mathematical_carrier_key(&decoded.arena, &decoded.proof_evidence)
            .map_err(Error::Wire)?;
        if key != carrier.carrier_key {
            return Err(Error::KernelCarrierMismatch);
        }
        result = codomain;
    }
    infer_sort(&mut decoded.arena, &context, result, budget).map_err(Error::Kernel)?;
    decoded.proof_evidence.term = result;
    decoded.proof_evidence.expected = result;
    let key =
        mathematical_carrier_key(&decoded.arena, &decoded.proof_evidence).map_err(Error::Wire)?;
    if key != expected_result_key {
        return Err(Error::KernelCarrierMismatch);
    }
    decoded.proof_evidence.term = original_term;
    decoded.proof_evidence.expected = original_expected;
    Ok(decoded)
}

#[cfg(test)]
mod tests {
    use super::find_carrier_by_type_identity;
    use terminal_psi::{TerminalIdentityIndex, TerminalMathematicalCarrier};

    #[test]
    fn carrier_lookup_handles_sorted_duplicates_and_unsorted_fallback() {
        let mut carriers: Vec<TerminalMathematicalCarrier> = (0..12u32)
            .map(|index| TerminalMathematicalCarrier {
                type_identity: TerminalIdentityIndex(index * 2 + 10),
                carrier_key: vec![index as u8],
            })
            .collect();
        assert_eq!(
            find_carrier_by_type_identity(&carriers, true, TerminalIdentityIndex(10))
                .map(|row| row.carrier_key.as_slice()),
            Some(&[0u8][..])
        );
        assert_eq!(
            find_carrier_by_type_identity(&carriers, true, TerminalIdentityIndex(32))
                .map(|row| row.carrier_key.as_slice()),
            Some(&[11u8][..])
        );
        assert!(
            find_carrier_by_type_identity(&carriers, true, TerminalIdentityIndex(11)).is_none()
        );

        carriers[4].type_identity = carriers[3].type_identity;
        assert_eq!(
            find_carrier_by_type_identity(&carriers, true, carriers[3].type_identity)
                .map(|row| row.carrier_key.as_slice()),
            Some(&[3u8][..])
        );

        carriers.swap(0, 11);
        assert_eq!(
            find_carrier_by_type_identity(&carriers, false, TerminalIdentityIndex(10))
                .map(|row| row.carrier_key.as_slice()),
            Some(&[0u8][..])
        );
    }

    #[test]
    fn prepare_checks_signature_and_preserves_inductive_recursor_metadata() {
        use super::super::{mathematical_carrier_key, slots};
        use crate::encode_mathematical_proof_evidence;
        use mathematical_kernel::{
            Budget, CoreError, Declaration, Level, MathematicalProofEvidence, Sort, Term, TermArena,
        };
        use semantic_vocabulary::{MachineId, MathematicalArgument};
        use terminal_psi::{
            ErasedProofFormal, ProofFormalSource, TerminalIdentityTableBuilder,
            TerminalMathematicalCarrier, TerminalModule,
        };

        let mut arena = TermArena::new();
        let type0 = arena.insert(Term::Sort(Sort::Type(Level::Constant(0))));
        let type1 = arena.insert(Term::Sort(Sort::Type(Level::Constant(1))));
        let type_u0 = arena.insert(Term::Sort(Sort::Type(Level::Parameter(0))));
        let two = arena.insert(Term::Two);
        let zero = arena.insert(Term::TwoZero);
        let v0 = arena.insert(Term::Variable(0));
        let v2 = arena.insert(Term::Variable(2));

        // 0: Unit : Type 0, 1: tt : Unit, 2: Unit.rec : (P: Unit -> Type u0) -> P tt -> (x: Unit) -> P x
        let unit = arena.insert(Term::Constant {
            declaration: 0,
            levels: Vec::new(),
        });
        let tt = arena.insert(Term::Constant {
            declaration: 1,
            levels: Vec::new(),
        });
        let rec_at_1 = arena.insert(Term::Constant {
            declaration: 2,
            levels: vec![Level::Constant(1)],
        });
        let motive_type = arena.insert(Term::Pi {
            domain: unit,
            codomain: type_u0,
        });
        let p_tt = arena.insert(Term::Apply {
            function: v0,
            argument: tt,
        });
        let p_x = arena.insert(Term::Apply {
            function: v2,
            argument: v0,
        });
        let major_pi = arena.insert(Term::Pi {
            domain: unit,
            codomain: p_x,
        });
        let inner_pi = arena.insert(Term::Pi {
            domain: p_tt,
            codomain: major_pi,
        });
        let rec_type = arena.insert(Term::Pi {
            domain: motive_type,
            codomain: inner_pi,
        });
        let signature = vec![
            Declaration::inductive(0, 0, 1, type0),
            Declaration::constructor(0, 0, 0, unit),
            Declaration::recursor(1, 0, rec_type),
        ];

        // Expected type reduces to `Two -> Two` ONLY via inductive iota reduction (`Unit.rec _ (Two -> Two) tt`).
        let pi_two_two = arena.insert(Term::Pi {
            domain: two,
            codomain: two,
        });
        let const_type0 = arena.insert(Term::Lambda {
            domain: unit,
            body: type0,
        });
        let rec_motive = arena.insert(Term::Apply {
            function: rec_at_1,
            argument: const_type0,
        });
        let rec_minor = arena.insert(Term::Apply {
            function: rec_motive,
            argument: pi_two_two,
        });
        let expected_pi = arena.insert(Term::Apply {
            function: rec_minor,
            argument: tt,
        });
        let id_two = arena.insert(Term::Lambda {
            domain: two,
            body: v0,
        });
        let proof_bytes = encode_mathematical_proof_evidence(
            &arena,
            &MathematicalProofEvidence {
                signature: signature.clone(),
                level_arity: 0,
                context: Vec::new(),
                term: id_two,
                expected: expected_pi,
            },
        )
        .unwrap();
        let two_key = mathematical_carrier_key(
            &arena,
            &MathematicalProofEvidence {
                signature: signature.clone(),
                level_arity: 0,
                context: Vec::new(),
                term: two,
                expected: two,
            },
        )
        .unwrap();

        let mut names = TerminalIdentityTableBuilder::default();
        let two_id = names.intern("TwoCarrier");
        let mut module = TerminalModule::declarations();
        module.identities = names.build();
        module
            .types
            .mathematical_carriers
            .push(TerminalMathematicalCarrier {
                type_identity: two_id,
                carrier_key: two_key.clone(),
            });
        let owner = crate::semantic_module::entry_tests::unit_machine(MachineId::new(1).unwrap());
        let caller = vec![ErasedProofFormal {
            type_identity: two_id,
            source: ProofFormalSource::GenericParameter(0),
        }];
        let slot = slots::Slot {
            key: (1, 1, 1, 0, 1),
            target: (1, 0),
            owner: &owner,
            block_parameters: &owner.blocks[0].parameters,
            block_formals: &owner.blocks[0].erased_proof_formals,
            callee: None,
            formals: &caller,
            actuals: std::borrow::Cow::Borrowed(&[]),
        };
        let arguments = [MathematicalArgument::Formal { position: 0 }];

        // Positive case: checked signature preserves recursor metadata so iota reduction peels the Pi.
        super::prepare(
            &module,
            &caller,
            &module,
            &caller,
            &proof_bytes,
            &arguments,
            &two_key,
            &slot,
            &slot,
            &mut Budget::default(),
        )
        .expect("iota-reducible Pi expected type should peel under checked signature");

        // Negative case: an ill-typed signature declaration (`TwoZero : Type 1`) is rejected before reduction.
        let mut bad_signature = signature;
        bad_signature.push(Declaration::definition(0, type1, zero));
        let bad_bytes = encode_mathematical_proof_evidence(
            &arena,
            &MathematicalProofEvidence {
                signature: bad_signature,
                level_arity: 0,
                context: Vec::new(),
                term: id_two,
                expected: expected_pi,
            },
        )
        .unwrap();
        let err = match super::prepare(
            &module,
            &caller,
            &module,
            &caller,
            &bad_bytes,
            &arguments,
            &two_key,
            &slot,
            &slot,
            &mut Budget::default(),
        ) {
            Ok(_) => panic!("malformed signature must fail kernel signature checking in prepare"),
            Err(err) => err,
        };
        assert!(
            matches!(err, super::Error::Kernel(CoreError::TypeMismatch { .. })),
            "{err:?}"
        );
    }
}
