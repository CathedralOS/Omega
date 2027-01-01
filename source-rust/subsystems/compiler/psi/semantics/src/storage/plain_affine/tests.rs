// Unit tests for plain_affine ownership walks, reconvergence equalization,
// claim transport, and cleanup schedule verification.

use super::*;
use semantic_vocabulary::{StructuralFieldId, StructuralPlaceKind};

fn id<T: arena::NumericId>(raw: u64) -> T {
    T::new(raw).unwrap()
}

fn transferring(
    sources: &[StructuralTypeId],
    destinations: &[StructuralTypeId],
    arguments: Vec<StructuralArgument>,
) -> TerminalMachine {
    use terminal_psi::{
        Block, BoundaryParameterKind, MachineContract, StructuralParameterDeclaration,
        StructuralPlaceDeclaration, Terminator,
    };
    let parameter = |place, position, structural_type| StructuralParameterDeclaration {
        place,
        position,
        structural_type,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        access: StructuralAccess::Owned,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    let mut contract = MachineContract::empty(id(1));
    contract.structural_parameters = sources
        .iter()
        .enumerate()
        .map(|(position, ty)| parameter(id(position as u64 + 1), position as u32, *ty))
        .collect();
    contract.parameter_order = vec![BoundaryParameterKind::Structural; sources.len()];
    let entry = Block::plain(
        id(1),
        Vec::new(),
        Terminator::Jump {
            edge: id(1),
            target: id(2),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: arguments.into(),
            cleanup_actions: Vec::new().into(),
        },
    );
    let mut target = Block::plain(
        id(2),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: id(2),
            cleanup_actions: Vec::new().into(),
        },
    );
    target.structural_parameters = destinations
        .iter()
        .enumerate()
        .map(|(position, ty)| {
            parameter(
                id((sources.len() + position) as u64 + 1),
                position as u32,
                *ty,
            )
        })
        .collect();
    let structural_places =
        contract
            .structural_parameters
            .iter()
            .map(|parameter| StructuralPlaceDeclaration {
                id: parameter.place,
                kind: StructuralPlaceKind::Parameter {
                    position: parameter.position,
                },
            })
            .chain(target.structural_parameters.iter().map(|parameter| {
                StructuralPlaceDeclaration {
                    id: parameter.place,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: id(2),
                        position: parameter.position,
                    },
                }
            }))
            .collect();
    TerminalMachine {
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: id(1),
        attachment: None,
        ranked_scc: None,
        structural_places,
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: id(1),
        blocks: vec![entry, target].into(),
        contract,
    }
}

#[test]
fn a_successor_can_reborrow_a_stored_view_into_a_canonical_header() {
    use StructuralAccess::{MutableBorrow, SharedBorrow};
    let base = reconvergence_types()[2].clone();
    let view = |raw, element, access| StructuralTypeDeclaration {
        id: id(raw),
        shape: StructuralTypeShape::ElementView {
            element: id(element),
            access,
        },
        ..base.clone()
    };
    let accepts = |source: StructuralTypeDeclaration, target: StructuralTypeDeclaration| {
        let argument = StructuralArgument::whole(id(1), MutableBorrow);
        let mut machine = transferring(&[source.id], &[target.id], vec![argument.clone()]);
        machine.blocks[1].structural_parameters[0].access = MutableBorrow;
        let root = Some((source.id, source.multiplicity, MutableBorrow, None));
        let other_element = StructuralTypeDeclaration {
            id: id(4),
            ..base.clone()
        };
        let types = [source, target, base.clone(), other_element];
        let type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
        validate_successor(&machine, &type_index, &[root], id(2), &[argument], None).is_ok()
    };
    assert!(accepts(view(1, 3, Some(MutableBorrow)), view(2, 3, None)));
    assert!(!accepts(view(1, 3, Some(SharedBorrow)), view(2, 3, None)));
    assert!(!accepts(view(1, 4, Some(MutableBorrow)), view(2, 3, None)));
    // Borrowing the descriptor's storage needs the exact stored type.
    assert!(!accepts(view(1, 3, None), view(2, 3, Some(MutableBorrow))));
}

fn field_argument(field: u32) -> StructuralArgument {
    StructuralArgument {
        place: id(1),
        path: vec![StructuralPathSegment::Field(
            terminal_psi::TerminalIdentityIndex(field),
        )]
        .into(),
        access: StructuralAccess::Owned,
    }
}

fn transfer_only_types(linear: bool) -> [StructuralTypeDeclaration; 3] {
    let mut types = reconvergence_types();
    for declaration in &mut types {
        declaration.owns_linear_claim = linear && declaration.id == id(3);
        declaration.multiplicity = if linear {
            terminal_psi::StructuralMultiplicity::Linear
        } else {
            terminal_psi::StructuralMultiplicity::Affine
        };
        declaration.no_code_affine_cleanup = false;
        declaration.descriptor_cleanup = false;
    }
    types
}

fn returning_relay(linear: bool) -> TerminalMachine {
    use terminal_psi::{
        EntryClaim, StructuralMultiplicity, StructuralPlaceDeclaration,
        StructuralResultClaimBinding, StructuralResultDeclaration, TerminalMachineResult,
        Terminator,
    };
    let mut machine = transferring(
        &[id(3)],
        &[id(3)],
        vec![StructuralArgument::whole(id(1), StructuralAccess::Owned)],
    );
    let multiplicity = if linear {
        StructuralMultiplicity::Linear
    } else {
        StructuralMultiplicity::Affine
    };
    machine.contract.structural_parameters[0].multiplicity = multiplicity;
    machine.blocks[1].structural_parameters[0].multiplicity = multiplicity;
    machine.contract.result = TerminalMachineResult::Structural(StructuralResultDeclaration {
        place: id(3),
        structural_type: id(3),
        multiplicity,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        reference_sources: Vec::new().into(),
    });
    machine.structural_places.push(StructuralPlaceDeclaration {
        id: id(3),
        kind: StructuralPlaceKind::Result,
    });
    let returned_claims = if linear {
        machine.contract.entry_claims.push(EntryClaim {
            claim: id(1),
            input: id(1),
            path: Vec::new().into(),
        });
        machine.block_entry_claims.push(EntryClaim {
            claim: id(2),
            input: id(2),
            path: Vec::new().into(),
        });
        vec![StructuralResultClaimBinding {
            claim: id(2),
            path: [].into(),
        }]
    } else {
        Vec::new()
    };
    machine.blocks[1].terminator = Terminator::ReturnStructural {
        edge: id(2),
        source: id(2),
        returned_claims,
        cleanup_actions: Vec::new().into(),
    };
    machine
}

#[test]
fn declared_multiplicity_does_not_infer_an_intrinsic_root_claim() {
    use terminal_psi::StructuralMultiplicity as M;
    let mut declaration = reconvergence_types()[2].clone();
    for multiplicity in [M::Unrestricted, M::Affine, M::Linear] {
        declaration.multiplicity = multiplicity;
        declaration.owns_linear_claim = false;
        assert_eq!(
            declared_multiplicity(&declaration, StructuralAccess::Owned),
            multiplicity
        );
        assert_eq!(declaration.is_copyable(), multiplicity == M::Unrestricted);
        assert_eq!(
            declared_multiplicity(&declaration, StructuralAccess::SharedBorrow),
            M::Unrestricted
        );
    }
    declaration.owns_linear_claim = true;
    assert_eq!(
        declared_multiplicity(&declaration, StructuralAccess::Owned),
        M::Linear
    );
}

#[test]
fn resident_refill_with_an_empty_case_cannot_reintroduce_a_guarded_claim() {
    use terminal_psi::{
        Operation, OperationKind as Op, OperationResult, StructuralCaseDeclaration,
        StructuralOperationResult, StructuralPlaceDeclaration,
        StructuralResultClaimBinding as Binding, TerminalAccessorKind as Kind,
        TerminalIdentityIndex as Identity,
    };
    let mut types = transfer_only_types(false);
    types[2].owns_linear_claim = true;
    types[2].multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    let with_token = types[1].shape.direct_fields().unwrap()[0].clone();
    let guarded = vec![
        StructuralPathSegment::Case(id(1)),
        StructuralPathSegment::Field(with_token.identity),
    ];
    types[1].shape = StructuralTypeShape::Sum {
        cases: vec![
            StructuralCaseDeclaration {
                id: id(1),
                identity: Identity(8),
                fields: vec![with_token],
                declaration_identity: Default::default(),
            },
            StructuralCaseDeclaration {
                id: id(2),
                identity: Identity(9),
                fields: vec![],
                declaration_identity: Default::default(),
            },
        ],
    };
    let empty = Operation::unsuspended(
        id(2),
        OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
            place: id(3),
            structural_type: types[1].id,
            multiplicity: types[1].multiplicity,
            qualifications: vec![].into(),
            projected_qualifications: vec![].into(),
            additional_input_qualifications: vec![].into(),
            qualification_establishments: vec![].into(),
            claims: vec![].into(),
        })),
        Op::EstablishStructuralCase {
            result_case: id(2),
            fields: vec![],
        },
    );
    let result = |place, claims| {
        let mut result = empty.result.structural().unwrap().clone();
        result.place = place;
        result.claims = claims;
        OperationResult::Structural(terminal_psi::SlabItem::new(result))
    };
    let call = |ordinal, result, replacement: bool| {
        let mut structural_arguments = vec![StructuralArgument::whole(
            id(1),
            StructuralAccess::MutableBorrow,
        )];
        if replacement {
            structural_arguments.push(StructuralArgument::whole(id(3), StructuralAccess::Owned));
        }
        Operation::unsuspended(
            id(ordinal),
            result,
            Op::BoundaryCall {
                boundary: id(if replacement { 2 } else { 1 }),
                arguments: vec![].into(),
                structural_arguments: structural_arguments.into(),
                completion_receipts: vec![].into(),
                requirement_obligations: vec![].into(),
            },
        )
    };
    let original = call(
        1,
        result(
            id(2),
            vec![Binding {
                claim: id(11),
                path: guarded.clone().into(),
            }]
            .into(),
        ),
        false,
    );
    let refill = call(3, OperationResult::Unit, true);
    let verify = |reported| {
        let recovered = call(4, result(id(4), reported), false);
        let mut machine = transferring(&[types[0].id], &[], vec![]);
        machine.contract.structural_parameters[0].access = StructuralAccess::MutableBorrow;
        machine.blocks[0].operations = vec![
            original.clone(),
            empty.clone(),
            refill.clone(),
            recovered.clone(),
        ]
        .into();
        for (place, producer) in [(2, 1), (3, 2), (4, 4)] {
            machine.structural_places.push(StructuralPlaceDeclaration {
                id: id(place),
                kind: StructuralPlaceKind::OperationResult {
                    producer: id(producer),
                    structural_type: types[1].id,
                },
            });
        }
        let (mut flow, mut state) =
            claims::Flow::new(&machine, &types, claims::Mode::Verify, |op| {
                matches!(op, Op::BoundaryCall { boundary, .. } if *boundary == id(1))
                    .then_some((terminal_psi::TerminalAccessorKind::Take, None))
            })?;
        let mut installed = None;
        fn custody(
            installed: &mut Option<Vec<Binding>>,
            ty: StructuralTypeId,
        ) -> claims::FieldCustody<'_> {
            claims::FieldCustody::Resident {
                installed,
                value_type: Some(ty),
            }
        }
        flow.placed(
            &mut state,
            &original,
            Kind::Take,
            custody(&mut installed, types[1].id),
            true,
        )?;
        flow.operation(&mut state, &empty, &types, &[], None, true)?;
        flow.placed(
            &mut state,
            &refill,
            Kind::Write,
            custody(&mut installed, types[1].id),
            true,
        )?;
        assert_eq!(installed.as_deref(), Some(&[][..]));
        flow.placed(
            &mut state,
            &recovered,
            Kind::Take,
            custody(&mut installed, types[1].id),
            true,
        )
    };
    verify(vec![].into()).unwrap();
    assert!(matches!(
        verify(
            vec![Binding {
                claim: id(12),
                path: guarded.into()
            }]
            .into()
        ),
        Err(Error::Malformed {
            detail: "operation result claims do not match transported custody",
            ..
        })
    ));
}

#[test]
fn provider_returns_match_borrowed_paths_across_machine_local_claim_ids() {
    use terminal_psi::{StructuralPathSegment as Path, StructuralResultClaimBinding as Binding};
    let mut caller = [
        Binding {
            claim: id(7),
            path: vec![Path::Case(id(2))].into(),
        },
        Binding {
            claim: id(9),
            path: vec![Path::FixedIndex(3)].into(),
        },
    ];
    let provider = [
        Binding {
            claim: id(1),
            path: caller[0].path.clone(),
        },
        Binding {
            claim: id(4),
            path: caller[1].path.clone(),
        },
    ];
    for _ in 0..2 {
        assert!(crate::result_claim_bindings_match_returns(
            &caller,
            [provider.as_slice(), &provider[1..]]
        ));
        assert!(!crate::result_claim_bindings_match_returns(
            &caller,
            [&provider[..1]]
        ));
        caller.swap(0, 1);
    }
    caller[1].path = caller[0].path.clone();
    assert!(!crate::result_claim_bindings_match_returns(&caller, []));
}

#[test]
fn ordered_return_claims_still_require_unique_paths_and_increasing_claims() {
    use terminal_psi::{StructuralPathSegment as Path, StructuralResultClaimBinding as Binding};
    let catalogue = (1..=65)
        .map(|case| vec![Path::Case(id(case))])
        .collect::<Vec<_>>();
    let mut ordered = catalogue
        .iter()
        .enumerate()
        .map(|(index, path)| Binding {
            claim: id(index as u64 + 1),
            path: path.clone().into(),
        })
        .collect::<Vec<_>>();
    let mut reordered = ordered.clone();
    let [first, rest @ ..] = reordered.as_mut_slice() else {
        unreachable!()
    };
    std::mem::swap(&mut first.path, &mut rest[63].path);
    assert!(crate::result_claim_paths_match_returns(
        &catalogue,
        [ordered.as_slice(), &ordered[1..], &reordered, &ordered]
    ));
    reordered[0].path = reordered[1].path.clone();
    assert!(!crate::result_claim_paths_match_returns(
        &catalogue,
        [ordered.as_slice(), &reordered]
    ));
    ordered[64].claim = ordered[63].claim;
    assert!(!crate::result_claim_paths_match_returns(
        &catalogue,
        [ordered.as_slice()]
    ));
    let repeated = [catalogue[0].clone(), catalogue[0].clone()];
    assert!(!crate::result_claim_paths_match_returns(&repeated, []));
    assert!(!crate::result_claim_paths_match_returns(
        &repeated,
        [&ordered[..1]]
    ));
}

#[test]
fn return_claim_masks_reset_and_cover_word_boundaries() {
    use terminal_psi::{StructuralPathSegment as Path, StructuralResultClaimBinding as Binding};
    for count in [64, 65] {
        let mut catalogue = (1..count)
            .map(|case| vec![Path::Case(id(case))])
            .collect::<Vec<_>>();
        let required = vec![Path::FixedIndex(0)];
        catalogue.push(required.clone());
        let optional = Binding {
            claim: id(1),
            path: catalogue[0].clone().into(),
        };
        let mandatory = Binding {
            claim: id(2),
            path: required.clone().into(),
        };
        let duplicate = Binding {
            claim: id(3),
            path: required.into(),
        };
        let both = [optional.clone(), mandatory.clone()];
        let repeated = [mandatory.clone(), duplicate];
        for _ in 0..2 {
            assert!(crate::result_claim_paths_match_returns(
                &catalogue,
                [both.as_slice(), std::slice::from_ref(&mandatory)]
            ));
            assert!(!crate::result_claim_paths_match_returns(
                &catalogue,
                [both.as_slice(), std::slice::from_ref(&optional)]
            ));
            assert!(!crate::result_claim_paths_match_returns(
                &catalogue,
                [repeated.as_slice()]
            ));
            catalogue.reverse();
        }
        catalogue.push(catalogue[0].clone());
        assert!(!crate::result_claim_paths_match_returns(
            &catalogue,
            [both.as_slice()]
        ));
    }
}

#[test]
fn typed_claim_catalogues_check_prefixes_in_any_order() {
    use terminal_psi::{
        ArrayExtent, StructuralPathSegment as Path, StructuralResultClaimBinding as Binding,
    };
    for count in [3, 10] {
        let mut types = transfer_only_types(true);
        types[0].shape = StructuralTypeShape::FixedArray {
            element: id(3),
            length: ArrayExtent::Literal(count),
        };
        let bindings = (0..count)
            .map(|index| Binding {
                claim: id(index + 1),
                path: vec![Path::FixedIndex(index)].into(),
            })
            .collect::<Vec<_>>();
        let validate = |paths: &[Binding]| {
            crate::validate_result_claim_catalog(types.iter(), id(1), paths, [bindings.as_slice()])
        };
        validate(&bindings).unwrap();
        let mut reordered = bindings.clone();
        reordered.rotate_left(1);
        validate(&reordered).unwrap();
        reordered.last_mut().unwrap().path = bindings[1].path.clone();
        assert_eq!(
            validate(&reordered),
            Err(crate::ResultClaimCatalogError::OverlappingPaths)
        );
        reordered.last_mut().unwrap().path = [].into();
        assert_eq!(
            validate(&reordered),
            Err(crate::ResultClaimCatalogError::OverlappingPaths)
        );
        reordered.rotate_right(1);
        assert_eq!(
            validate(&reordered),
            Err(crate::ResultClaimCatalogError::OverlappingPaths)
        );
    }
}

#[test]
fn affine_parents_retain_exact_linear_siblings_and_active_case_claims() {
    let mut types = transfer_only_types(false);
    types[2].multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    types[2].owns_linear_claim = true;
    let claim_types = crate::owned_structure::ClaimTypes::new(&types).unwrap();
    let siblings = [field_argument(3).path, field_argument(4).path];
    crate::owned_structure::validate_intrinsic_claim_roots(&types).unwrap();
    crate::owned_structure::validate_complete_claim_frontier(
        &claim_types,
        id(2),
        &[],
        siblings.iter().map(terminal_psi::ThinList::as_slice),
        &|_, _| false,
    )
    .unwrap();
    let bindings = siblings
        .iter()
        .enumerate()
        .map(|(index, path)| terminal_psi::StructuralResultClaimBinding {
            claim: id(index as u64 + 1),
            path: path.clone().into(),
        })
        .collect::<Vec<_>>();
    crate::validate_result_claim_catalog(types.iter(), id(2), &bindings, [bindings.as_slice()])
        .unwrap();
    crate::validate_result_claim_catalog(
        types.iter().rev(),
        id(2),
        &bindings,
        [bindings.as_slice()],
    )
    .unwrap();
    assert_eq!(
        crate::validate_result_claim_catalog(
            types.iter().chain(std::iter::once(&types[0])),
            id(2),
            &bindings,
            [bindings.as_slice()],
        ),
        Err(crate::ResultClaimCatalogError::NonStaticOwnedPath)
    );
    let collapsed = [terminal_psi::StructuralResultClaimBinding {
        claim: id(9),
        path: [].into(),
    }];
    assert_eq!(
        crate::validate_result_claim_catalog(
            types.iter(),
            id(2),
            &collapsed,
            [collapsed.as_slice()]
        ),
        Err(crate::ResultClaimCatalogError::TypedFrontierMismatch)
    );
    assert!(
        crate::owned_structure::validate_complete_claim_frontier(
            &claim_types,
            id(2),
            &[],
            [siblings[0].as_slice()],
            &|_, _| false
        )
        .is_err()
    );
    let fields = types[1].shape.direct_fields().unwrap().to_vec();
    types[1].shape = StructuralTypeShape::Sum {
        cases: vec![
            terminal_psi::StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: id(1),
                identity: terminal_psi::TerminalIdentityIndex(8),
                fields: vec![fields[0].clone()],
            },
            terminal_psi::StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: id(2),
                identity: terminal_psi::TerminalIdentityIndex(9),
                fields: Vec::new(),
            },
        ],
    };
    let claim_types = crate::owned_structure::ClaimTypes::new(&types).unwrap();
    let active = vec![StructuralPathSegment::Case(id(1)), siblings[0][0].clone()];
    let guarded = [terminal_psi::StructuralResultClaimBinding {
        claim: id(1),
        path: active.clone().into(),
    }];
    crate::validate_result_claim_catalog(types.iter(), id(2), &guarded, [guarded.as_slice(), &[]])
        .unwrap();
    assert_eq!(
        crate::validate_result_claim_catalog(types.iter(), id(2), &[], [&[][..]]),
        Err(crate::ResultClaimCatalogError::TypedFrontierMismatch)
    );
    crate::owned_structure::validate_complete_claim_frontier(
        &claim_types,
        id(2),
        &[],
        [active.as_slice()],
        &|_, case| case == id(1),
    )
    .unwrap();
    crate::owned_structure::validate_complete_claim_frontier(
        &claim_types,
        id(2),
        &[],
        std::iter::empty(),
        &|_, case| case == id(2),
    )
    .unwrap();
    assert!(
        crate::owned_structure::validate_complete_claim_frontier(
            &claim_types,
            id(2),
            &[],
            [active.as_slice()],
            &|_, case| case == id(2)
        )
        .is_err()
    );
    types[1].multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    types[1].owns_linear_claim = true;
    assert!(
        crate::owned_structure::validate_intrinsic_claim_roots(&types).is_err(),
        "an inactive payload cannot justify collapsing possible child claims into a root"
    );
}

#[test]
fn complete_linear_and_nondroppable_values_can_relay_and_return_without_cleanup() {
    for linear in [false, true] {
        let types = transfer_only_types(linear);
        let machine = returning_relay(linear);
        let planned = verify(&machine, &types).unwrap();
        assert!(planned.unavailable.is_empty());
        assert!(planned.cleanup.is_empty());
        if linear {
            // The region planner neither issues nor settles these claims.
            // The ordinary claim owner checks their edge/return transport.
            assert_eq!(machine.entry_claims[0].claim, id(1));
            assert_eq!(machine.block_entry_claims[0].claim, id(2));
            let terminal_psi::Terminator::ReturnStructural {
                returned_claims, ..
            } = &machine.blocks[1].terminator
            else {
                unreachable!()
            };
            assert_eq!(returned_claims[0].claim, id(2));
        }
    }
}

#[test]
fn a_complete_linear_call_transfers_custody_once_without_implicit_disposal() {
    use terminal_psi::{ClaimTransfer, Operation, OperationKind, OperationResult, Terminator};
    let types = transfer_only_types(true);
    let mut machine = returning_relay(true);
    machine.contract.result = terminal_psi::TerminalMachineResult::Unit;
    assert!(matches!(
        machine.structural_places.pop().unwrap().kind,
        StructuralPlaceKind::Result
    ));
    machine.blocks[1].terminator = Terminator::ReturnUnit {
        edge: id(2),
        cleanup_actions: Vec::new().into(),
    };
    let owner = StructuralArgument::whole(id(2), StructuralAccess::Owned);
    let transfer = ClaimTransfer {
        claim: id(2),
        argument_index: 0,
        path: Vec::new().into(),
    };
    for kind in [
        OperationKind::CallUnit {
            callee: id(2),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: vec![owner.clone()].into(),
            claim_transfers: vec![transfer.clone()].into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
        },
        OperationKind::CallMachine {
            callee: id(1),
            contract: id(1),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: vec![owner].into(),
            claim_transfers: vec![transfer].into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
        },
    ] {
        let call = Operation::unsuspended(id(1), OperationResult::Unit, kind);
        machine.blocks[1].operations = vec![call.clone()].into();
        let planned = verify(&machine, &types).unwrap();
        assert!(planned.unavailable.is_empty());
        assert!(planned.cleanup.is_empty());
        let mut duplicate = call;
        duplicate.id = id(2);
        machine.blocks[1].operations.push(duplicate);
        assert!(!plan(&machine, &types).unwrap().unavailable.is_empty());
    }
}

#[test]
fn diagnosing_a_second_move_requires_the_same_owned_field() {
    use terminal_psi::{
        Operation, OperationKind, OperationResult, StructuralMultiplicity,
        StructuralOperationResult, StructuralPlaceDeclaration,
    };
    let moved = |op, field, output| {
        Operation::unsuspended(
            id(op),
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place: id(output),
                structural_type: id(2),
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            })),
            OperationKind::MoveStructuralValue {
                source: field_argument(field),
            },
        )
    };
    let mut machine = transferring(&[id(1)], &[], Vec::new());
    for (op, output) in [(1, 2), (2, 3)] {
        machine.structural_places.push(StructuralPlaceDeclaration {
            id: id(output),
            kind: StructuralPlaceKind::OperationResult {
                producer: id(op),
                structural_type: id(2),
            },
        });
    }
    let mut module = terminal_psi::TerminalModule::for_entry(id(1));
    module.types.structural_types = reconvergence_types().to_vec();
    let diagnosed = |module: &terminal_psi::TerminalModule, machine: &TerminalMachine| {
        transferred_input_at(module, machine, Some(id(2))).map(|moved| (moved.place, moved.site))
    };
    machine.blocks[0].operations = vec![moved(1, 1, 2), moved(2, 2, 3)].into();
    assert_eq!(diagnosed(&module, &machine), None);
    machine.blocks[0].operations[1] = moved(2, 1, 3);
    assert_eq!(
        diagnosed(&module, &machine),
        Some((id(1), Site::Operation(id(2))))
    );
    module.types.structural_types[1].multiplicity = StructuralMultiplicity::Unrestricted;
    assert_eq!(diagnosed(&module, &machine), None);
    module.types.structural_types[1].multiplicity = StructuralMultiplicity::Affine;
    machine.blocks[0].operations.insert(
        1,
        Operation::unsuspended(
            id(3),
            OperationResult::Unit,
            OperationKind::StoreStructuralField {
                streaming: false,
                disposition: StructuralStoreDisposition::Vacant,
                destination: id(1),
                path: Vec::new(),
                field: Some(id(1)),
                value: field_argument(2),
            },
        ),
    );
    assert_eq!(diagnosed(&module, &machine), None);
}

#[test]
fn an_unread_linear_value_survives_an_internal_edge_to_a_crash() {
    use terminal_psi::{EntryClaim, StructuralMultiplicity, Terminator};
    let types = transfer_only_types(true);
    let mut machine = transferring(&[id(3)], &[], Vec::new());
    machine.contract.structural_parameters[0].multiplicity = StructuralMultiplicity::Linear;
    machine.contract.entry_claims.push(EntryClaim {
        claim: id(1),
        input: id(1),
        path: Vec::new().into(),
    });
    machine.blocks[1].terminator = Terminator::Crash {
        edge: id(2),
        cause: terminal_psi::CrashCause::Trap,
        site_guard: Vec::new(),
        frontier_lower_bound: Vec::new(),
    };
    for mode in [None, Some(claims::Mode::Verify)] {
        let planned = analyze(&machine, &types, true, None, None, mode).unwrap();
        assert!(planned.cleanup.is_empty(), "abandonment is not disposal");
        assert!(planned.unavailable.is_empty());
        assert_eq!(planned.claims.is_some(), mode.is_some());
    }

    // Only the target's outcome changes. A normal return must account
    // for the same declared value and its still-live entry claim.
    machine.blocks[1].terminator = Terminator::ReturnUnit {
        edge: id(2),
        cleanup_actions: Vec::new().into(),
    };
    for mode in [None, Some(claims::Mode::Verify)] {
        let error = analyze(&machine, &types, true, None, None, mode).unwrap_err();
        assert_eq!(error.site(), Some(Site::Edge(id(2))));
        assert!(matches!(error, Error::Unconsumed { at_join: false, .. }));
    }
}

#[test]
fn a_returned_value_settles_its_claim_only_when_the_return_transfers_it() {
    let machine = returning_relay(true);
    let types = transfer_only_types(true);
    let storage = verify(&machine, &types).unwrap();
    assert!(storage.cleanup.is_empty() && storage.unavailable.is_empty());

    // Storage can return the value. Follow its claim to the returning block
    // and check what the return owes before and after it hands that claim back.
    let (mut flow, mut claims) =
        claims::Flow::new(&machine, &types, claims::Mode::Verify, |_| None).unwrap();
    let terminal_psi::Terminator::Jump {
        target,
        structural_arguments,
        ..
    } = &machine.blocks[0].terminator
    else {
        panic!("the relay passes its owned argument to the returning block")
    };
    flow.successor(&mut claims, &machine, *target, structural_arguments)
        .unwrap();
    assert!(matches!(
        claims.require_empty_return(),
        Err(Error::Violation {
            detail: "a normal return leaves an untransferred logical claim",
            ..
        })
    ));
    flow.terminal(&mut claims, &machine.blocks[1].terminator, true)
        .unwrap();
    claims.require_empty_return().unwrap();
}

#[test]
fn a_normal_return_cannot_forget_a_transfer_only_value() {
    for linear in [false, true] {
        let types = transfer_only_types(linear);
        let mut machine = returning_relay(linear);
        machine.contract.result = terminal_psi::TerminalMachineResult::Unit;
        assert!(matches!(
            machine.structural_places.pop().unwrap().kind,
            StructuralPlaceKind::Result
        ));
        machine.blocks[1].terminator = terminal_psi::Terminator::ReturnUnit {
            edge: id(2),
            cleanup_actions: Vec::new().into(),
        };
        // A linear value is the program's error; an affine value with no
        // disposition is a limit of this check.
        let planned = plan(&machine, &types);
        if linear {
            assert!(
                matches!(planned, Err(Error::Unconsumed { at_join: false, .. })),
                "{planned:?}"
            );
        } else {
            assert!(matches!(
                planned,
                Err(Error::Violation {
                    detail: "normal edge cannot implicitly dispose storage without an authorized disposition",
                    ..
                })
            ));
        }
    }
}

#[test]
fn partial_moves_cannot_retire_an_intrinsic_linear_claim_even_after_all_fields_move() {
    use terminal_psi::{EntryClaim, StructuralMultiplicity};
    let mut types = transfer_only_types(true);
    types[1].owns_linear_claim = true;
    types[2].owns_linear_claim = false;
    types[2].multiplicity = StructuralMultiplicity::Affine;
    for fields in [
        vec![field_argument(3)],
        vec![field_argument(3), field_argument(4)],
    ] {
        let destinations = vec![id(3); fields.len()];
        let mut machine = transferring(&[id(2)], &destinations, fields);
        machine.contract.structural_parameters[0].multiplicity = StructuralMultiplicity::Linear;
        machine.contract.entry_claims.push(EntryClaim {
            claim: id(1),
            input: id(1),
            path: Vec::new().into(),
        });
        for parameter in &mut machine.blocks[1].structural_parameters {
            parameter.multiplicity = StructuralMultiplicity::Affine;
        }
        assert!(
            matches!(
                plan(&machine, &types),
                Err(Error::Violation {
                    detail: "normal edge cannot implicitly dispose storage without an authorized disposition",
                    ..
                })
            ),
            "moving fields cannot settle the independent root obligation"
        );
    }
}

#[test]
fn a_partial_record_disposes_its_remaining_field_only_when_authorized() {
    use terminal_psi::{StructuralAffineDiscard, StructuralFieldType, TerminalIdentityIndex};

    let mut types = reconvergence_types();
    let StructuralTypeShape::Record { fields, .. } = &mut types[0].shape else {
        unreachable!()
    };
    fields[0].field_type = StructuralFieldType::Structural(id(3));
    let StructuralTypeShape::Record { fields, .. } = &mut types[1].shape else {
        unreachable!()
    };
    fields.clear();
    for index in [0, 2] {
        types[index].no_code_affine_cleanup = false;
        types[index].descriptor_cleanup = false;
    }
    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    analysis.dispositions =
        permissions::DispositionTable::from_dense(vec![Some(false), Some(true), Some(false)]);
    let residual = analysis
        .regions
        .set_static(RegionHandle::WHOLE_AVAILABLE, &[field(1)], false);
    assert_eq!(
        analysis.dispose(id(1), residual, 1).unwrap(),
        vec![
            TerminalAffineCleanupAction::DiscardResidual(StructuralAffineDiscard {
                place: id(1),
                path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(2))],
                structural_type: id(2),
            }),
            TerminalAffineCleanupAction::RetireHome(id(1)),
        ]
    );

    let retained = analysis
        .regions
        .set_static(RegionHandle::WHOLE_AVAILABLE, &[field(2)], false);
    assert!(matches!(
        analysis.dispose(id(1), retained, 1),
        Err(Error::Violation {
            detail: "normal edge cannot implicitly dispose storage without an authorized disposition",
            ..
        })
    ));
}

/// Moving an unfinished constructor into its destination must preserve the
/// vacant member. The store that fills it can then install an owned value
/// without disposing a previous one. A normal exit before that store owes
/// initialization at the destination.
#[test]
fn a_direct_initialization_store_transfers_the_omitted_field_to_the_destination() {
    use terminal_psi::{
        Operation, OperationKind, OperationResult, RecordFieldInitializer, RecordFieldValue,
        StructuralAffineDiscard, StructuralMultiplicity, StructuralOperationResult,
        StructuralPlaceDeclaration, Terminator,
    };

    let types = reconvergence_types();
    let mut machine = transferring(&[id(1), id(2), id(2)], &[], vec![]);
    machine.blocks.truncate(1);
    machine.blocks[0].terminator = Terminator::ReturnUnit {
        edge: id(1),
        cleanup_actions: vec![].into(),
    };
    machine.structural_places.push(StructuralPlaceDeclaration {
        id: id(4),
        kind: StructuralPlaceKind::OperationResult {
            producer: id(1),
            structural_type: id(1),
        },
    });
    let aggregate = Operation::unsuspended(
        id(1),
        OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
            place: id(4),
            structural_type: id(1),
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: vec![].into(),
            projected_qualifications: vec![].into(),
            additional_input_qualifications: vec![].into(),
            qualification_establishments: vec![].into(),
            claims: vec![].into(),
        })),
        OperationKind::EstablishRecord {
            fields: vec![
                RecordFieldInitializer {
                    field: id(1),
                    value: RecordFieldValue::Uninitialized,
                },
                RecordFieldInitializer {
                    field: id(2),
                    value: RecordFieldValue::Structural(StructuralArgument::whole(
                        id(2),
                        StructuralAccess::Owned,
                    )),
                },
            ],
        },
    );
    let store = |ordinal, disposition, field, source| {
        Operation::unsuspended(
            id(ordinal),
            OperationResult::Unit,
            OperationKind::StoreStructuralField {
                streaming: false,
                disposition,
                destination: id(1),
                path: vec![],
                field,
                value: StructuralArgument::whole(id(source), StructuralAccess::Owned),
            },
        )
    };
    machine.blocks[0].operations = vec![
        aggregate,
        store(2, StructuralStoreDisposition::ReplaceDiscardable, None, 4),
    ]
    .into();
    let publish = |machine: &TerminalMachine| {
        analyze(
            machine,
            &types,
            false,
            None,
            None,
            Some(claims::Mode::Publish),
        )
    };
    assert!(matches!(
        publish(&machine),
        Err(Error::Unavailable(Unavailable {
            place,
            site: Site::Edge(edge),
            reason: UnavailableReason::Uninitialized,
        })) if place == id(1) && edge == id(1)
    ));
    let unfilled = plan(&machine, &types).unwrap();
    assert!(unfilled.unavailable.iter().any(|u| u.place == id(1)
        && u.site == Site::Edge(id(1))
        && u.reason == UnavailableReason::Uninitialized));
    let actions = unfilled
        .cleanup
        .iter()
        .find(|(edge, _)| *edge == id(1))
        .unwrap()
        .1
        .iter()
        .filter(|action| action.place() == id(1))
        .cloned()
        .collect::<Vec<_>>();
    assert_eq!(
        actions,
        vec![
            TerminalAffineCleanupAction::DiscardResidual(StructuralAffineDiscard {
                place: id(1),
                path: vec![StructuralPathSegment::Field(
                    terminal_psi::TerminalIdentityIndex(2)
                )],
                structural_type: id(2),
            }),
            TerminalAffineCleanupAction::RetireHome(id(1)),
        ]
    );

    machine.blocks[0]
        .operations
        .push(store(3, StructuralStoreDisposition::Vacant, Some(id(1)), 3));
    assert!(publish(&machine).unwrap().claims.is_some());
    let filled = plan(&machine, &types).unwrap();
    assert!(filled.unavailable.is_empty(), "{:?}", filled.unavailable);
    assert!(
        filled
            .stores
            .contains(&(id(3), StructuralStoreDisposition::Vacant))
    );

    // A copyable aggregate still has to close its initialization holes.
    let mut copyable = types;
    for declaration in &mut copyable {
        declaration.multiplicity = StructuralMultiplicity::Unrestricted;
    }
    for parameter in &mut machine.contract.structural_parameters {
        parameter.multiplicity = StructuralMultiplicity::Unrestricted;
    }
    if let Some(result) = machine.blocks[0].operations[0].result.structural_mut() {
        result.multiplicity = StructuralMultiplicity::Unrestricted;
    }
    assert!(plan(&machine, &copyable).unwrap().unavailable.is_empty());
    machine.blocks[0].operations.pop();
    assert!(
        plan(&machine, &copyable)
            .unwrap()
            .unavailable
            .iter()
            .any(|u| u.place == id(1) && u.reason == UnavailableReason::Uninitialized)
    );
}

#[test]
fn a_join_cannot_discard_a_live_transfer_only_residual() {
    let types = transfer_only_types(true);
    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    analysis.dispositions.fill(Some(false));
    let held = RegionHandle::WHOLE_AVAILABLE;
    let joined = analysis
        .regions
        .set_static(held, &[Segment::Field(id(1))], false);
    assert!(analysis.equalize(id(1), held, held, 0).unwrap().is_empty());
    assert!(matches!(
        analysis.equalize(id(1), held, joined, 1),
        Err(Error::Unconsumed { at_join: true, .. })
    ));
    assert!(analysis.dispose(id(1), joined, 1).is_err());
}

#[test]
fn only_an_empty_nondroppable_home_can_retire_without_disposing_a_value() {
    let types = transfer_only_types(false);
    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    analysis.dispositions.fill(Some(false));
    let mut region = RegionHandle::WHOLE_AVAILABLE;
    assert!(analysis.dispose(id(1), region, 0).is_err());
    region = analysis
        .regions
        .set_static(region, &[Segment::Field(id(1))], false);
    assert!(analysis.dispose(id(1), region, 0).is_err());
    region = analysis
        .regions
        .set_static(region, &[Segment::Field(id(2))], false);
    assert_eq!(
        analysis.dispose(id(1), region, 0).unwrap(),
        vec![TerminalAffineCleanupAction::RetireHome(id(1))]
    );
    analysis.roots[0].as_mut().unwrap().multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    // The value has moved completely. Ending its empty home is not an
    // implicit discard of a linear value or a discharge of a claim.
    assert_eq!(
        analysis.dispose(id(1), region, 0).unwrap(),
        vec![TerminalAffineCleanupAction::RetireHome(id(1))]
    );
    let mut intrinsic_types = transfer_only_types(false);
    intrinsic_types[0].multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    intrinsic_types[0].owns_linear_claim = true;
    crate::owned_structure::validate_intrinsic_claim_roots(&intrinsic_types)
        .expect("the outer value owns a claim independently of its affine fields");
    let intrinsic_type_index =
        crate::descriptor_lifetimes::StructuralTypeIndex::new(&intrinsic_types);
    let mut intrinsic = owned_analysis(&intrinsic_type_index);
    intrinsic.roots[0].as_mut().unwrap().multiplicity =
        terminal_psi::StructuralMultiplicity::Linear;
    intrinsic.dispositions.fill(Some(false));
    let intrinsic_region = intrinsic.regions.set_static(
        RegionHandle::WHOLE_AVAILABLE,
        &[Segment::Field(id(1))],
        false,
    );
    let intrinsic_region =
        intrinsic
            .regions
            .set_static(intrinsic_region, &[Segment::Field(id(2))], false);
    assert!(intrinsic.dispose(id(1), intrinsic_region, 0).is_err());
}

#[test]
fn successor_values_are_captured_before_source_cleanup_and_destination_binding() {
    use terminal_psi::Terminator;
    let types = reconvergence_types();
    let mut machine = transferring(
        &[id(2)],
        &[id(3), id(3)],
        vec![field_argument(3), field_argument(4)],
    );
    let planned = plan(&machine, &types).unwrap();
    assert!(planned.unavailable.is_empty());
    assert_eq!(
        planned.cleanup,
        vec![
            (id(1), vec![TerminalAffineCleanupAction::RetireHome(id(1))]),
            (
                id(2),
                vec![
                    TerminalAffineCleanupAction::DiscardRoot(id(3)),
                    TerminalAffineCleanupAction::DiscardRoot(id(2))
                ]
            ),
        ]
    );
    let Terminator::Jump {
        cleanup_actions, ..
    } = &mut machine.blocks[0].terminator
    else {
        unreachable!()
    };
    *cleanup_actions = planned.cleanup[0].1.clone().into();
    let Terminator::ReturnUnit {
        cleanup_actions, ..
    } = &mut machine.blocks[1].terminator
    else {
        unreachable!()
    };
    *cleanup_actions = planned.cleanup[1].1.clone().into();
    verify(&machine, &types).unwrap();
    let Terminator::Jump {
        cleanup_actions, ..
    } = &mut machine.blocks[0].terminator
    else {
        unreachable!()
    };
    cleanup_actions.clear();
    assert!(
        verify(&machine, &types).is_err(),
        "the source's empty home still needs its own retirement"
    );

    let duplicate = transferring(
        &[id(2)],
        &[id(3), id(3)],
        vec![field_argument(3), field_argument(3)],
    );
    assert!(
        !plan(&duplicate, &types).unwrap().unavailable.is_empty(),
        "one projected owner cannot supply both parameters"
    );
    let short = transferring(&[id(2)], &[id(3), id(3)], vec![field_argument(3)]);
    assert!(plan(&short, &types).is_err());
    let mut borrowed = field_argument(3);
    borrowed.access = StructuralAccess::SharedBorrow;
    assert!(plan(&transferring(&[id(2)], &[id(3)], vec![borrowed]), &types).is_err());
    let mut borrowed_source = transferring(&[id(2)], &[id(3)], vec![field_argument(3)]);
    borrowed_source.contract.structural_parameters[0].access = StructuralAccess::SharedBorrow;
    borrowed_source.contract.structural_parameters[0].multiplicity =
        terminal_psi::StructuralMultiplicity::Unrestricted;
    assert!(matches!(
        plan(&borrowed_source, &types),
        Err(Error::Violation {
            detail: "owned extraction from borrowed storage",
            ..
        })
    ));
    let mut foreign = types.to_vec();
    let mut same_layout = foreign[2].clone();
    same_layout.id = id(4);
    same_layout.identity = terminal_psi::TerminalIdentityIndex(4);
    foreign.push(same_layout);
    assert!(
        plan(
            &transferring(&[id(2)], &[id(4)], vec![field_argument(3)]),
            &foreign
        )
        .is_err(),
        "matching bytes do not establish nominal type identity"
    );
}

fn borrowed_backedge(access: StructuralAccess) -> TerminalMachine {
    let mut machine = transferring(
        &[id(3)],
        &[id(3)],
        vec![StructuralArgument::whole(id(1), access)],
    );
    for parameter in machine
        .contract
        .structural_parameters
        .iter_mut()
        .chain(&mut machine.blocks[1].structural_parameters)
    {
        parameter.access = access;
        parameter.multiplicity = terminal_psi::StructuralMultiplicity::Unrestricted;
    }
    machine.blocks[1].terminator = terminal_psi::Terminator::Jump {
        edge: id(2),
        target: id(2),
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments: vec![StructuralArgument::whole(id(2), access)].into(),
        cleanup_actions: Vec::new().into(),
    };
    machine
}

#[test]
fn bodyless_requirements_keep_their_exact_parameter_claims() {
    let types = transfer_only_types(true);
    let mut machine = transferring(
        &[id(3)],
        &[id(3)],
        vec![StructuralArgument::whole(id(1), StructuralAccess::Owned)],
    );
    machine.blocks.clear();
    machine.block_entry_claims.clear();
    machine.structural_places.truncate(1);
    machine.contract.structural_parameters[0].multiplicity =
        terminal_psi::StructuralMultiplicity::Linear;
    let plan = analyze(
        &machine,
        &types,
        false,
        None,
        None,
        Some(claims::Mode::Publish),
    )
    .unwrap()
    .claims
    .expect("a bodyless signature still has a claim plan");
    assert_eq!(plan.entry_claims.len(), 1);
    plan.install(&mut machine).unwrap();
    let verified = analyze(
        &machine,
        &types,
        true,
        None,
        None,
        Some(claims::Mode::Verify),
    )
    .unwrap();
    assert!(verified.claims.is_some());
    assert!(machine.blocks.is_empty());

    machine.contract.entry_claims.clear();
    assert!(
        analyze(
            &machine,
            &types,
            true,
            None,
            None,
            Some(claims::Mode::Verify)
        )
        .is_err()
    );
}

#[test]
fn a_borrowed_successor_preserves_the_sources_exact_logical_claim() {
    let types = transfer_only_types(true);
    let argument = StructuralArgument::whole(id(1), StructuralAccess::Owned);
    let mut machine = transferring(&[id(3)], &[id(3)], vec![argument.clone()]);
    machine.blocks[1].structural_parameters[0].access = StructuralAccess::SharedBorrow;
    machine.blocks[1].structural_parameters[0].multiplicity =
        terminal_psi::StructuralMultiplicity::Unrestricted;
    let (mut flow, mut state) =
        claims::Flow::new(&machine, &types, claims::Mode::Publish, |_| None).unwrap();
    let original = state.clone();
    flow.successor(&mut state, &machine, id(2), std::slice::from_ref(&argument))
        .unwrap();
    assert_eq!(
        state, original,
        "a loan does not transfer its owner's claim"
    );
    assert!(flow.plan.block_entry_claims.is_empty());

    machine.blocks[1].structural_parameters[0].access = StructuralAccess::Owned;
    let (mut flow, mut state) =
        claims::Flow::new(&machine, &types, claims::Mode::Publish, |_| None).unwrap();
    flow.successor(&mut state, &machine, id(2), &[argument])
        .unwrap();
    assert_eq!(state.live().count(), 1);
    let destination = state.live().next().unwrap();
    assert_eq!(destination.place, id(2));
    assert_ne!(
        destination.identity,
        original.live().next().unwrap().identity
    );
}

#[test]
fn a_borrowed_successor_keeps_its_owned_backing_until_the_last_use() {
    use terminal_psi::{
        Block, Operation, OperationKind, OperationResult, StructuralMultiplicity, Terminator,
    };
    let types = reconvergence_types();
    let mut machine = transferring(
        &[id(3)],
        &[id(3)],
        vec![StructuralArgument::whole(
            id(1),
            StructuralAccess::SharedBorrow,
        )],
    );
    let target = &mut machine.blocks[1];
    target.structural_parameters[0].access = StructuralAccess::SharedBorrow;
    target.structural_parameters[0].multiplicity = StructuralMultiplicity::Unrestricted;
    let observation = Operation::unsuspended(
        id(1),
        OperationResult::Unit,
        OperationKind::CallUnit {
            callee: id(2),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: vec![StructuralArgument::whole(
                id(2),
                StructuralAccess::SharedBorrow,
            )]
            .into(),
            claim_transfers: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
        },
    );
    let finish = std::mem::replace(
        &mut target.terminator,
        Terminator::Jump {
            edge: id(3),
            target: id(3),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            cleanup_actions: Vec::new().into(),
        },
    );
    let mut later = Block::plain(id(3), Vec::new(), finish);
    later.operations.push(observation);
    machine.blocks.push(later);
    let checked = plan(&machine, &types).unwrap();
    assert!(
        !checked.cleanup.iter().any(|(edge, actions)| *edge == id(3)
            && actions.iter().any(|action| action.place() == id(1))),
        "the borrowed name keeps its backing in the later observation block"
    );
    assert!(checked.unavailable.is_empty());
    assert!(
        !checked.cleanup.iter().any(|(edge, actions)| *edge == id(1)
            && actions.iter().any(|action| action.place() == id(1))),
        "the source home must survive capture and successor use"
    );
    assert!(
        checked.cleanup.iter().any(|(edge, actions)| *edge == id(2)
            && actions.iter().any(|action| action.place() == id(1))),
        "the original owner is disposed after its last borrowed use"
    );
    let terminal_psi::Terminator::Jump {
        cleanup_actions, ..
    } = &mut machine.blocks[0].terminator
    else {
        unreachable!()
    };
    cleanup_actions.push(TerminalAffineCleanupAction::DiscardRoot(id(1)));
    assert!(
        verify(&machine, &types).is_err(),
        "cleanup cannot destroy a still-borrowed source home"
    );
}

#[test]
fn a_backedge_keeps_candidate_and_backing_uses_live_until_their_definition() {
    use crate::reference_ends::{Candidate, Candidates};
    use terminal_psi::{Block, Operation, OperationKind, OperationResult, Terminator};

    let mut machine = transferring(&[id(3), id(3)], &[id(3)], Vec::new());
    let jump = |edge, target, places: &[u64]| Terminator::Jump {
        edge: id(edge),
        target: id(target),
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments: places
            .iter()
            .map(|&place| StructuralArgument::whole(id(place), StructuralAccess::Owned))
            .collect(),
        cleanup_actions: Vec::new().into(),
    };
    machine.blocks[0].terminator = jump(1, 2, &[1]);
    machine.blocks[1].terminator = jump(2, 3, &[]);
    machine.blocks[1].operations.push(Operation::unsuspended(
        id(1),
        OperationResult::Scalar(terminal_psi::ValueDeclaration {
            id: id(1),
            scalar_type: semantic_vocabulary::ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            ),
            qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
            secrecy: Default::default(),
        }),
        OperationKind::BooleanConstant { value: true },
    ));
    machine
        .blocks
        .push(Block::plain(id(3), vec![], jump(3, 2, &[3])));

    // Block 3 forwards the header (place 3) back to block 2, where a new
    // binding begins. The use of place 2 in block 2 must reach block 3.
    let candidates = Candidates::from([(
        (id(2), 0),
        vec![Candidate {
            argument: StructuralArgument::whole(id(2), StructuralAccess::Owned),
        }],
    )]);
    let backing = [((id(2), 1), vec![id(2)])].into();
    let empty_types = crate::descriptor_lifetimes::StructuralTypeIndex::new(&[]);
    for (candidates, backing, live_across_loop) in [
        (None, &Default::default(), false),
        (Some(&candidates), &Default::default(), true),
        (None, &backing, true),
    ] {
        let live = live_entries(&machine, &empty_types, candidates, backing).unwrap();
        assert_eq!(live.contains(2, id(2)), live_across_loop);
        assert_eq!(live.contains(0, id(2)), live_across_loop);
        assert!(live.contains(2, id(3)));
        assert!(!live.contains(1, id(3)));
    }
}

#[test]
fn a_dead_borrowed_header_can_rejoin_a_path_that_never_entered_it() {
    use terminal_psi::{
        Block, BoundaryParameterKind, Operation, OperationKind, OperationResult, SuccessorEdge,
        Terminator, ValueDeclaration,
    };
    let types = reconvergence_types();
    let mut machine = borrowed_backedge(StructuralAccess::SharedBorrow);
    machine.contract.parameters.push(ValueDeclaration {
        id: id(1),
        scalar_type: semantic_vocabulary::ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ),
        qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
        secrecy: Default::default(),
    });
    machine
        .contract
        .parameter_order
        .insert(0, BoundaryParameterKind::Scalar);
    let edge = |raw, target, structural_arguments| SuccessorEdge {
        edge: id(raw),
        target: id(target),
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments,
        cleanup_actions: Vec::new().into(),
    };
    machine.blocks[0].terminator = Terminator::Conditional {
        condition: id(1),
        when_true: edge(
            1,
            2,
            vec![StructuralArgument::whole(
                id(1),
                StructuralAccess::SharedBorrow,
            )]
            .into(),
        )
        .into(),
        when_false: edge(2, 3, Vec::new().into()).into(),
    };
    let use_header = Operation::unsuspended(
        id(1),
        OperationResult::Unit,
        OperationKind::CallUnit {
            callee: id(2),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: vec![StructuralArgument::whole(
                id(2),
                StructuralAccess::SharedBorrow,
            )]
            .into(),
            claim_transfers: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
        },
    );
    machine.blocks[1].operations.push(use_header.clone());
    machine.blocks[1].terminator = Terminator::Jump {
        edge: id(3),
        target: id(3),
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments: Vec::new().into(),
        cleanup_actions: Vec::new().into(),
    };
    machine.blocks.push(Block::plain(
        id(3),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: id(4),
            cleanup_actions: Vec::new().into(),
        },
    ));
    let planned = plan(&machine, &types)
        .expect("the dead borrowed name is not an ownership obligation at the join");
    assert!(planned.unavailable.is_empty());
    assert!(
        planned.cleanup.is_empty(),
        "retiring a borrowed name must not discard its backing"
    );
    let mut use_header = use_header;
    use_header.id = id(2);
    machine.blocks[2].operations.push(use_header);
    assert!(
        !plan(&machine, &types)
            .expect("the joined frontier remains available for checking")
            .unavailable
            .is_empty(),
        "a path that never received the header cannot use that borrow after the join"
    );
}

#[test]
fn borrowed_block_storage_survives_a_backedge_without_becoming_owned() {
    let types = reconvergence_types();
    for access in [
        StructuralAccess::SharedBorrow,
        StructuralAccess::MutableBorrow,
        StructuralAccess::WriteOnlyBorrow,
    ] {
        let mut machine = borrowed_backedge(access);
        let checked = verify(&machine, &types).unwrap();
        assert!(checked.unavailable.is_empty());
        assert!(
            checked.cleanup.is_empty(),
            "borrowed storage is never an owned cleanup obligation"
        );
        let terminal_psi::Terminator::Jump {
            cleanup_actions, ..
        } = &mut machine.blocks[1].terminator
        else {
            unreachable!()
        };
        cleanup_actions.push(TerminalAffineCleanupAction::RetireHome(id(2)));
        assert!(
            verify(&machine, &types).is_err(),
            "a backedge cannot dispose its borrowed referent"
        );
    }
}

#[test]
fn borrowed_successors_cannot_strengthen_actual_access_even_for_copyable_storage() {
    for copyable in [false, true] {
        let mut types = reconvergence_types();
        // Use one empty record so copy permission has no nested premise.
        for declaration in &mut types {
            declaration.multiplicity = if copyable {
                terminal_psi::StructuralMultiplicity::Unrestricted
            } else {
                terminal_psi::StructuralMultiplicity::Affine
            };
        }
        let original = borrowed_backedge(StructuralAccess::SharedBorrow);
        assert!(verify(&original, &types).unwrap().unavailable.is_empty());
        for forged in [StructuralAccess::MutableBorrow, StructuralAccess::Owned] {
            let mut machine = original.clone();
            let terminal_psi::Terminator::Jump {
                structural_arguments,
                ..
            } = &mut machine.blocks[1].terminator
            else {
                unreachable!()
            };
            structural_arguments[0].access = forged;
            assert!(
                matches!(verify(&machine, &types), Err(Error::Malformed { .. })),
                "the destination header cannot grant {forged:?} to a shared source"
            );
        }
    }
}

#[test]
fn borrowed_address_names_and_their_contained_descriptors_have_independent_liveness() {
    use terminal_psi::{Operation, OperationKind, OperationResult, Terminator};
    let mut types = reconvergence_types();
    let mut machine = borrowed_backedge(StructuralAccess::MutableBorrow);
    machine.blocks[1].operations.push(Operation::unsuspended(
        id(1),
        OperationResult::Unit,
        OperationKind::CallUnit {
            callee: id(2),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: vec![StructuralArgument::whole(
                id(2),
                StructuralAccess::MutableBorrow,
            )]
            .into(),
            claim_transfers: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
        },
    ));
    let forwarding = machine.blocks[1].terminator.clone();
    machine.blocks[1].terminator = Terminator::ReturnUnit {
        edge: id(2),
        cleanup_actions: Vec::new().into(),
    };
    let names = borrowed_address_liveness(&machine, &types).unwrap();
    assert!(names.is_address_header(id(2)));
    assert_eq!(names.is_live(id(2), (id(2), 0)), Some(true));
    assert_eq!(names.is_live(id(2), (id(2), 1)), Some(false));
    assert_eq!(names.is_live(id(2), (id(99), 0)), None);
    assert_eq!(names.is_live(id(2), (id(2), 2)), None);
    assert!(borrowed_address_liveness(&machine, &types[..2]).is_err());
    let mut foreign = machine.clone();
    foreign.blocks[1].structural_parameters[0].place = id(u64::MAX);
    assert!(borrowed_address_liveness(&foreign, &types).is_err());
    foreign.blocks[1].structural_parameters[0].place = id(1);
    assert!(borrowed_address_liveness(&foreign, &types).is_err());
    machine.blocks[1].terminator = forwarding;
    let names = borrowed_address_liveness(&machine, &types).unwrap();
    assert_eq!(names.is_live(id(2), (id(2), 1)), Some(true));
    types[2].shape = StructuralTypeShape::Reference {
        referent: id(2),
        access: StructuralAccess::SharedBorrow,
    };
    let cells = borrowed_address_liveness(&machine, &types).unwrap();
    assert!(!cells.is_address_header(id(2)));
    types[2].shape = types[0].shape.clone();
    types[1].shape = StructuralTypeShape::Reference {
        referent: id(1),
        access: StructuralAccess::SharedBorrow,
    };
    types[1].multiplicity = terminal_psi::StructuralMultiplicity::Unrestricted;
    let contained = borrowed_address_liveness(&machine, &types).unwrap();
    assert!(contained.is_address_header(id(2)));
    let inventory = crate::descriptor_results::DescriptorSlotKind::BorrowedStorage
        .owned_inventory(&types, id(2), types[2].id)
        .unwrap();
    assert!(!inventory.slots.is_empty());
    assert!(inventory.slots.iter().all(|slot| !slot.path.is_empty()));
}

#[test]
fn a_byte_element_successor_keeps_its_actual_scalar_and_access() {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    use terminal_psi::{ByteSequenceCarrier, StructuralMultiplicity};

    let mut types = reconvergence_types();
    types[0].shape = StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
        capacity: 2,
        access: Some(StructuralAccess::SharedBorrow),
    });
    for (declaration, bits) in types[1..].iter_mut().zip([8, 16]) {
        declaration.shape = StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, bits).unwrap(),
        ));
        declaration.multiplicity = StructuralMultiplicity::Unrestricted;
    }
    let mut machine = borrowed_backedge(StructuralAccess::SharedBorrow);
    machine.contract.structural_parameters[0].structural_type = id(1);
    machine.blocks[1].structural_parameters[0].structural_type = id(2);
    let arguments = [StructuralArgument {
        place: id(1),
        path: vec![StructuralPathSegment::FixedIndex(0)].into(),
        access: StructuralAccess::SharedBorrow,
    }];
    let contracts = [Some((
        id(1),
        StructuralMultiplicity::Unrestricted,
        StructuralAccess::SharedBorrow,
        None,
    ))];
    let type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    validate_successor(&machine, &type_index, &contracts, id(2), &arguments, None)
        .expect("the byte projection is the actual unqualified u8 scalar");
    machine.blocks[1].structural_parameters[0].structural_type = id(3);
    assert!(
        validate_successor(&machine, &type_index, &contracts, id(2), &arguments, None).is_err(),
        "a byte address cannot become a u16 address from the destination header"
    );
    machine.blocks[1].structural_parameters[0].structural_type = id(2);
    machine.blocks[1].structural_parameters[0].access = StructuralAccess::MutableBorrow;
    let mut exclusive = arguments;
    exclusive[0].access = StructuralAccess::MutableBorrow;
    assert!(
        validate_successor(&machine, &type_index, &contracts, id(2), &exclusive, None).is_err(),
        "a matching scalar type cannot strengthen the source view's permission"
    );
}

#[test]
fn a_successor_keeps_the_transferred_field_out_of_its_sources_disposal() {
    let types = reconvergence_types();
    let planned = plan(
        &transferring(&[id(2)], &[id(3)], vec![field_argument(3)]),
        &types,
    )
    .unwrap();
    assert!(planned.unavailable.is_empty());
    assert_eq!(
        planned.cleanup,
        vec![
            (
                id(1),
                vec![
                    TerminalAffineCleanupAction::DiscardResidual(
                        terminal_psi::StructuralAffineDiscard {
                            place: id(1),
                            path: field_argument(4).path.to_vec(),
                            structural_type: id(3),
                        }
                    ),
                    TerminalAffineCleanupAction::RetireHome(id(1))
                ]
            ),
            (id(2), vec![TerminalAffineCleanupAction::DiscardRoot(id(2))]),
        ]
    );
}

#[test]
fn a_backedge_captures_both_swapped_owners_before_rebinding_their_names() {
    use terminal_psi::{Block, BoundaryParameterKind, SuccessorEdge, Terminator, ValueDeclaration};
    let types = reconvergence_types();
    let mut machine = transferring(
        &[id(3), id(3)],
        &[id(3), id(3)],
        vec![
            StructuralArgument::whole(id(1), StructuralAccess::Owned),
            StructuralArgument::whole(id(2), StructuralAccess::Owned),
        ],
    );
    machine.contract.parameters.push(ValueDeclaration {
        id: id(1),
        scalar_type: semantic_vocabulary::ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ),
        qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
        secrecy: Default::default(),
    });
    machine
        .contract
        .parameter_order
        .insert(0, BoundaryParameterKind::Scalar);
    let edge = |raw, target, structural_arguments| SuccessorEdge {
        edge: id(raw),
        target: id(target),
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments,
        cleanup_actions: Vec::new().into(),
    };
    machine.blocks[1].terminator = Terminator::Conditional {
        condition: id(1),
        when_true: edge(
            2,
            2,
            vec![
                StructuralArgument::whole(id(4), StructuralAccess::Owned),
                StructuralArgument::whole(id(3), StructuralAccess::Owned),
            ]
            .into(),
        )
        .into(),
        when_false: edge(3, 3, Vec::new().into()).into(),
    };
    machine.blocks.push(Block::plain(
        id(3),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: id(4),
            cleanup_actions: Vec::new().into(),
        },
    ));
    let planned = plan(&machine, &types).unwrap();
    assert!(planned.unavailable.is_empty());
    assert_eq!(
        planned.cleanup,
        vec![(
            id(3),
            vec![
                TerminalAffineCleanupAction::DiscardRoot(id(4)),
                TerminalAffineCleanupAction::DiscardRoot(id(3))
            ]
        )]
    );
    let Terminator::Conditional { when_true, .. } = &mut machine.blocks[1].terminator else {
        unreachable!()
    };
    when_true.structural_arguments[1] = when_true.structural_arguments[0].clone();
    assert!(!plan(&machine, &types).unwrap().unavailable.is_empty());
}

fn field(raw: u64) -> Segment {
    Segment::Field(StructuralFieldId::new(raw).unwrap())
}

#[test]
fn availability_is_owned_by_the_region_not_its_scalar_leaves() {
    let mut pool = RegionPool::default();
    let mut value = RegionHandle::WHOLE_AVAILABLE;
    assert!(pool.available_static(value, &[]));
    value = pool.set_static(value, &[], false);
    assert!(
        !pool.available_static(value, &[]),
        "a moved empty value is still moved"
    );
}

#[test]
fn fixed_window_requires_each_selected_element_to_be_available() {
    let mut pool = RegionPool::default();
    let window = [
        AffineSegment::Static(field(1)),
        AffineSegment::Window { start: 1, end: 3 },
    ];
    let index = |i| [field(1), Segment::FixedIndex(i)];
    let mut record = RegionHandle::WHOLE_AVAILABLE;
    record = pool.set_static(record, &index(3), false);
    assert!(pool.available_with(record, &window, &mut static_index_relation));
    record = pool.set_static(record, &index(2), false);
    assert!(!pool.available_with(record, &window, &mut static_index_relation));

    let mut record = RegionHandle::WHOLE_VACANT;
    record = pool.set_static(record, &index(1), true);
    assert!(!pool.available_with(record, &window, &mut static_index_relation));
    record = pool.set_static(record, &index(2), true);
    assert!(
        !pool.available_with(record, &window, &mut static_index_relation),
        "the enclosing array must be established"
    );

    let mut record = RegionHandle::WHOLE_AVAILABLE;
    record = pool.set_with(
        record,
        &[
            AffineSegment::Static(field(1)),
            AffineSegment::RuntimeIndex(id(1)),
        ],
        false,
        &mut static_index_relation,
    );
    assert!(!pool.available_with(record, &window, &mut static_index_relation));
}

#[test]
fn reading_a_sum_tag_after_moving_a_payload_still_requires_the_sum_itself() {
    let mut pool = RegionPool::default();
    let sum = [field(1)];
    let payload = [field(1), Segment::Case(id(1)), field(2)];
    let sibling = [field(1), Segment::Case(id(1)), field(3)];
    let mut record = RegionHandle::WHOLE_AVAILABLE;
    record = pool.set_static(record, &payload, false);
    assert!(pool.tag_available_static(record, &sum));
    assert!(!pool.available_static(record, &sum));
    assert!(!pool.available_static(record, &payload));
    assert!(pool.available_static(record, &sibling));

    record = pool.set_static(record, &sum, false);
    assert!(!pool.tag_available_static(record, &sum));
    record = pool.set_static(record, &payload, true);
    assert!(!pool.tag_available_static(record, &sum));
    record = pool.set_static(record, &sum, true);
    assert!(pool.tag_available_static(record, &sum));
}

#[test]
fn a_qualified_payload_survives_only_in_its_selected_case() {
    let mut pool = RegionPool::default();
    let outer = [field(1)];
    let inner = [field(1), Segment::Case(id(1)), field(2)];
    let payload = [inner.as_slice(), &[Segment::Case(id(2)), field(3)]].concat();
    let mut held = RegionHandle::WHOLE_AVAILABLE;
    let active = |prefix: &[Segment]| {
        if prefix == outer {
            Ok(id(1))
        } else {
            assert_eq!(prefix, inner);
            Ok(id(2))
        }
    };
    assert!(pool.qualification_survives(held, &payload, active).unwrap());
    assert!(
        !pool
            .qualification_survives(held, &payload, |_| Ok(id(3)))
            .unwrap()
    );
    assert!(
        pool.qualification_survives(held, &payload, |_| Err(Error::malformed("unknown case")))
            .is_err()
    );
    held = pool.set_static(held, &inner, false);
    assert!(
        !pool
            .qualification_survives(held, &payload, |_| panic!("the qualified ancestor moved"))
            .unwrap()
    );
}

#[test]
fn partial_moves_preserve_siblings_and_exact_replacement_restores_the_parent() {
    let mut pool = RegionPool::default();
    let mut value = RegionHandle::WHOLE_AVAILABLE;
    value = pool.set_static(value, &[field(1), field(2)], false);
    assert!(!pool.available_static(value, &[]));
    assert!(!pool.available_static(value, &[field(1)]));
    assert!(pool.available_static(value, &[field(1), field(3)]));
    assert!(pool.available_static(value, &[field(4)]));
    let mut vacancies = Vec::new();
    pool.vacancies(value, &mut Vec::new(), &mut vacancies);
    assert_eq!(vacancies, [static_path(&[field(1), field(2)])]);
    value = pool.set_static(value, &[field(1), field(2)], true);
    assert_eq!(value, RegionHandle::WHOLE_AVAILABLE);
}

#[test]
fn a_join_owns_only_what_every_arrival_still_owns() {
    let mut pool = RegionPool::default();
    let moved_a = pool.set_static(RegionHandle::WHOLE_AVAILABLE, &[field(1)], false);
    let moved_b = pool.set_static(RegionHandle::WHOLE_AVAILABLE, &[field(2)], false);
    let joined = pool.intersection(moved_a, moved_b);
    assert!(!pool.available_static(joined, &[field(1)]));
    assert!(!pool.available_static(joined, &[field(2)]));
    assert!(pool.available_static(joined, &[field(3)]));
    let reversed = pool.intersection(moved_b, moved_a);
    assert!(pool.eq_handles(joined, reversed));
    let with_whole = pool.intersection(RegionHandle::WHOLE_AVAILABLE, moved_a);
    assert!(pool.eq_handles(with_whole, moved_a));
    let mut vacancies = Vec::new();
    pool.vacancies(joined, &mut Vec::new(), &mut vacancies);
    assert_eq!(
        vacancies,
        [static_path(&[field(1)]), static_path(&[field(2)])]
    );
}

#[test]
fn a_component_partition_keeps_fields_live_without_recreating_the_wrapper() {
    let mut pool = RegionPool::default();
    let field = |raw| Segment::Field(id(raw));
    let mut region = RegionHandle::WHOLE_AVAILABLE;
    region = pool.partition(region, &[]);
    assert!(!pool.available_static(region, &[]));
    assert!(pool.available_static(region, &[field(1)]));
    region = pool.set_static(region, &[field(1)], false);
    assert!(!pool.available_static(region, &[field(1)]));
    assert!(pool.available_static(region, &[field(2)]));
    let mut vacancies = Vec::new();
    pool.vacancies(region, &mut Vec::new(), &mut vacancies);
    assert_eq!(vacancies, [static_path(&[field(1)])]);
    region = pool.set_static(region, &[field(1)], true);
    assert!(!pool.available_static(region, &[]));
    assert!(pool.available_static(region, &[field(1)]));
    assert_eq!(pool.mode(region), Mode::Components);
    assert_eq!(pool.partition_count(region), 1);
    assert!(!pool.same_partitions(region, RegionHandle::WHOLE_AVAILABLE));
    let active = vec![id(1)];
    assert!(
        WorkState {
            erased_sources: Default::default(),
            regions: vec![region],
            active: active.clone(),
            claims: Default::default(),
            residents: Default::default(),
            ..WorkState::default()
        }
        .meet_in(
            &WorkState {
                erased_sources: Default::default(),
                regions: vec![RegionHandle::WHOLE_AVAILABLE],
                active,
                claims: Default::default(),
                residents: Default::default(),
                ..WorkState::default()
            },
            &mut pool,
        )
        .is_err()
    );
}

#[test]
fn inline_borrowed_component_cleanup_requires_the_declared_carrier() {
    let descriptor = terminal_psi::ByteSequenceCarrier::BoundedView {
        capacity: 2,
        access: Some(StructuralAccess::SharedBorrow),
    };
    let mut types = reconvergence_types();
    types[1].shape = StructuralTypeShape::ByteSequence(descriptor);
    for carrier in [Some(id(2)), None, Some(id(3))] {
        let StructuralTypeShape::Record { fields, .. } = &mut types[0].shape else {
            unreachable!()
        };
        fields.truncate(1);
        fields[0].field_type = terminal_psi::StructuralFieldType::ByteSequence(descriptor);
        fields[0].inline_carrier = carrier;
        let path = vec![StructuralPathSegment::Field(fields[0].identity)];
        let index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
        let mut analysis = owned_analysis(&index);
        let region = analysis
            .regions
            .partition(RegionHandle::WHOLE_AVAILABLE, &[]);
        let mut actions = Vec::new();
        let result = analysis.dispose_components(id(1), id(1), region, Vec::new(), 1, &mut actions);
        if carrier == Some(id(2)) {
            result.unwrap();
            assert_eq!(
                actions,
                [TerminalAffineCleanupAction::DiscardResidual(
                    terminal_psi::StructuralAffineDiscard {
                        place: id(1),
                        path,
                        structural_type: id(2)
                    }
                )]
            );
        } else {
            assert!(result.is_err());
            assert!(actions.is_empty());
        }
    }
}

#[test]
fn ended_nominal_wrapper_disposes_only_remaining_components_in_reverse_order() {
    let mut types = reconvergence_types();
    types[0].nominal_cleanup = Some(terminal_psi::NominalCleanupSelection {
        declaration: terminal_psi::NominalDeclarationIdentity::new(types[0].identity),
        cleanup_machine: Some(id(9)),
        authorized_consumers: vec![id(9)],
    });
    types[0].no_code_affine_cleanup = false;
    types[0].descriptor_cleanup = false;
    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    let mut region = analysis
        .regions
        .partition(RegionHandle::WHOLE_AVAILABLE, &[]);
    assert_eq!(
        analysis.dispose(id(1), region, 2).unwrap(),
        vec![
            TerminalAffineCleanupAction::DiscardResidual(terminal_psi::StructuralAffineDiscard {
                place: id(1),
                path: vec![StructuralPathSegment::Field(
                    types[0].shape.direct_fields().unwrap()[1].identity
                )],
                structural_type: id(2),
            }),
            TerminalAffineCleanupAction::DiscardResidual(terminal_psi::StructuralAffineDiscard {
                place: id(1),
                path: vec![StructuralPathSegment::Field(
                    types[0].shape.direct_fields().unwrap()[0].identity
                )],
                structural_type: id(2),
            }),
            TerminalAffineCleanupAction::RetireHome(id(1)),
        ]
    );
    assert!(analysis.dispose(id(1), region, 1).is_err());
    region = analysis
        .regions
        .set_static(region, &[Segment::Field(id(2))], false);
    let disposal = analysis.dispose(id(1), region, 1).unwrap();
    assert!(
        matches!(disposal.as_slice(), [TerminalAffineCleanupAction::DiscardResidual(discard), TerminalAffineCleanupAction::RetireHome(_)] if discard.path == [StructuralPathSegment::Field(types[0].shape.direct_fields().unwrap()[0].identity)])
    );
    assert!(
        analysis
            .dispose(id(1), RegionHandle::WHOLE_AVAILABLE, 1)
            .is_err(),
        "an intact wrapper requires its actual selected target, never a forged no-code discard"
    );
}

pub(super) fn reconvergence_types() -> [StructuralTypeDeclaration; 3] {
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralRecordStorage,
        StructuralTypeShape, TerminalIdentityIndex,
    };

    let member = |raw, child| StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        id: StructuralFieldId::new(raw).unwrap(),
        identity: TerminalIdentityIndex(raw as u32),
        relevance: BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(StructuralTypeId::new(child).unwrap()),
        storage: None,
        inline_carrier: None,
    };
    let record = |raw, fields| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id: StructuralTypeId::new(raw).unwrap(),
        identity: TerminalIdentityIndex(raw as u32),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        quotient_carrier: None,
        scalar_restriction: None,
        requires: Vec::new(),
        shape: StructuralTypeShape::Record {
            fields,
            storage: StructuralRecordStorage::Packed,
        },
    };
    [
        record(1, vec![member(1, 2), member(2, 2)]),
        record(2, vec![member(3, 3), member(4, 3)]),
        record(3, Vec::new()),
    ]
}

pub(super) fn owned_analysis<'a>(
    type_index: &'a crate::descriptor_lifetimes::StructuralTypeIndex<'a>,
) -> Analysis<'a> {
    let types = type_index.types();
    Analysis {
        module: None,
        fences: None,
        types,
        type_index,
        dispositions: permissions::DispositionTable::from_dense(vec![Some(true); types.len()]),
        regions: RegionPool::default(),
        placed_transfers: false,
        resolving_formations: Vec::new(),
        borrowed_roots: Vec::new(),
        lent_window_roots: Vec::new(),
        borrowed_headers: Vec::new(),
        borrowed_roots_bits: Vec::new(),
        lent_window_roots_bits: Vec::new(),
        borrowed_headers_bits: Vec::new(),
        roots: vec![Some(Root {
            lexical_cleanup: false,
            structural_type: StructuralTypeId::new(1).unwrap(),
            owned: true,
            affine: true,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            whole_restoration: WholeRestorationContract::PLAIN,
            decomposition: Decomposition::Plain,
            parameter: false,
            exclusive: false,
            last_unavailable: None,
        })],
        plan: Plan::default(),
        index_relations: None,
        verify_stores: false,
        references: None,
        body: None,
        body_view: BodyView::Blocks(&[]),
        module_bodies: ModuleBodies::Blocks,
        residences: Vec::new(),
        position: None,
        successor: None,
        reference_candidates: None,
        claim_flow: None,
        assembly_disposed_parameters: IdSet::default(),
        must_effect_out: Vec::new(),
        scratch_selectors: Vec::new(),
        edge_explicit_retirements: ::arena::EpochMarks::new(0),
        assembly_disposed_scratch: Vec::new(),
    }
}

#[test]
fn an_invalid_last_use_path_keeps_its_scheduled_operation() {
    use terminal_psi::{Operation, OperationKind, OperationResult};

    let types = reconvergence_types();
    let place = id(1);
    let operation = id(1);
    let mut machine = transferring(&[id(1)], &[], Vec::new());
    let block = machine.entry;
    machine.blocks[0].operations.push(Operation::unsuspended(
        operation,
        OperationResult::Unit,
        OperationKind::ReleaseReference {
            source: place,
            path: Vec::new(),
        },
    ));
    let argument = StructuralArgument {
        place,
        path: vec![StructuralPathSegment::FixedIndex(7)].into(),
        access: StructuralAccess::Owned,
    };
    let candidates = crate::reference_ends::Candidates::from([(
        (block, 0),
        vec![crate::reference_ends::Candidate { argument }],
    )]);
    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    analysis.reference_candidates = Some(&candidates);
    let state = WorkState {
        erased_sources: Default::default(),
        regions: vec![RegionHandle::WHOLE_AVAILABLE],
        active: vec![place],
        claims: Default::default(),
        residents: Default::default(),
        ..WorkState::default()
    };
    let live = LiveBits::empty_for_blocks(0);
    let result = analysis.walk(
        &machine,
        block,
        state,
        &live,
        false,
        FrontierPass::CheckStraightLine,
    );
    assert!(matches!(result, Err(Error::Unsupported {
        detail: "affine projection outside the static structural vocabulary",
        site: Some(Site::Operation(at)),
    }) if at == operation));
}

#[test]
fn a_reference_release_consumes_only_the_owned_descriptor() {
    use terminal_psi::{
        Operation, OperationKind, OperationResult, StructuralTypeShape,
        TerminalIdentityIndex as Identity,
    };
    let mut types = reconvergence_types();
    types[1].shape = StructuralTypeShape::Reference {
        referent: StructuralTypeId::new(3).unwrap(),
        access: StructuralAccess::MutableBorrow,
    };
    let place = PlaceId::new(1).unwrap();
    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    let mut state = WorkState {
        erased_sources: Default::default(),
        regions: vec![RegionHandle::WHOLE_AVAILABLE],
        active: vec![place],
        claims: Default::default(),
        residents: Default::default(),
        ..WorkState::default()
    };
    let release = Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Unit,
        OperationKind::ReleaseReference {
            source: place,
            path: vec![StructuralPathSegment::Field(Identity(1))],
        },
    );
    analysis.operation(&mut state, &release, true).unwrap();
    let region = state.regions[0];
    assert!(region.is_some());
    assert!(!analysis.regions.available_static(region, &[field(1)]));
    assert!(analysis.regions.available_static(region, &[field(2)]));
    assert_eq!(
        analysis.dispose(place, region, 1).unwrap(),
        [
            TerminalAffineCleanupAction::DiscardResidual(terminal_psi::StructuralAffineDiscard {
                place,
                path: vec![StructuralPathSegment::Field(Identity(2))],
                structural_type: StructuralTypeId::new(2).unwrap(),
            }),
            TerminalAffineCleanupAction::RetireHome(place),
        ]
    );
    let mut repeated = release.clone();
    repeated.id = OperationId::new(2).unwrap();
    analysis.operation(&mut state, &repeated, true).unwrap();
    assert!(
        matches!(analysis.plan.unavailable.as_slice(), [Unavailable {site: Site::Operation(id), place: found, ..}]
        if *id == repeated.id && *found == place)
    );
    let borrowed_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut borrowed = owned_analysis(&borrowed_type_index);
    borrowed.roots[0].as_mut().unwrap().owned = false;
    let mut borrowed_state = WorkState {
        erased_sources: Default::default(),
        regions: vec![RegionHandle::WHOLE_AVAILABLE],
        active: Vec::new(),
        claims: Default::default(),
        residents: Default::default(),
        ..WorkState::default()
    };
    let before = borrowed_state.clone();
    assert!(matches!(
        borrowed.operation(&mut borrowed_state, &release, true),
        Err(Error::Violation {
            detail: "owned extraction from borrowed storage",
            ..
        })
    ));
    assert_eq!(borrowed_state, before);
}

#[test]
fn partitioned_linear_wrappers_keep_remaining_component_dispositions() {
    let mut declarations = reconvergence_types();
    declarations[0].multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    declarations[0].owns_linear_claim = true;
    declarations[0].no_code_affine_cleanup = false;
    declarations[0].descriptor_cleanup = false;
    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&declarations);
    let mut analysis = owned_analysis(&analysis_type_index);
    analysis.roots[0].as_mut().unwrap().multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    analysis.dispositions.fill(None);
    prepare_disposition(
        &declarations,
        None,
        id(1),
        analysis.dispositions.as_dense_mut(),
        &mut vec![permissions::DispositionState::default(); declarations.len()],
    )
    .unwrap();
    let partitioned = analysis
        .regions
        .partition(RegionHandle::WHOLE_AVAILABLE, &[]);
    let actions = analysis.dispose(id(1), partitioned, 8).unwrap();
    assert!(matches!(
        actions.last(),
        Some(TerminalAffineCleanupAction::RetireHome(_))
    ));
    assert!(
        actions
            .iter()
            .any(|action| matches!(action, TerminalAffineCleanupAction::DiscardResidual(_))),
        "a linear wrapper must still clean its surviving affine fields"
    );
    assert!(
        analysis
            .dispose(id(1), RegionHandle::WHOLE_AVAILABLE, 8)
            .is_err(),
        "an intact intrinsic wrapper still needs its explicit consuming pattern"
    );

    declarations[0].owns_linear_claim = false;
    declarations[1].multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    declarations[1].owns_linear_claim = true;
    declarations[1].no_code_affine_cleanup = false;
    declarations[1].descriptor_cleanup = false;
    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&declarations);
    let mut analysis = owned_analysis(&analysis_type_index);
    analysis.roots[0].as_mut().unwrap().multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    analysis.dispositions.fill(None);
    prepare_disposition(
        &declarations,
        None,
        id(1),
        analysis.dispositions.as_dense_mut(),
        &mut vec![permissions::DispositionState::default(); declarations.len()],
    )
    .unwrap();
    assert!(
        analysis.dispose(id(1), partitioned, 8).is_err(),
        "partitioning the parent cannot silently consume an intact linear child"
    );
}

#[test]
fn a_qualification_belongs_to_the_reference_backing_only_after_dereference() {
    use terminal_psi::{StructuralPathSegment as Step, TerminalIdentityIndex};

    let mut types = reconvergence_types();
    types[1].shape = StructuralTypeShape::Reference {
        referent: id(3),
        access: StructuralAccess::MutableBorrow,
    };
    let field = Step::Field(TerminalIdentityIndex(1));
    let inline = owned_qualification_region(types.iter(), id(1), std::slice::from_ref(&field));
    assert_eq!(inline, Some(Some(vec![Segment::Field(id(1))])));
    assert_eq!(
        owned_qualification_region(types.iter(), id(1), &[field.clone(), Step::Referent]),
        None,
    );

    // A malformed route cannot exempt an inline qualification from conservation.
    assert_eq!(
        owned_qualification_region(types.iter(), id(1), &[Step::Referent, field]),
        Some(None),
    );
}

#[test]
fn nominal_reference_components_end_only_after_the_wrapper_is_decomposed() {
    use terminal_psi::{Operation, OperationKind, OperationResult, TerminalIdentityIndex};

    let mut types = reconvergence_types();
    types[0].nominal_cleanup = Some(terminal_psi::NominalCleanupSelection {
        declaration: terminal_psi::NominalDeclarationIdentity::new(types[0].identity),
        cleanup_machine: Some(id(9)),
        authorized_consumers: vec![id(9)],
    });
    types[1].shape = StructuralTypeShape::Reference {
        referent: id(3),
        access: StructuralAccess::MutableBorrow,
    };
    let place = id(1);
    let at = (id(1), 0);
    let release = Operation::unsuspended(
        id(1),
        OperationResult::Unit,
        OperationKind::ReleaseReference {
            source: place,
            path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(1))],
        },
    );
    let candidates = crate::reference_ends::Candidates::from([(
        at,
        vec![crate::reference_ends::Candidate {
            argument: StructuralArgument {
                place,
                path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(1))].into(),
                access: StructuralAccess::Owned,
            },
        }],
    )]);
    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    analysis.reference_candidates = Some(&candidates);
    let mut state = WorkState {
        erased_sources: Default::default(),
        regions: vec![RegionHandle::WHOLE_AVAILABLE],
        active: vec![place],
        claims: Default::default(),
        residents: Default::default(),
        ..WorkState::default()
    };
    let before = state.clone();
    analysis
        .end_references(&mut state, at, Site::Operation(release.id))
        .unwrap();
    assert_eq!(
        state, before,
        "automatic release must retain the intact wrapper"
    );
    assert!(analysis.plan.reference_ends.is_empty());
    assert!(matches!(
        analysis.operation(&mut state, &release, true),
        Err(Error::Violation {
            detail: "reference release crosses an intact nominal wrapper",
            ..
        })
    ));
    assert_eq!(
        state, before,
        "forged explicit release must not vacate a field"
    );

    // The validated decomposition transition leaves the component values
    // at this same home; their ordinary reference closure then applies.
    state.regions[0] = analysis.regions.partition(state.regions[0], &[]);
    let mut automatic = state.clone();
    analysis
        .end_references(&mut automatic, at, Site::Operation(release.id))
        .unwrap();
    assert_eq!(analysis.plan.reference_ends.len(), 1);
    analysis.operation(&mut state, &release, true).unwrap();
    assert!(state.eq_in(&automatic, &analysis.regions));
    let region = state.regions[0];
    assert_eq!(analysis.regions.mode(region), Mode::Components);
    assert!(!analysis.regions.available_static(region, &[field(1)]));
    assert!(analysis.regions.available_static(region, &[field(2)]));
    assert!(!analysis.regions.available_static(region, &[]));
}

#[test]
fn a_reference_observation_needs_its_descriptor_without_owning_its_backing() {
    use terminal_psi::{StructuralTypeShape, TerminalIdentityIndex as Identity};

    let mut types = reconvergence_types();
    types[0].shape = StructuralTypeShape::Reference {
        referent: StructuralTypeId::new(2).unwrap(),
        access: StructuralAccess::MutableBorrow,
    };
    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    let place = PlaceId::new(1).unwrap();
    let site = Site::Operation(OperationId::new(1).unwrap());
    let mut state = WorkState {
        erased_sources: Default::default(),
        regions: vec![RegionHandle::WHOLE_AVAILABLE],
        active: vec![place],
        claims: Default::default(),
        residents: Default::default(),
        ..WorkState::default()
    };
    let mut argument = StructuralArgument {
        place,
        path: vec![
            StructuralPathSegment::Referent,
            StructuralPathSegment::Field(Identity(3)),
        ]
        .into(),
        access: StructuralAccess::SharedBorrow,
    };
    assert_eq!(
        analysis.observed(place, &argument.path).unwrap(),
        (vec![], false)
    );
    let original = state.clone();
    analysis
        .argument(&mut state, &argument, site, true)
        .unwrap();
    assert_eq!(state, original, "a borrow cannot move referenced storage");
    assert!(analysis.plan.unavailable.is_empty());

    argument.access = StructuralAccess::Owned;
    assert!(matches!(
        analysis.argument(&mut state, &argument, site, true),
        Err(Error::Unsupported { .. })
    ));
    assert_eq!(state, original);
    argument.path[1] = StructuralPathSegment::Field(Identity(999));
    assert!(analysis.observed(place, &argument.path).is_err());

    argument.path[1] = StructuralPathSegment::Field(Identity(3));
    argument.access = StructuralAccess::SharedBorrow;
    state.regions[0] = RegionHandle::NONE;
    analysis
        .argument(&mut state, &argument, site, true)
        .unwrap();
    assert!(
        matches!(analysis.plan.unavailable.as_slice(), [Unavailable { site: found, place: found_place, .. }]
        if *found == site && *found_place == place)
    );
    assert!(
        state.regions[0].is_none(),
        "observation cannot revive a moved descriptor"
    );
}

#[test]
fn a_partly_moved_arrival_discards_only_the_nested_remainder_at_a_join() {
    use terminal_psi::{StructuralPathSegment, TerminalIdentityIndex};
    // One arrival transferred selected.first; the other transferred
    // selected whole. Equalizing their retained owner must discard only
    // selected.second, leaving the sibling subtree and moved value alone.
    let types = reconvergence_types();
    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    let partial =
        analysis
            .regions
            .set_static(RegionHandle::WHOLE_AVAILABLE, &[field(1), field(3)], false);
    let whole = analysis
        .regions
        .set_static(RegionHandle::WHOLE_AVAILABLE, &[field(1)], false);
    let place = PlaceId::new(1).unwrap();
    let actions = analysis
        .equalize(place, partial, whole, 1)
        .expect("the partial arrival has one exact no-code residual");
    assert_eq!(
        actions,
        [TerminalAffineCleanupAction::DiscardResidual(
            terminal_psi::StructuralAffineDiscard {
                place,
                path: vec![
                    StructuralPathSegment::Field(TerminalIdentityIndex(1)),
                    StructuralPathSegment::Field(TerminalIdentityIndex(4)),
                ],
                structural_type: StructuralTypeId::new(3).unwrap(),
            },
        )]
    );
    assert!(analysis.equalize(place, partial, whole, 0).is_err());
    assert!(
        analysis
            .equalize(place, whole, whole, 0)
            .unwrap()
            .is_empty()
    );
}

#[test]
fn reconvergence_scopes_keep_reverse_declaration_order_across_regions() {
    use terminal_psi::{
        StructuralPathSegment as Path, StructuralTypeShape, TerminalIdentityIndex as Identity,
    };
    let mut types = reconvergence_types();
    let StructuralTypeShape::Record { fields, .. } = &mut types[0].shape else {
        unreachable!()
    };
    let mut third = fields[1].clone();
    third.id = StructuralFieldId::new(5).unwrap();
    fields[0].identity = Identity(9);
    fields[1].identity = Identity(2);
    third.identity = Identity(5);
    fields.push(third);
    let moved = vec![vec![Path::Field(Identity(9)), Path::Field(Identity(3))]];
    let mut scopes: Vec<_> = [9, 2, 5]
        .map(|identity| vec![Path::Field(Identity(identity))])
        .into_iter()
        .collect();
    scopes.sort_unstable();
    let root = StructuralTypeId::new(1).unwrap();
    let residuals =
        crate::partial_affine_residuals_in_regions(&types, root, &moved, &scopes, 3).unwrap();
    assert_eq!(
        residuals
            .iter()
            .map(|(path, ty)| (path.clone(), ty.get()))
            .collect::<Vec<_>>(),
        [
            (vec![Path::Field(Identity(5))], 2),
            (vec![Path::Field(Identity(2))], 2),
            (vec![Path::Field(Identity(9)), Path::Field(Identity(4))], 3),
        ]
    );
    assert!(crate::partial_affine_residuals_in_regions(&types, root, &moved, &scopes, 2).is_none());
    let sibling = vec![vec![Path::Field(Identity(2))]];
    assert_eq!(
        crate::partial_affine_residuals_in_regions(&types, root, &moved, &sibling, 1).unwrap(),
        [(
            vec![Path::Field(Identity(2))],
            StructuralTypeId::new(2).unwrap()
        ),]
    );
}

#[test]
fn direct_array_moves_keep_high_indices_and_reverse_order() {
    use terminal_psi::{ArrayExtent, StructuralPathSegment as Path, StructuralTypeShape};
    let mut types = reconvergence_types();
    let element = StructuralTypeId::new(2).unwrap();
    types[0].shape = StructuralTypeShape::FixedArray {
        element,
        length: ArrayExtent::Literal(64),
    };
    let root = StructuralTypeId::new(1).unwrap();
    let moved = [vec![Path::FixedIndex(1)]];
    let scope = [0, 1, 2, 63].map(|index| vec![Path::FixedIndex(index)]);
    let expected = [63, 2, 0].map(|index| (vec![Path::FixedIndex(index)], element));
    let partition =
        |limit| crate::partial_affine_residuals_in_regions(&types, root, &moved, &scope, limit);
    assert_eq!(partition(3).unwrap(), expected);
    assert!(partition(2).is_none());
    assert!(
        crate::partial_affine_residuals_in_regions(&types, root, &moved, &moved, 0)
            .unwrap()
            .is_empty()
    );
    let remaining = crate::partial_affine_residuals(&types, root, &moved, 63).unwrap();
    assert_eq!(remaining.len(), 63);
    assert_eq!(remaining[0], expected[0]);
    assert_eq!(remaining[62], expected[2]);
}

#[test]
fn nested_array_moves_preserve_the_prefix_and_whole_sibling() {
    use terminal_psi::{ArrayExtent, StructuralPathSegment as Path, StructuralTypeShape};
    let mut types = reconvergence_types();
    let root = types[0].id;
    let inner = types[1].id;
    let element = types[2].id;
    types[0].shape = StructuralTypeShape::FixedArray {
        element: inner,
        length: ArrayExtent::Literal(2),
    };
    types[1].shape = StructuralTypeShape::FixedArray {
        element,
        length: ArrayExtent::Literal(3),
    };
    let moved = [vec![Path::FixedIndex(0), Path::FixedIndex(1)]];
    assert_eq!(
        crate::partial_affine_residuals(&types, root, &moved, 3).unwrap(),
        [
            (vec![Path::FixedIndex(1)], inner),
            (vec![Path::FixedIndex(0), Path::FixedIndex(2)], element),
            (vec![Path::FixedIndex(0), Path::FixedIndex(0)], element),
        ]
    );
    assert!(crate::partial_affine_residuals(&types, root, &moved, 2).is_none());
    let same_element = [0, 2].map(|index| vec![Path::FixedIndex(0), Path::FixedIndex(index)]);
    assert_eq!(
        crate::partial_affine_residuals(&types, root, &same_element, 2).unwrap(),
        [
            (vec![Path::FixedIndex(1)], inner),
            (vec![Path::FixedIndex(0), Path::FixedIndex(1)], element),
        ]
    );
    assert!(crate::partial_affine_residuals(&types, root, &same_element, 1).is_none());
}

#[test]
fn a_scoped_array_partition_does_not_enumerate_untouched_elements() {
    use terminal_psi::{
        ArrayExtent, StructuralPathSegment as Path, StructuralTypeShape,
        TerminalIdentityIndex as Identity,
    };
    let mut types = reconvergence_types();
    types[0].shape = StructuralTypeShape::FixedArray {
        element: StructuralTypeId::new(2).unwrap(),
        length: ArrayExtent::Literal(u64::MAX),
    };
    let root = StructuralTypeId::new(1).unwrap();
    let moved = vec![vec![Path::FixedIndex(1), Path::Field(Identity(3))]];
    let selected = vec![vec![Path::FixedIndex(1)]];
    assert_eq!(
        crate::partial_affine_residuals_in_regions(&types, root, &moved, &selected, 1).unwrap(),
        [(
            vec![Path::FixedIndex(1), Path::Field(Identity(4))],
            StructuralTypeId::new(3).unwrap()
        ),]
    );
    let high_index = u64::MAX - 1;
    let field_at = |index, field| vec![Path::FixedIndex(index), Path::Field(Identity(field))];
    let scope = [
        field_at(1, 3),
        field_at(1, 4),
        vec![Path::FixedIndex(high_index)],
    ];
    let moved_once = [field_at(1, 3), field_at(high_index, 4)];
    let leaf = types[2].id;
    assert_eq!(
        crate::partial_affine_residuals_in_regions(&types, root, &moved_once, &scope, 2).unwrap(),
        [(field_at(high_index, 3), leaf), (field_at(1, 4), leaf)]
    );
    let fully_moved = [field_at(1, 3), field_at(1, 4), field_at(high_index, 4)];
    assert_eq!(
        crate::partial_affine_residuals_in_regions(&types, root, &fully_moved, &scope, 1).unwrap(),
        [(field_at(high_index, 3), leaf)]
    );
    let invalid = [field_at(u64::MAX, 3)];
    assert!(
        crate::partial_affine_residuals_in_regions(&types, root, &invalid, &scope, 4).is_none()
    );

    let whole = vec![Vec::new()];
    assert!(crate::partial_affine_residuals_in_regions(&types, root, &moved, &whole, 1).is_none());
}

#[test]
fn vacancy_requires_exact_or_complete_disjoint_coverage() {
    use terminal_psi::{StructuralPathSegment as Path, TerminalIdentityIndex as Identity};

    let types = reconvergence_types();
    let root = StructuralTypeId::new(1).unwrap();
    let field_path = |identity| Path::Field(Identity(identity));
    let vacant = |missing: &[Vec<Path>], region: &[Path]| {
        crate::structural_region_is_vacant(&types, root, missing, region, &|_, _| false)
    };
    let missing = [
        vec![field_path(1)],
        vec![field_path(2), field_path(3)],
        vec![field_path(2), field_path(4)],
    ];
    assert!(vacant(&missing, &[]));
    assert!(!vacant(&missing[..2], &[]));
    assert!(vacant(&missing, &[field_path(1)]));
    assert!(vacant(&missing, &[field_path(2)]));
    assert!(!vacant(&missing[..2], &[field_path(2)]));
    assert!(!vacant(&missing, &[field_path(1), field_path(3)]));
    assert!(!vacant(&missing, &[field_path(9)]));
    let overlapping = [Vec::new(), vec![field_path(1)]];
    assert!(!vacant(&overlapping, &[field_path(1)]));
    assert!(vacant(&overlapping, &[]));
}

#[test]
fn nested_vacancy_uses_case_evidence_for_the_receiving_path() {
    use semantic_vocabulary::StructuralCaseId;
    use terminal_psi::{
        StructuralCaseDeclaration, StructuralPathSegment as Path, StructuralTypeShape,
        TerminalIdentityIndex as Identity,
    };
    let mut types = reconvergence_types();
    let selected = StructuralCaseId::new(1).unwrap();
    types[1].shape = StructuralTypeShape::Mixed {
        fields: types[1].shape.direct_fields().unwrap().to_vec(),
        cases: vec![StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id: selected,
            identity: Identity(10),
            fields: Vec::new(),
        }],
    };
    let root = StructuralTypeId::new(1).unwrap();
    let region = [Path::Field(Identity(1))];
    let missing = [
        vec![Path::Field(Identity(1)), Path::Field(Identity(3))],
        vec![Path::Field(Identity(1)), Path::Field(Identity(4))],
    ];
    assert!(!crate::structural_region_is_vacant(
        &types,
        root,
        &missing,
        &region,
        &|_, _| false,
    ));
    assert!(crate::structural_region_is_vacant(
        &types,
        root,
        &missing,
        &region,
        &|path, case| path == region && case == selected,
    ));
}

#[test]
fn rebuilt_children_cannot_be_erased_as_an_absent_ancestor() {
    let types = reconvergence_types();
    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    let partial = analysis
        .regions
        .set_static(RegionHandle::WHOLE_AVAILABLE, &[field(1)], false);
    let partial = analysis
        .regions
        .set_static(partial, &[field(1), field(3)], true);
    assert!(matches!(
        analysis.equalize(
            PlaceId::new(1).unwrap(),
            partial,
            RegionHandle::WHOLE_VACANT,
            2
        ),
        Err(Error::Unsupported { .. })
    ));
}

#[test]
fn a_common_field_scope_does_not_require_or_invent_payload_membership() {
    use semantic_vocabulary::StructuralCaseId;
    use terminal_psi::{
        StructuralCaseDeclaration, StructuralPathSegment as Path, StructuralTypeShape,
        TerminalIdentityIndex as Identity,
    };
    let mut types = reconvergence_types();
    let fields = types[0].shape.direct_fields().unwrap().to_vec();
    let mut second_payload = fields[1].clone();
    second_payload.id = StructuralFieldId::new(5).unwrap();
    second_payload.identity = Identity(5);
    types[0].shape = StructuralTypeShape::Mixed {
        fields: vec![fields[0].clone()],
        cases: vec![
            StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: StructuralCaseId::new(1).unwrap(),
                identity: Identity(10),
                fields: vec![fields[1].clone()],
            },
            StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: StructuralCaseId::new(2).unwrap(),
                identity: Identity(11),
                fields: vec![second_payload],
            },
        ],
    };
    let root = StructuralTypeId::new(1).unwrap();
    let common = vec![vec![Path::Field(Identity(1))]];
    let missing: Vec<Vec<Path>> = Vec::new();
    assert_eq!(
        crate::partial_affine_residuals_in_regions(&types, root, &missing, &common, 1).unwrap(),
        [(
            vec![Path::Field(Identity(1))],
            StructuralTypeId::new(2).unwrap()
        ),]
    );
    let payload = vec![vec![
        Path::Case(StructuralCaseId::new(1).unwrap()),
        Path::Field(Identity(2)),
    ]];
    assert!(
        crate::partial_affine_residuals_in_regions(&types, root, &missing, &payload, 1).is_none(),
        "a receiving scope does not establish its payload case"
    );
    let moved = vec![vec![
        Path::Case(StructuralCaseId::new(1).unwrap()),
        Path::Field(Identity(2)),
        Path::Field(Identity(3)),
    ]];
    assert_eq!(
        crate::partial_affine_residuals_in_regions(&types, root, &moved, &payload, 1).unwrap(),
        [(
            vec![
                Path::Case(StructuralCaseId::new(1).unwrap()),
                Path::Field(Identity(2)),
                Path::Field(Identity(4))
            ],
            StructuralTypeId::new(3).unwrap()
        ),]
    );

    // Payload and common fields share the same nested record shape.
    // Their cleanup paths must stay distinct and preserve payload-first order.
    let selected = Path::Case(StructuralCaseId::new(1).unwrap());
    let combined_scope = [payload[0].clone(), common[0].clone()];
    let reversed_scope = [common[0].clone(), payload[0].clone()];
    let overlapping_scope = [payload[0].clone(), moved[0].clone()];
    let repeated_scope = [payload[0].clone(), payload[0].clone()];
    for invalid in [reversed_scope, overlapping_scope, repeated_scope] {
        assert!(
            crate::partial_affine_residuals_in_regions(&types, root, &moved, &invalid, 3).is_none()
        );
    }
    let combined_moves = [
        moved[0].clone(),
        vec![Path::Field(Identity(1)), Path::Field(Identity(3))],
    ];
    let leaf = StructuralTypeId::new(3).unwrap();
    assert_eq!(
        crate::partial_affine_residuals_in_regions(
            &types,
            root,
            &combined_moves,
            &combined_scope,
            2
        )
        .unwrap(),
        [
            (
                vec![
                    selected.clone(),
                    Path::Field(Identity(2)),
                    Path::Field(Identity(4))
                ],
                leaf
            ),
            (
                vec![Path::Field(Identity(1)), Path::Field(Identity(4))],
                leaf
            ),
        ]
    );
    let repeated = [
        moved[0].clone(),
        vec![selected, Path::Field(Identity(2)), Path::Field(Identity(4))],
    ];
    assert!(
        crate::partial_affine_residuals_in_regions(&types, root, &repeated, &payload, 0)
            .unwrap()
            .is_empty()
    );
    let conflicting = [
        payload[0].clone(),
        vec![
            Path::Case(StructuralCaseId::new(2).unwrap()),
            Path::Field(Identity(5)),
        ],
    ];
    assert!(crate::partial_affine_residuals(&types, root, &conflicting, 2).is_none());
    // A different case may occupy the same storage even after an exact match.
    assert!(!crate::structural_region_is_vacant(
        &types,
        root,
        &conflicting,
        &payload[0],
        &|_, _| false,
    ));
}

#[test]
fn whole_and_nested_field_scopes_preserve_reverse_declaration_order() {
    use terminal_psi::{
        StructuralPathSegment as Path, StructuralTypeShape, TerminalIdentityIndex as Identity,
    };
    let mut types = reconvergence_types();
    let StructuralTypeShape::Record { fields, .. } = &mut types[0].shape else {
        unreachable!()
    };
    fields.reverse();
    let root = StructuralTypeId::new(1).unwrap();
    let field_path = |identity| Path::Field(Identity(identity));
    let selected = [
        vec![field_path(1)],
        vec![field_path(2), field_path(3)],
        vec![field_path(2), field_path(4)],
    ];
    let moved = [vec![field_path(2), field_path(4)]];
    assert_eq!(
        crate::partial_affine_residuals_in_regions(&types, root, &moved, &selected, 2).unwrap(),
        [
            (selected[0].clone(), StructuralTypeId::new(2).unwrap()),
            (selected[1].clone(), StructuralTypeId::new(3).unwrap()),
        ]
    );
    assert!(
        crate::partial_affine_residuals_in_regions(&types, root, &moved, &selected, 1).is_none()
    );
    let whole = [vec![field_path(1)], vec![field_path(2)]];
    assert!(
        crate::partial_affine_residuals_in_regions(&types, root, &whole, &selected, 0)
            .unwrap()
            .is_empty()
    );
}

#[test]
fn scoped_cleanup_does_not_inspect_an_unrequested_erased_field() {
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType,
        StructuralPathSegment as Path, StructuralTypeShape, TerminalIdentityIndex as Identity,
    };
    let mut types = reconvergence_types();
    let StructuralTypeShape::Record { fields, .. } = &mut types[0].shape else {
        unreachable!()
    };
    fields.push(StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        id: StructuralFieldId::new(5).unwrap(),
        identity: Identity(50),
        relevance: BindingRelevance::Erased,
        field_type: StructuralFieldType::Erased {
            type_identity: Identity(60),
            scalar: None,
        },
        storage: None,
        inline_carrier: None,
    });
    let root = StructuralTypeId::new(1).unwrap();
    let moved = vec![vec![Path::Field(Identity(1)), Path::Field(Identity(3))]];
    let selected = vec![vec![Path::Field(Identity(1))]];
    assert_eq!(
        crate::partial_affine_residuals_in_regions(&types, root, &moved, &selected, 1)
            .expect("an unrelated erased field is outside the cleanup scope"),
        [(
            vec![Path::Field(Identity(1)), Path::Field(Identity(4))],
            StructuralTypeId::new(3).unwrap()
        ),]
    );
    let erased = vec![vec![Path::Field(Identity(50))]];
    assert!(
        crate::partial_affine_residuals_in_regions(&types, root, &erased, &erased, 0).is_none()
    );
    assert!(
        crate::partial_affine_residuals_in_regions(&types, root, &moved, &erased, 1).is_none(),
        "scoping cannot create runtime custody for an erased field"
    );
    let whole = vec![Vec::new()];
    assert!(crate::partial_affine_residuals_in_regions(&types, root, &moved, &whole, 3).is_none());
    assert!(
        crate::partial_affine_residuals(&types, root, &moved, 3).is_none(),
        "the existing whole-partition refusal remains unchanged"
    );
}

/// A bundle is rebuilt after each edit, so it checks the module's type
/// permissions only when a walk first needs them, and every walk over it
/// then gets the answer a walk alone gives.
#[test]
fn a_bundle_checks_type_permissions_on_first_use_and_refuses_as_a_walk_alone() {
    let mut types = reconvergence_types();
    // A copyable parent whose fields hold affine records.
    types[0].multiplicity = terminal_psi::StructuralMultiplicity::Unrestricted;
    let mut module = terminal_psi::TerminalModule::for_entry(id(1));
    module.types.structural_types = types.to_vec();
    module.machines = vec![transferring(
        &[id(3)],
        &[id(3)],
        vec![StructuralArgument::whole(id(1), StructuralAccess::Owned)],
    )];
    let analyses = crate::ModuleAnalyses::new(&module).unwrap();
    assert!(analyses.type_permissions.get().is_none());
    let alone = MachineAffine::new(&module, id(1))
        .unwrap()
        .plan()
        .unwrap_err();
    assert!(
        matches!(
            alone,
            Error::Malformed {
                detail: "parent type permissions erase a nested ownership obligation",
                site: None,
            }
        ),
        "{alone:?}"
    );
    for _ in 0..2 {
        let shared = analyses.affine(id(1)).unwrap().plan().unwrap_err();
        assert_eq!(format!("{shared:?}"), format!("{alone:?}"));
        assert!(matches!(
            analyses.type_permissions.get(),
            Some(Err(Error::Malformed { .. }))
        ));
    }

    // Valid permissions are checked once and accepted.
    drop(analyses);
    module.types.structural_types = reconvergence_types().to_vec();
    let analyses = crate::ModuleAnalyses::new(&module).unwrap();
    assert!(analyses.type_permissions.get().is_none());
    analyses.affine(id(1)).unwrap().plan().unwrap();
    assert!(matches!(analyses.type_permissions.get(), Some(Ok(()))));
}

/// `verify_with_claims` walks once with claims and answers what `verify` and
/// `verify_claims` answer alone: for owned roots that relay a value, for
/// borrowed storage, for machines whose walk without claims stops before the
/// blocks (no structural value, or only a copyable one), for a schedule
/// `verify` refuses, and for forged claim rows only the claim walk refuses,
/// where `verify` keeps the plan of its own walk.
#[test]
fn one_walk_with_claims_answers_verify_and_verify_claims_alone() {
    let mut cases = Vec::new();
    for linear in [false, true] {
        cases.push((transfer_only_types(linear), returning_relay(linear)));
    }
    cases.push((
        reconvergence_types(),
        borrowed_backedge(StructuralAccess::SharedBorrow),
    ));
    // No structural value, and a copyable owned value: the walk without
    // claims stops before the blocks of both.
    cases.push((reconvergence_types(), transferring(&[], &[], Vec::new())));
    let mut copyable = reconvergence_types();
    for declaration in &mut copyable {
        declaration.multiplicity = terminal_psi::StructuralMultiplicity::Unrestricted;
    }
    let mut copied = transferring(
        &[id(3)],
        &[id(3)],
        vec![StructuralArgument::whole(id(1), StructuralAccess::Owned)],
    );
    for parameter in copied
        .contract
        .structural_parameters
        .iter_mut()
        .chain(&mut copied.blocks[1].structural_parameters)
    {
        parameter.multiplicity = terminal_psi::StructuralMultiplicity::Unrestricted;
    }
    cases.push((copyable, copied));
    let mut disposes_borrowed = borrowed_backedge(StructuralAccess::SharedBorrow);
    if let terminal_psi::Terminator::Jump {
        cleanup_actions, ..
    } = &mut disposes_borrowed.blocks[1].terminator
    {
        cleanup_actions.push(TerminalAffineCleanupAction::RetireHome(id(2)));
    }
    cases.push((reconvergence_types(), disposes_borrowed));
    let mut forged = returning_relay(true);
    if let terminal_psi::Terminator::ReturnStructural {
        returned_claims, ..
    } = &mut forged.blocks[1].terminator
    {
        returned_claims[0].claim = id(9);
    }
    cases.push((transfer_only_types(true), forged));

    let mut outcomes = Vec::new();
    let mut stops = Vec::new();
    for (types, machine) in cases {
        let mut module = terminal_psi::TerminalModule::for_entry(id(1));
        module.types.structural_types = types.to_vec();
        module.machines = vec![machine];
        let walks = MachineAffine::new(&module, id(1)).unwrap();
        let machine = &module.machines[0];
        let types = &module.types.structural_types;
        stops.push(
            walk(machine, types, true, Some(&walks), None, None)
                .is_ok_and(|walked| walked.stops_without_claims),
        );
        let alone = walks.verify().map(|mut plan| {
            plan.claims = None;
            (plan, walks.verify_claims())
        });
        let fused = walks.verify_with_claims();
        assert_eq!(format!("{fused:?}"), format!("{alone:?}"));
        outcomes.push(match &fused {
            Ok((_, Ok(_))) => "both hold",
            Ok((_, Err(_))) => "claims refused",
            Err(_) => "verify refused",
        });
    }
    assert_eq!(
        outcomes,
        [
            "both hold",
            "both hold",
            "both hold",
            "both hold",
            "both hold",
            "verify refused",
            "claims refused",
        ]
    );
    assert_eq!(stops, [false, false, false, true, true, false, false]);
}

#[test]
fn structural_case_arm_forwarded_argument_stays_live_across_preceding_edge() {
    use semantic_vocabulary::{StructuralCaseId, StructuralPlaceKind};
    use terminal_psi::{
        Block, BoundaryParameterKind, MachineContract, Operation, OperationKind, OperationResult,
        StructuralCaseDeclaration, StructuralCaseSuccessorEdge, StructuralMultiplicity,
        StructuralOperationResult, StructuralParameterDeclaration, StructuralPlaceDeclaration,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex as Identity,
        TerminalModule, Terminator,
    };

    let base = reconvergence_types()[2].clone();
    let sum_type = StructuralTypeDeclaration {
        id: id(1),
        identity: Identity(1),
        shape: StructuralTypeShape::Sum {
            cases: vec![
                StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(1).unwrap(),
                    identity: Identity(10),
                    fields: Vec::new(),
                },
                StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(2).unwrap(),
                    identity: Identity(11),
                    fields: Vec::new(),
                },
            ],
        },
        ..base.clone()
    };
    let value_type = StructuralTypeDeclaration {
        id: id(2),
        identity: Identity(2),
        ..base
    };

    let param = |place, position, structural_type, access| StructuralParameterDeclaration {
        place,
        position,
        structural_type,
        multiplicity: StructuralMultiplicity::Affine,
        access,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };

    // Block 1 jumps to Block 2 without mentioning `value` (place 2).
    // Block 2's only use of `value` is forwarding it on Case 1 of a StructuralCase
    // terminator to Block 3; Case 2 goes to Block 4 (returns Unit).
    // Before sharing `Terminator::execution_storage_uses`, `live_entries` dropped
    // `StructuralCase` arm arguments and prematurely disposed `value` on edge 1.
    let build_machine = |consume_before_jump: bool| {
        let mut contract = MachineContract::empty(id(1));
        contract.structural_parameters = vec![
            param(id(1), 0, id(1), StructuralAccess::Owned),
            param(id(2), 1, id(2), StructuralAccess::Owned),
        ];
        contract.parameter_order = vec![
            BoundaryParameterKind::Structural,
            BoundaryParameterKind::Structural,
        ];
        let mut places = vec![
            StructuralPlaceDeclaration {
                id: id(1),
                kind: StructuralPlaceKind::Parameter { position: 0 },
            },
            StructuralPlaceDeclaration {
                id: id(2),
                kind: StructuralPlaceKind::Parameter { position: 1 },
            },
            StructuralPlaceDeclaration {
                id: id(3),
                kind: StructuralPlaceKind::BlockParameter {
                    block: id(3),
                    position: 0,
                },
            },
        ];
        let mut block1 = Block::plain(
            id(1),
            Vec::new(),
            Terminator::Jump {
                edge: id(1),
                target: id(2),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: Vec::new().into(),
            },
        );
        if consume_before_jump {
            places.push(StructuralPlaceDeclaration {
                id: id(4),
                kind: StructuralPlaceKind::OperationResult {
                    producer: id(1),
                    structural_type: id(2),
                },
            });
            block1.operations.push(Operation::unsuspended(
                id(1),
                OperationResult::Structural(terminal_psi::SlabItem::new(
                    StructuralOperationResult {
                        place: id(4),
                        structural_type: id(2),
                        multiplicity: StructuralMultiplicity::Affine,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    },
                )),
                OperationKind::MoveStructuralValue {
                    source: StructuralArgument::whole(id(2), StructuralAccess::Owned),
                },
            ));
        }
        let block2 = Block::plain(
            id(2),
            Vec::new(),
            Terminator::StructuralCase {
                source: id(1),
                path: Vec::new(),
                cases: vec![
                    StructuralCaseSuccessorEdge {
                        edge: id(2),
                        target: id(3),
                        case: StructuralCaseId::new(1).unwrap(),
                        payload_fields: Vec::new(),
                        structural_arguments: vec![StructuralArgument::whole(
                            id(2),
                            StructuralAccess::Owned,
                        )],
                        cleanup_actions: Vec::new().into(),
                    },
                    StructuralCaseSuccessorEdge {
                        edge: id(3),
                        target: id(4),
                        case: StructuralCaseId::new(2).unwrap(),
                        payload_fields: Vec::new(),
                        structural_arguments: Vec::new(),
                        cleanup_actions: Vec::new().into(),
                    },
                ],
            },
        );
        let mut block3 = Block::plain(
            id(3),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: id(4),
                cleanup_actions: Vec::new().into(),
            },
        );
        block3.structural_parameters = vec![param(id(3), 0, id(2), StructuralAccess::Owned)].into();
        let block4 = Block::plain(
            id(4),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: id(5),
                cleanup_actions: Vec::new().into(),
            },
        );
        let mut module = TerminalModule::for_entry(id(1));
        module.types.structural_types = vec![sum_type.clone(), value_type.clone()];
        module.machines = vec![TerminalMachine {
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: id(1),
            attachment: None,
            ranked_scc: None,
            contract,
            structural_places: places.into(),
            call_formations: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: id(1),
            blocks: vec![block1, block2, block3, block4].into(),
        }];
        module
    };

    // Positive twin: `value` (place 2) survives edge 1 untouched, transfers on
    // Case 1 (edge 2) without disposal, and is disposed on Case 2 (edge 3).
    let module = build_machine(false);
    let planned = plan_in(&module, id(1)).expect("case arm argument must keep place 2 live");
    assert!(
        planned.unavailable.is_empty(),
        "unexpected unavailable: {:?}",
        planned.unavailable
    );
    let edge1_cleanup = planned
        .cleanup
        .iter()
        .find(|(edge, _)| *edge == id(1))
        .map(|(_, actions)| actions.as_slice())
        .unwrap_or(&[]);
    assert!(
        edge1_cleanup.is_empty(),
        "edge 1 must not dispose place 2 before StructuralCase forwards it: {edge1_cleanup:?}"
    );
    let edge2_cleanup = planned
        .cleanup
        .iter()
        .find(|(edge, _)| *edge == id(2))
        .map(|(_, actions)| actions.as_slice())
        .unwrap_or(&[]);
    assert!(
        !edge2_cleanup.iter().any(|action| action.place() == id(2)),
        "Case 1 transfers place 2 rather than disposing it: {edge2_cleanup:?}"
    );
    let edge3_cleanup = planned
        .cleanup
        .iter()
        .find(|(edge, _)| *edge == id(3))
        .map(|(_, actions)| actions.as_slice())
        .unwrap_or(&[]);
    assert!(
        edge3_cleanup.iter().any(|action| action.place() == id(2)),
        "Case 2 must dispose place 2 when it does not forward it: {edge3_cleanup:?}"
    );

    // Negative twin: moving `value` in Block 1 makes the Case 1 forward read
    // unavailable storage.
    let invalid = build_machine(true);
    let planned = plan_in(&invalid, id(1)).expect("planning records the unavailable forward");
    assert!(
        planned.unavailable.iter().any(|item| {
            item.place == id(2)
                && item.site == Site::Edge(id(2))
                && item.reason == UnavailableReason::Use
        }),
        "expected unavailable forward at Case 1 edge: {:?}",
        planned.unavailable
    );
}

#[test]
fn structural_case_arm_keeps_forwarded_borrowed_address_live() {
    use semantic_vocabulary::{StructuralCaseId, StructuralPlaceKind};
    use terminal_psi::{
        Block, BoundaryParameterKind, MachineContract, StructuralCaseDeclaration,
        StructuralCaseSuccessorEdge, StructuralParameterDeclaration, StructuralPlaceDeclaration,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex as Identity,
        Terminator,
    };

    let base = reconvergence_types()[2].clone();
    let sum_type = StructuralTypeDeclaration {
        id: id(1),
        identity: Identity(1),
        shape: StructuralTypeShape::Sum {
            cases: vec![StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: StructuralCaseId::new(1).unwrap(),
                identity: Identity(10),
                fields: Vec::new(),
            }],
        },
        ..base.clone()
    };
    let borrowed_type = StructuralTypeDeclaration {
        id: id(2),
        identity: Identity(2),
        ..base
    };
    let param = |place, position, structural_type, access| StructuralParameterDeclaration {
        place,
        position,
        structural_type,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        access,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };

    let mut contract = MachineContract::empty(id(1));
    contract.structural_parameters = vec![
        param(id(1), 0, id(1), StructuralAccess::Owned),
        param(id(2), 1, id(2), StructuralAccess::MutableBorrow),
    ];
    contract.parameter_order = vec![
        BoundaryParameterKind::Structural,
        BoundaryParameterKind::Structural,
    ];
    let block1 = Block::plain(
        id(1),
        Vec::new(),
        Terminator::Jump {
            edge: id(1),
            target: id(2),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: vec![StructuralArgument::whole(
                id(2),
                StructuralAccess::MutableBorrow,
            )]
            .into(),
            cleanup_actions: Vec::new().into(),
        },
    );
    let mut block2 = Block::plain(
        id(2),
        Vec::new(),
        Terminator::StructuralCase {
            source: id(1),
            path: Vec::new(),
            cases: vec![StructuralCaseSuccessorEdge {
                edge: id(2),
                target: id(3),
                case: StructuralCaseId::new(1).unwrap(),
                payload_fields: Vec::new(),
                structural_arguments: vec![StructuralArgument::whole(
                    id(3),
                    StructuralAccess::MutableBorrow,
                )],
                cleanup_actions: Vec::new().into(),
            }],
        },
    );
    block2.structural_parameters =
        vec![param(id(3), 0, id(2), StructuralAccess::MutableBorrow)].into();
    let mut block3 = Block::plain(
        id(3),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: id(3),
            cleanup_actions: Vec::new().into(),
        },
    );
    block3.structural_parameters =
        vec![param(id(4), 0, id(2), StructuralAccess::MutableBorrow)].into();
    let machine = TerminalMachine {
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: id(1),
        attachment: None,
        ranked_scc: None,
        contract,
        structural_places: vec![
            StructuralPlaceDeclaration {
                id: id(1),
                kind: StructuralPlaceKind::Parameter { position: 0 },
            },
            StructuralPlaceDeclaration {
                id: id(2),
                kind: StructuralPlaceKind::Parameter { position: 1 },
            },
            StructuralPlaceDeclaration {
                id: id(3),
                kind: StructuralPlaceKind::BlockParameter {
                    block: id(2),
                    position: 0,
                },
            },
            StructuralPlaceDeclaration {
                id: id(4),
                kind: StructuralPlaceKind::BlockParameter {
                    block: id(3),
                    position: 0,
                },
            },
        ]
        .into(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: id(1),
        blocks: vec![block1, block2, block3].into(),
    };
    let types = [sum_type, borrowed_type];
    let liveness = borrowed_address_liveness(&machine, &types).unwrap();
    assert!(liveness.is_address_header(id(3)));
    assert_eq!(
        liveness.is_live(id(3), (id(2), 0)),
        Some(true),
        "borrowed header forwarded by a StructuralCase arm must be live at that terminator"
    );
}

#[test]
fn copyable_root_reconciles_one_sided_reference_release_at_join_and_rejects_post_join_use() {
    use terminal_psi::{
        Block, BoundaryParameterKind, MachineContract, Operation, OperationKind, OperationResult,
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralPlaceDeclaration,
        StructuralTypeShape, SuccessorEdge, TerminalIdentityIndex as Identity, Terminator,
        ValueDeclaration,
    };

    let mut types = reconvergence_types();
    types[0].multiplicity = StructuralMultiplicity::Unrestricted;
    types[1].multiplicity = StructuralMultiplicity::Unrestricted;
    types[1].shape = StructuralTypeShape::Reference {
        referent: id(3),
        access: StructuralAccess::SharedBorrow,
    };
    types[2].multiplicity = StructuralMultiplicity::Unrestricted;

    let mut contract = MachineContract::empty(id(1));
    contract.parameters = vec![ValueDeclaration {
        id: id(1),
        scalar_type: semantic_vocabulary::ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ),
        qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
        secrecy: Default::default(),
    }];
    contract.structural_parameters = vec![StructuralParameterDeclaration {
        place: id(1),
        position: 1,
        structural_type: id(1),
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::Owned,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }];
    contract.parameter_order = vec![
        BoundaryParameterKind::Scalar,
        BoundaryParameterKind::Structural,
    ];
    let edge = |raw, target| SuccessorEdge {
        edge: id(raw),
        target: id(target),
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments: Vec::new().into(),
        cleanup_actions: Vec::new().into(),
    };
    let field_path = vec![StructuralPathSegment::Field(Identity(1))];
    let block1 = Block::plain(
        id(1),
        Vec::new(),
        Terminator::Conditional {
            condition: id(1),
            when_true: edge(1, 2).into(),
            when_false: edge(2, 3).into(),
        },
    );
    let mut block2 = Block::plain(
        id(2),
        Vec::new(),
        Terminator::Jump {
            edge: id(3),
            target: id(3),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            cleanup_actions: Vec::new().into(),
        },
    );
    block2.operations.push(Operation::unsuspended(
        id(1),
        OperationResult::Unit,
        OperationKind::ReleaseReference {
            source: id(1),
            path: field_path.clone(),
        },
    ));
    let block3 = Block::plain(
        id(3),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: id(4),
            cleanup_actions: Vec::new().into(),
        },
    );
    let machine = TerminalMachine {
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: id(1),
        attachment: None,
        ranked_scc: None,
        contract,
        structural_places: vec![StructuralPlaceDeclaration {
            id: id(1),
            kind: StructuralPlaceKind::Parameter { position: 1 },
        }]
        .into(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: id(1),
        blocks: vec![block1, block2, block3].into(),
    };

    let mut module = terminal_psi::TerminalModule::for_entry(id(1));
    module.types.structural_types = types.to_vec();
    module.machines = vec![machine];

    // Positive: releasing a reference field of an Unrestricted root on one
    // branch reconciles the join frontier when the join does not read it.
    let planned = plan_in(&module, id(1))
        .expect("one-sided ReleaseReference on a copyable root should reconcile at the join");
    assert!(planned.unavailable.is_empty());
    let mut verified_module = module.clone();
    for (edge, actions) in &planned.cleanup {
        for block in &mut verified_module.machines[0].blocks {
            match &mut block.terminator {
                Terminator::ReturnUnit {
                    edge: at,
                    cleanup_actions,
                }
                | Terminator::Jump {
                    edge: at,
                    cleanup_actions,
                    ..
                } if at == edge => {
                    *cleanup_actions = actions.clone().into();
                }
                Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    if when_true.edge == *edge {
                        when_true.cleanup_actions = actions.clone().into();
                    }
                    if when_false.edge == *edge {
                        when_false.cleanup_actions = actions.clone().into();
                    }
                }
                _ => {}
            }
        }
    }
    verify_in(&verified_module, id(1)).expect("planned schedule should verify cleanly");

    // Negative twin: using the released field after the join must still be
    // rejected as unavailable.
    let post_join_use = OperationId::new(2).unwrap();
    module.machines[0].blocks[2]
        .operations
        .push(Operation::unsuspended(
            post_join_use,
            OperationResult::Unit,
            OperationKind::ReleaseReference {
                source: id(1),
                path: field_path,
            },
        ));
    let negative = plan_in(&module, id(1))
        .expect("analysis should complete and record the post-join unavailability");
    assert!(
        matches!(
            negative.unavailable.as_slice(),
            [Unavailable {
                site: Site::Operation(at),
                place,
                reason: UnavailableReason::Use,
            }] if *at == post_join_use && *place == id(1)
        ),
        "post-join use of the released reference field must be flagged unavailable, got {:?}",
        negative.unavailable
    );
}

#[test]
fn copyable_home_retires_only_on_the_branch_that_establishes_it() {
    use terminal_psi::{
        Block, BoundaryParameterKind, Operation, OperationKind, OperationResult,
        StructuralMultiplicity, StructuralOperationResult, StructuralPlaceDeclaration,
        SuccessorEdge, Terminator, ValueDeclaration,
    };

    let mut types = reconvergence_types();
    let value_type = types[2].id;
    types[2].multiplicity = StructuralMultiplicity::Unrestricted;
    let mut machine = transferring(&[], &[], vec![]);
    machine.contract.parameters.push(ValueDeclaration {
        id: id(1),
        scalar_type: semantic_vocabulary::ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ),
        qualifications: semantic_vocabulary::ScalarQualificationSetId::ZERO,
        secrecy: Default::default(),
    });
    machine
        .contract
        .parameter_order
        .push(BoundaryParameterKind::Scalar);
    let place = id(1);
    machine.structural_places.push(StructuralPlaceDeclaration {
        id: place,
        kind: StructuralPlaceKind::OperationResult {
            producer: id(1),
            structural_type: value_type,
        },
    });
    let edge = |number, target| SuccessorEdge {
        edge: id(number),
        target: id(target),
        arguments: vec![].into(),
        erased_arguments: vec![].into(),
        erased_proof_arguments: vec![].into(),
        structural_arguments: vec![].into(),
        cleanup_actions: vec![].into(),
    };
    let retire = TerminalAffineCleanupAction::RetireHome(place);
    let finish = |number| Terminator::ReturnUnit {
        edge: id(number),
        cleanup_actions: vec![retire.clone()].into(),
    };
    machine.blocks = vec![
        Block::plain(
            id(1),
            vec![],
            Terminator::Conditional {
                condition: id(1),
                when_true: edge(1, 2).into(),
                when_false: edge(2, 3).into(),
            },
        ),
        Block::plain(id(2), vec![], finish(3)),
        Block::plain(id(3), vec![], finish(4)),
    ]
    .into();
    machine.blocks[1].operations.push(Operation::unsuspended(
        id(1),
        OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
            place,
            structural_type: value_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: vec![].into(),
            projected_qualifications: vec![].into(),
            additional_input_qualifications: vec![].into(),
            qualification_establishments: vec![].into(),
            claims: vec![].into(),
        })),
        OperationKind::EstablishRecord { fields: vec![] },
    ));

    let planned = plan(&machine, &types).unwrap();
    assert!(planned.scheduled_roots.contains(place));
    let actions = |edge| {
        planned
            .cleanup
            .iter()
            .find(|(at, _)| *at == id(edge))
            .map_or(&[][..], |(_, actions)| actions.as_slice())
    };
    assert_eq!(actions(3), &[retire]);
    assert!(actions(4).is_empty());
    assert!(verify(&machine, &types).is_err());
    let (_, skipped_cleanup) = machine.blocks[2]
        .terminator
        .cleanup_rosters_mut()
        .next()
        .unwrap();
    skipped_cleanup.clear();
    verify(&machine, &types).unwrap();
}

#[test]
fn cleanup_checks_every_root_before_reporting_an_edge_mismatch() {
    use TerminalAffineCleanupAction::RetireHome;
    let verify_roster = |places: &[u64]| {
        let mut machine = transferring(&[id(1); 4], &[], Vec::new());
        let (_, actions) = machine.blocks[0]
            .terminator
            .cleanup_rosters_mut()
            .next()
            .unwrap();
        actions.extend(places.iter().map(|&place| RetireHome(id(place))));
        let mut plan = Plan::default();
        for root in [id(1), id(2)] {
            plan.affine_roots.insert(root);
            plan.scheduled_roots.insert(root);
        }
        plan.copyable_owned_roots.insert(id(3));
        plan.cleanup
            .push((id(1), vec![RetireHome(id(2)), RetireHome(id(1))]));
        verify_schedule(&machine, BodyView::Blocks(&machine.blocks), plan)
    };

    verify_roster(&[2, 3, 1]).expect("copyable retirement does not consume a scheduled action");
    for roster in [&[2][..], &[1, 2], &[2, 1, 1]] {
        assert!(matches!(
            verify_roster(roster),
            Err(Error::Malformed {
                detail: "normal edge affine disposal differs from its canonical schedule",
                site: None
            })
        ));
    }
    assert!(matches!(verify_roster(&[1, 2, 4]), Err(Error::Malformed {
        detail: "disposal of storage the affine schedule does not own",
        site: Some(Site::Edge(edge))
    }) if edge == id(1)));
    assert!(matches!(
        verify_roster(&[1, 2, 5]),
        Err(Error::Malformed {
            detail: "cleanup root is outside the machine",
            site: None
        })
    ));
}

#[test]
fn qualified_root_allows_whole_nominal_cleanup_but_refuses_component_cleanup() {
    let mut types = reconvergence_types();
    types[0].nominal_cleanup = Some(terminal_psi::NominalCleanupSelection {
        declaration: terminal_psi::NominalDeclarationIdentity::new(types[0].identity),
        cleanup_machine: Some(id(9)),
        authorized_consumers: vec![id(9)],
    });
    types[0].no_code_affine_cleanup = false;
    types[0].descriptor_cleanup = false;

    let mut module = terminal_psi::TerminalModule::for_entry(id(1));
    module.types.structural_types = types.to_vec();
    let mut cleanup = transferring(&[id(1)], &[], vec![]);
    cleanup.id = id(9);
    module.machines.push(cleanup);

    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    analysis.module = Some(&module);
    analysis.roots[0].as_mut().unwrap().decomposition = Decomposition::QualifiedRoot;

    // Positive: whole-value nominal cleanup invokes the declared cleanup machine.
    let actions = analysis
        .dispose(id(1), RegionHandle::WHOLE_AVAILABLE, 2)
        .unwrap();
    assert!(
        matches!(
            actions.as_slice(),
            [TerminalAffineCleanupAction::InvokeOwned(inv)]
                if inv.cleanup_machine == id(9) && inv.subject.path.is_empty()
        ),
        "expected whole-value InvokeOwned cleanup, got {actions:?}"
    );

    // Negative: partial/component cleanup on a QualifiedRoot is still refused.
    let partial = analysis.regions.set_static(
        RegionHandle::WHOLE_AVAILABLE,
        &[Segment::Field(id(1))],
        false,
    );
    let err = analysis.dispose(id(1), partial, 2).unwrap_err();
    assert!(
        format!("{err:?}").contains("component cleanup cannot settle qualifications"),
        "expected qualified-root component cleanup refusal, got {err:?}"
    );
}

#[test]
fn affine_type_parameter_allows_template_discard_while_linear_type_parameter_refuses() {
    let mut types = reconvergence_types();
    types[0].shape = StructuralTypeShape::TypeParameter;
    types[0].multiplicity = terminal_psi::StructuralMultiplicity::Affine;
    types[0].no_code_affine_cleanup = false;
    types[0].descriptor_cleanup = false;

    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    analysis.dispositions = permissions::DispositionTable::from_dense(vec![Some(
        prepare_disposition(
            &types,
            None,
            id(1),
            &mut vec![None; types.len()],
            &mut vec![permissions::DispositionState::default(); types.len()],
        )
        .unwrap(),
    )]);
    assert_eq!(
        analysis
            .dispose(id(1), RegionHandle::WHOLE_AVAILABLE, 2)
            .unwrap(),
        vec![TerminalAffineCleanupAction::DiscardRoot(id(1))]
    );

    types[0].multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    let linear_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut linear = owned_analysis(&linear_type_index);
    linear.roots[0].as_mut().unwrap().multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    linear.dispositions = permissions::DispositionTable::from_dense(vec![Some(
        prepare_disposition(
            &types,
            None,
            id(1),
            &mut vec![None; types.len()],
            &mut vec![permissions::DispositionState::default(); types.len()],
        )
        .unwrap(),
    )]);
    assert!(matches!(
        linear.dispose(id(1), RegionHandle::WHOLE_AVAILABLE, 2),
        Err(Error::Unconsumed { .. })
    ));
}

fn prepared_dispositions(types: &[StructuralTypeDeclaration]) -> permissions::DispositionTable<'_> {
    let mut rows = vec![None; types.len()];
    prepare_disposition(
        types,
        None,
        id(1),
        &mut rows,
        &mut vec![permissions::DispositionState::default(); types.len()],
    )
    .unwrap();
    permissions::DispositionTable::from_dense(rows)
}

#[test]
fn trivial_fields_cannot_authorize_discard_of_an_intact_transfer_only_record() {
    let mut types = reconvergence_types();
    types[0].no_code_affine_cleanup = false;
    types[0].descriptor_cleanup = false;
    let type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&type_index);
    analysis.dispositions = prepared_dispositions(&types);
    assert!(matches!(
        analysis.dispose(id(1), RegionHandle::WHOLE_AVAILABLE, 4),
        Err(Error::Violation {
            detail: "normal edge cannot implicitly dispose storage without an authorized disposition",
            ..
        })
    ));
}

#[test]
fn affine_type_parameter_component_allows_residual_discard_while_linear_component_refuses() {
    let mut types = reconvergence_types();
    types[0].no_code_affine_cleanup = false;
    types[0].descriptor_cleanup = false;
    types[1].shape = StructuralTypeShape::TypeParameter;
    types[1].multiplicity = terminal_psi::StructuralMultiplicity::Affine;
    types[1].no_code_affine_cleanup = false;
    types[1].descriptor_cleanup = false;

    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    analysis.dispositions = prepared_dispositions(&types);
    assert_eq!(
        analysis
            .dispose(id(1), RegionHandle::WHOLE_AVAILABLE, 4)
            .unwrap(),
        vec![
            TerminalAffineCleanupAction::DiscardResidual(terminal_psi::StructuralAffineDiscard {
                place: id(1),
                path: vec![StructuralPathSegment::Field(
                    terminal_psi::TerminalIdentityIndex(2),
                )],
                structural_type: StructuralTypeId::new(2).unwrap(),
            }),
            TerminalAffineCleanupAction::DiscardResidual(terminal_psi::StructuralAffineDiscard {
                place: id(1),
                path: vec![StructuralPathSegment::Field(
                    terminal_psi::TerminalIdentityIndex(1),
                )],
                structural_type: StructuralTypeId::new(2).unwrap(),
            }),
            TerminalAffineCleanupAction::RetireHome(id(1)),
        ]
    );

    types[1].multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    let linear_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut linear = owned_analysis(&linear_type_index);
    linear.dispositions = prepared_dispositions(&types);
    assert!(matches!(
        linear.dispose(id(1), RegionHandle::WHOLE_AVAILABLE, 4),
        Err(Error::Unconsumed { .. })
    ));
}
#[test]
fn an_indexed_move_cannot_drop_a_live_logical_claim() {
    let mut types = transfer_only_types(true);
    types[0].shape = terminal_psi::StructuralTypeShape::FixedArray {
        element: id(3),
        length: terminal_psi::ArrayExtent::Literal(2),
    };
    let argument = StructuralArgument {
        place: id(1),
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: id(1),
            obligation: id(1),
        }]
        .into(),
        access: StructuralAccess::Owned,
    };
    let machine = transferring(&[id(1)], &[id(3)], vec![argument.clone()]);
    let (mut flow, mut state) =
        claims::Flow::new(&machine, &types, claims::Mode::Publish, |_| None).unwrap();
    assert_eq!(state.live().count(), 2);
    let before = state.clone();
    assert!(matches!(
        flow.successor(&mut state, &machine, id(2), &[argument]),
        Err(Error::Unsupported {
            detail: "owned claim transport requires an exact inline path",
            ..
        })
    ));
    assert_eq!(state, before);
}

#[test]
fn silent_retirement_preserves_an_erased_source_only_on_every_arrival() {
    let mut pool = RegionPool::default();
    let arrival = |region, retired| WorkState {
        regions: vec![region],
        erased_sources: vec![Some(retired)],
        ..WorkState::default()
    };
    let silently_retired = arrival(RegionHandle::NONE, true);
    for (other, available) in [
        (arrival(RegionHandle::NONE, true), true),
        (arrival(RegionHandle::WHOLE_AVAILABLE, false), true),
        (arrival(RegionHandle::NONE, false), false),
        (arrival(RegionHandle::WHOLE_VACANT, false), false),
    ] {
        let joined = silently_retired.meet_in(&other, &mut pool).unwrap();
        assert_eq!(joined.erased_sources[0], Some(available));
        assert!(joined.regions[0].is_none());
    }
}

#[test]
fn component_cleanup_transfers_only_the_qualifications_inside_its_owned_subject() {
    let mut types = reconvergence_types();
    let StructuralTypeShape::Record { fields, .. } = &mut types[0].shape else {
        unreachable!()
    };
    fields[1].field_type = terminal_psi::StructuralFieldType::Structural(id(3));
    let first = fields[0].identity;
    let payload = types[1].shape.direct_fields().unwrap()[0].clone();
    types[1].shape = StructuralTypeShape::Sum {
        cases: vec![terminal_psi::StructuralCaseDeclaration {
            id: id(1),
            identity: terminal_psi::TerminalIdentityIndex(8),
            fields: vec![payload],
            declaration_identity: Default::default(),
        }],
    };
    types[1].nominal_cleanup = Some(terminal_psi::NominalCleanupSelection {
        declaration: terminal_psi::NominalDeclarationIdentity::new(types[1].identity),
        cleanup_machine: Some(id(9)),
        authorized_consumers: vec![id(9)],
    });
    types[1].no_code_affine_cleanup = false;
    types[1].descriptor_cleanup = false;
    let mut module = terminal_psi::TerminalModule::for_entry(id(1));
    let mut cleanup = transferring(&[id(2)], &[], Vec::new());
    cleanup.id = id(9);
    module.machines.push(cleanup);
    module.types.structural_types = types.to_vec();

    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    analysis.module = Some(&module);
    let opened = analysis
        .regions
        .partition(RegionHandle::WHOLE_AVAILABLE, &[]);
    let protection = &mut analysis.roots[0].as_mut().unwrap().decomposition;
    protection.protect(Some(vec![Segment::Field(id(1))]));
    protection.protect(Some(vec![
        Segment::Field(id(1)),
        Segment::Case(id(1)),
        Segment::Field(id(3)),
    ]));
    let actions = analysis.dispose(id(1), opened, 2).unwrap();
    assert!(matches!(actions.as_slice(), [
        TerminalAffineCleanupAction::DiscardResidual(_),
        TerminalAffineCleanupAction::InvokeOwned(cleanup),
        TerminalAffineCleanupAction::RetireHome(_),
    ] if cleanup.cleanup_machine == id(9) && cleanup.subject.path == [StructuralPathSegment::Field(first)]));

    // The second field has no cleanup accepting it by value.
    analysis.roots[0]
        .as_mut()
        .unwrap()
        .decomposition
        .protect(Some(vec![Segment::Field(id(2))]));
    assert!(matches!(
        analysis.dispose(id(1), opened, 2),
        Err(Error::Violation {
            detail: "component cleanup cannot settle a surviving qualified field",
            ..
        })
    ));
}

#[test]
fn missing_module_handoffs_and_borrowed_window_join_violations_classify_precisely() {
    // 1. Nominal disposition checked without a module is a malformed handoff.
    let mut types = reconvergence_types();
    types[0].nominal_cleanup = Some(terminal_psi::NominalCleanupSelection {
        declaration: terminal_psi::NominalDeclarationIdentity::new(types[0].identity),
        cleanup_machine: Some(id(9)),
        authorized_consumers: vec![id(9)],
    });
    let machine = transferring(&[id(1)], &[], Vec::new());
    assert!(matches!(
        plan(&machine, &types),
        Err(Error::Malformed {
            detail: "nominal disposition requires its exact module",
            ..
        })
    ));

    // 2. Checking a fenced call while a borrowed window is open without a module is malformed.
    let plain_types = reconvergence_types();
    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&plain_types);
    let mut analysis = owned_analysis(&analysis_type_index);
    analysis.roots[0].as_mut().unwrap().owned = false;
    analysis.roots[0].as_mut().unwrap().parameter = true;
    analysis.roots[0].as_mut().unwrap().affine = true;
    analysis.borrowed_roots.push(0);
    analysis.lent_window_roots.push(0);
    let mut vacant = WorkState::default();
    vacant.regions.push(RegionHandle::WHOLE_VACANT);
    assert!(matches!(
        analysis.fenced(&vacant, fences::Reach::Calls(id(2)), Site::Operation(id(7))),
        Err(Error::Malformed {
            detail: "a call while an owned value is out of borrowed storage needs its exact module",
            site: Some(Site::Operation(op)),
        }) if op == id(7)
    ));

    // 3. Arrivals that disagree on an open window in borrowed storage violate ownership.md.
    use terminal_psi::{Block, SuccessorEdge, Terminator};
    let mut join_machine = transferring(&[id(1)], &[id(2)], Vec::new());
    join_machine.contract.structural_parameters[0].access = StructuralAccess::MutableBorrow;
    join_machine.contract.structural_parameters[0].multiplicity =
        terminal_psi::StructuralMultiplicity::Unrestricted;
    let edge = |raw, target, structural_arguments| SuccessorEdge {
        edge: id(raw),
        target: id(target),
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments,
        cleanup_actions: Vec::new().into(),
    };
    join_machine.blocks[0].terminator = Terminator::Conditional {
        condition: id(1),
        when_true: edge(
            1,
            2,
            vec![StructuralArgument {
                place: id(1),
                path: vec![StructuralPathSegment::Field(
                    terminal_psi::TerminalIdentityIndex(1),
                )]
                .into(),
                access: StructuralAccess::Owned,
            }]
            .into(),
        )
        .into(),
        when_false: edge(2, 3, Vec::new().into()).into(),
    };
    join_machine.blocks[1].terminator = Terminator::Jump {
        edge: id(3),
        target: id(3),
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments: Vec::new().into(),
        cleanup_actions: Vec::new().into(),
    };
    join_machine.blocks.push(Block::plain(
        id(3),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: id(4),
            cleanup_actions: Vec::new().into(),
        },
    ));
    let joined = plan(&join_machine, &plain_types);
    assert!(
        matches!(
            joined,
            Err(Error::Violation {
                detail: "arrivals that disagree on a window open in borrowed storage",
                site: Some(Site::Edge(_)),
            })
        ),
        "{joined:?}"
    );
}

#[test]
fn decomposition_and_borrowed_move_classify_violations_and_malformed_ir() {
    use terminal_psi::{Operation, OperationKind, OperationResult, TerminalModule};

    let make_op = |raw, kind| Operation {
        id: id(raw),
        kind,
        result: OperationResult::Unit,
        required_contract: None,
        static_reach_binding: None,
        suspension_crossing: None,
    };

    let types = reconvergence_types();
    let mut module = TerminalModule::declarations();
    module.types.structural_types = types.to_vec();
    let machine = transferring(&[id(1)], &[], Vec::new());
    module.machines.push(machine.clone());

    // 1. Decomposing a borrowed (non-owned) subject rejects as Violation, not Unsupported.
    let analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut analysis = owned_analysis(&analysis_type_index);
    analysis.module = Some(&module);
    analysis.body = Some(&module.machines[0]);
    let mut state = WorkState::default();
    state.regions.push(RegionHandle::WHOLE_AVAILABLE);
    let borrowed_decompose = make_op(
        10,
        OperationKind::DecomposeStructuralValue {
            subject: StructuralArgument {
                place: id(1),
                path: Vec::new().into(),
                access: StructuralAccess::MutableBorrow,
            },
        },
    );
    assert!(matches!(
        analysis.operation(&mut state, &borrowed_decompose, true),
        Err(Error::Violation {
            detail: "nominal decomposition requires owned storage without a borrow crossing",
            ..
        })
    ));

    // 2. Decomposing an already-moved (vacated) owned value rejects as Violation.
    let mut moved_state = WorkState::default();
    moved_state.regions.push(RegionHandle::WHOLE_VACANT);
    let owned_decompose = make_op(
        11,
        OperationKind::DecomposeStructuralValue {
            subject: StructuralArgument {
                place: id(1),
                path: Vec::new().into(),
                access: StructuralAccess::Owned,
            },
        },
    );
    assert!(matches!(
        analysis.operation(&mut moved_state, &owned_decompose, true),
        Err(Error::Violation {
            detail: "decomposition source is not a complete live value",
            ..
        })
    ));

    // 3. MoveStructuralField on a shared (non-owned, non-exclusive) tracked root rejects as Violation.
    let shared_analysis_type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let mut shared_analysis = owned_analysis(&shared_analysis_type_index);
    shared_analysis.roots[0].as_mut().unwrap().owned = false;
    shared_analysis.roots[0].as_mut().unwrap().exclusive = false;
    let mut shared_state = WorkState::default();
    shared_state.regions.push(RegionHandle::WHOLE_AVAILABLE);
    let move_field = make_op(
        12,
        OperationKind::MoveStructuralField {
            source: id(1),
            path: Vec::new(),
            field: None,
        },
    );
    assert!(matches!(
        shared_analysis.operation(&mut shared_state, &move_field, true),
        Err(Error::Violation {
            detail: "a borrowed move requires its incoming mutable loan",
            ..
        })
    ));

    // 4. MoveStructuralField on an owned root without a Referent crossing is Malformed.
    let mut owned_window_state = WorkState::default();
    owned_window_state
        .regions
        .push(RegionHandle::WHOLE_AVAILABLE);
    assert!(matches!(
        analysis.operation(&mut owned_window_state, &move_field, true),
        Err(Error::Malformed {
            detail: "an owned storage window requires an exclusive reference crossing",
            ..
        })
    ));

    // 5. MoveStructuralField with a Referent path on an undeclared place is Malformed.
    let missing_carrier_move = make_op(
        13,
        OperationKind::MoveStructuralField {
            source: id(99),
            path: vec![StructuralPathSegment::Referent],
            field: None,
        },
    );
    assert!(matches!(
        analysis.operation(&mut owned_window_state, &missing_carrier_move, true),
        Err(Error::Malformed {
            detail: "a borrowed extraction has no reference carrier type",
            ..
        })
    ));

    // 6. dispose_components with an absent nominal cleanup target is Malformed.
    let mut cleanup_types = types.clone();
    cleanup_types[0].no_code_affine_cleanup = false;
    cleanup_types[0].nominal_cleanup = Some(terminal_psi::NominalCleanupSelection {
        declaration: terminal_psi::NominalDeclarationIdentity::new(cleanup_types[0].identity),
        cleanup_machine: Some(id(99)),
        authorized_consumers: vec![id(99)],
    });
    let mut cleanup_module = TerminalModule::declarations();
    cleanup_module.types.structural_types = cleanup_types.to_vec();
    cleanup_module.machines.push(machine);
    let cleanup_analysis_type_index =
        crate::descriptor_lifetimes::StructuralTypeIndex::new(&cleanup_types);
    let mut cleanup_analysis = owned_analysis(&cleanup_analysis_type_index);
    cleanup_analysis.module = Some(&cleanup_module);
    let mut actions = Vec::new();
    assert!(matches!(
        cleanup_analysis.dispose_components(
            id(1),
            id(1),
            RegionHandle::WHOLE_AVAILABLE,
            Vec::new(),
            4,
            &mut actions
        ),
        Err(Error::Malformed {
            detail: "owned cleanup target is absent",
            ..
        })
    ));
}

#[test]
fn claim_custody_splits_open_vacancies_and_stable_discards_classify_as_violations() {
    use terminal_psi::{Operation, OperationKind, OperationResult, TerminalAccessorKind};

    // Outer record (id 1) owns an intrinsic linear claim on the whole record,
    // and has a fixed-array field `f1` holding claimed elements.
    let mut types = transfer_only_types(true);
    types[0].owns_linear_claim = true;
    types[1].shape = terminal_psi::StructuralTypeShape::FixedArray {
        element: id(3),
        length: terminal_psi::ArrayExtent::Literal(2),
    };
    let field_one = types[0].shape.direct_fields().unwrap()[0].identity;
    let machine = transferring(&[id(1)], &[id(2)], Vec::new());
    let (mut flow, mut state) =
        claims::Flow::new(&machine, &types, claims::Mode::Publish, |_| None).unwrap();

    // 1. Projected move out of a record with an intrinsic whole-record claim -> Violation.
    let sub_field = StructuralArgument {
        place: id(1),
        path: vec![StructuralPathSegment::Field(field_one)].into(),
        access: StructuralAccess::Owned,
    };
    assert!(matches!(
        flow.successor(&mut state, &machine, id(2), &[sub_field]),
        Err(Error::Violation {
            detail: "a projected move would split an intrinsic logical claim",
            ..
        })
    ));

    // 2. Stable Read targeting a local field holding a resident claim -> Violation.
    let boundary_op = Operation {
        id: id(20),
        kind: OperationKind::BoundaryCall {
            boundary: id(1),
            arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            completion_receipts: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
        },
        result: OperationResult::Unit,
        required_contract: None,
        static_reach_binding: None,
        suspension_crossing: None,
    };
    let whole_local = StructuralArgument::whole(id(1), StructuralAccess::Owned);
    assert!(matches!(
        flow.placed(
            &mut state,
            &boundary_op,
            TerminalAccessorKind::Read,
            claims::FieldCustody::Local {
                resident: &whole_local,
                incoming: false,
                indexed: None,
            },
            true,
        ),
        Err(Error::Violation {
            detail: "stable access would copy or discard a resident logical claim",
            ..
        })
    ));

    // 3. Runtime-indexed stable Take inside an array field whose enclosing record owns an
    //    intrinsic logical claim -> Violation.
    let indexed_argument = StructuralArgument {
        place: id(1),
        path: vec![
            StructuralPathSegment::Field(field_one),
            StructuralPathSegment::RuntimeIndex {
                index: id(1),
                obligation: id(1),
            },
        ]
        .into(),
        access: StructuralAccess::Owned,
    };
    assert!(matches!(
        flow.placed(
            &mut state,
            &boundary_op,
            TerminalAccessorKind::Take,
            claims::FieldCustody::Local {
                resident: &indexed_argument,
                incoming: false,
                indexed: Some(claims::IndexedField {
                    length: 1,
                    structural_type: id(2),
                    multiplicity: terminal_psi::StructuralMultiplicity::Linear,
                }),
            },
            true,
        ),
        Err(Error::Violation {
            detail: "a runtime-indexed transfer would split an intrinsic logical claim",
            ..
        })
    ));

    // 4. Opening a runtime-indexed vacancy on an unsplit array and returning normally -> Violation.
    let mut array_types = transfer_only_types(true);
    array_types[0].owns_linear_claim = false;
    array_types[1].shape = terminal_psi::StructuralTypeShape::FixedArray {
        element: id(3),
        length: terminal_psi::ArrayExtent::Literal(2),
    };
    let mut take_op = boundary_op;
    take_op.result = OperationResult::Structural(terminal_psi::SlabItem::new(
        terminal_psi::StructuralOperationResult {
            place: id(2),
            structural_type: id(3),
            multiplicity: terminal_psi::StructuralMultiplicity::Linear,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        },
    ));
    let mut array_machine = transferring(&[id(1)], &[id(3)], Vec::new());
    array_machine.blocks[0].operations.push(take_op.clone());
    let (mut array_flow, mut array_state) =
        claims::Flow::new(&array_machine, &array_types, claims::Mode::Publish, |_| {
            None
        })
        .unwrap();
    array_flow
        .placed(
            &mut array_state,
            &take_op,
            TerminalAccessorKind::Take,
            claims::FieldCustody::Local {
                resident: &indexed_argument,
                incoming: false,
                indexed: Some(claims::IndexedField {
                    length: 1,
                    structural_type: id(2),
                    multiplicity: terminal_psi::StructuralMultiplicity::Linear,
                }),
            },
            true,
        )
        .expect("runtime-indexed take of a linear array element opens a tracked vacancy");
    assert!(matches!(
        array_state.require_empty_return(),
        Err(Error::Violation {
            detail: "a normal return leaves a runtime-indexed vacancy open",
            ..
        })
    ));
}

#[test]
fn only_carried_residences_must_agree_before_successor_binding() {
    let types = reconvergence_types();
    let type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let machine = transferring(
        &[id(1), id(1)],
        &[id(1)],
        vec![StructuralArgument::whole(id(1), StructuralAccess::Owned)],
    );
    let mut analysis = owned_analysis(&type_index);
    analysis.roots.resize(3, analysis.roots[0].clone());
    let target = machine.blocks[1].id;
    let source = WorkState {
        regions: vec![
            RegionHandle::WHOLE_AVAILABLE,
            RegionHandle::WHOLE_AVAILABLE,
            RegionHandle::NONE,
        ],
        active: vec![id(1), id(2)],
        ..WorkState::default()
    };
    let destination = WorkState {
        regions: vec![
            RegionHandle::NONE,
            RegionHandle::NONE,
            RegionHandle::WHOLE_AVAILABLE,
        ],
        active: vec![id(3)],
        ..WorkState::default()
    };
    let live = LiveBits::empty_for_blocks(2);
    let entering = EnteringTable::from_states(&[None, Some(destination.clone())]);
    let mut walk = |raw, bound_by| {
        analysis.residences = vec![(
            raw,
            Residence {
                bound_by,
                path: vec![],
                live: vec![(target, 0)],
            },
        )];
        analysis.walk(
            &machine,
            machine.entry,
            source.clone(),
            &live,
            false,
            FrontierPass::CheckJoins(&entering),
        )
    };
    // A capture of the destination starts after the old owners are disposed.
    let arrivals = walk(2, Some(target)).unwrap();
    assert_eq!(arrivals.states[0].regions, destination.regions);
    // The same live position for a predecessor home cannot excuse losing it.
    assert!(matches!(
        walk(1, None),
        Err(Error::Violation {
            detail: "arrivals that disagree on a window held by a live reference",
            site: Some(Site::Edge(_)),
        })
    ));
}

#[test]
fn multi_case_sum_vacancy_requires_every_declared_case_moved_out() {
    use semantic_vocabulary::StructuralCaseId;
    use terminal_psi::{
        StructuralCaseDeclaration, StructuralPathSegment as Path, StructuralTypeShape,
        TerminalIdentityIndex as Identity,
    };

    let mut types = reconvergence_types();
    let fields = types[0].shape.direct_fields().unwrap().to_vec();
    let mut second_payload = fields[1].clone();
    second_payload.id = StructuralFieldId::new(5).unwrap();
    second_payload.identity = Identity(5);
    let mut third_payload = fields[1].clone();
    third_payload.id = StructuralFieldId::new(6).unwrap();
    third_payload.identity = Identity(6);

    let first_case = StructuralCaseDeclaration {
        declaration_identity: Default::default(),
        id: StructuralCaseId::new(1).unwrap(),
        identity: Identity(10),
        fields: vec![fields[1].clone()],
    };
    let second_case = StructuralCaseDeclaration {
        declaration_identity: Default::default(),
        id: StructuralCaseId::new(2).unwrap(),
        identity: Identity(11),
        fields: vec![second_payload],
    };
    let root = StructuralTypeId::new(1).unwrap();
    let moved_both = vec![
        vec![
            Path::Case(StructuralCaseId::new(1).unwrap()),
            Path::Field(Identity(2)),
        ],
        vec![
            Path::Case(StructuralCaseId::new(2).unwrap()),
            Path::Field(Identity(5)),
        ],
    ];

    // Moving the sole payload field out of every declared case vacates the sum.
    types[0].shape = StructuralTypeShape::Sum {
        cases: vec![first_case.clone(), second_case.clone()],
    };
    assert!(crate::structural_region_is_vacant(
        &types,
        root,
        &moved_both,
        &[],
        &|_, _| false,
    ));

    // A third unmoved case keeps the sum non-vacant (fail closed).
    types[0].shape = StructuralTypeShape::Sum {
        cases: vec![
            first_case.clone(),
            second_case.clone(),
            StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: StructuralCaseId::new(3).unwrap(),
                identity: Identity(12),
                fields: vec![third_payload],
            },
        ],
    };
    assert!(!crate::structural_region_is_vacant(
        &types,
        root,
        &moved_both,
        &[],
        &|_, _| false,
    ));

    // A nullary/unit case has no moved payload and keeps the sum non-vacant.
    types[0].shape = StructuralTypeShape::Sum {
        cases: vec![
            first_case,
            second_case,
            StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: StructuralCaseId::new(3).unwrap(),
                identity: Identity(13),
                fields: Vec::new(),
            },
        ],
    };
    assert!(!crate::structural_region_is_vacant(
        &types,
        root,
        &moved_both,
        &[],
        &|_, _| false,
    ));
}

#[test]
fn sparse_entering_table_matches_dense_meet_load_and_rejects_mismatches() {
    let place = |raw: u64| PlaceId::new(raw).expect("place");
    let place_count = 64usize;
    let erased_len = 64usize;
    let borrowed_roots = [1usize, 17usize];
    let mut pool = RegionPool::default();

    let mut first = WorkState {
        regions: vec![RegionHandle::NONE; place_count],
        erased_sources: vec![None; erased_len],
        active: vec![place(5), place(40)],
        ..WorkState::default()
    };
    first.regions[1] = RegionHandle::WHOLE_AVAILABLE;
    first.regions[17] = RegionHandle::WHOLE_AVAILABLE;
    first.regions[4] = RegionHandle::WHOLE_AVAILABLE;
    first.regions[39] = RegionHandle::WHOLE_AVAILABLE;
    first.erased_sources[4] = Some(false);
    first.erased_sources[39] = Some(false);

    let mut entering = EnteringTable::default();
    entering.reset_for(2, place_count, erased_len);
    entering.store_from_sparse(0, &first, &borrowed_roots);
    assert!(entering.is_present(0));
    assert!(!entering.is_present(1));
    assert_eq!(entering.region_at(0, 1), RegionHandle::WHOLE_AVAILABLE);
    assert_eq!(entering.region_at(0, 4), RegionHandle::WHOLE_AVAILABLE);
    assert_eq!(entering.region_at(0, 39), RegionHandle::WHOLE_AVAILABLE);
    assert_eq!(entering.region_at(0, 12), RegionHandle::NONE);
    assert!(entering.matches_work_state_sparse(0, &first, Some(&borrowed_roots), &pool));

    // Positive: identical arrival reports unchanged.
    let mut scratch_active = Vec::new();
    assert!(
        !entering
            .meet_with(
                0,
                &first,
                Some(&borrowed_roots),
                &mut pool,
                &mut scratch_active
            )
            .expect("identical meet")
    );

    // Positive: second arrival drops place(40) (whole retired) and leaves place(5) live.
    let mut second = WorkState::default();
    second.copy_from(&first);
    second.regions[39] = RegionHandle::NONE;
    second.erased_sources[39] = Some(true);
    second.active = vec![place(5)];
    assert!(
        entering
            .meet_with(
                0,
                &second,
                Some(&borrowed_roots),
                &mut pool,
                &mut scratch_active
            )
            .expect("shrinking meet")
    );
    assert_eq!(entering.region_at(0, 4), RegionHandle::WHOLE_AVAILABLE);
    assert_eq!(entering.region_at(0, 39), RegionHandle::NONE);

    // Positive: sparse load into a dirty WorkState clears stale active/borrowed slots.
    let mut dirty = WorkState::default();
    dirty.copy_from_sparse(&first, &borrowed_roots);
    entering.load_into_sparse(0, &mut dirty, &borrowed_roots);
    assert_eq!(dirty.regions[39], RegionHandle::NONE);
    assert_eq!(dirty.regions[4], RegionHandle::WHOLE_AVAILABLE);
    assert_eq!(dirty.erased_sources[39], Some(true));
    assert_eq!(dirty.active, vec![place(5)]);
    assert!(entering.matches_work_state_sparse(0, &dirty, Some(&borrowed_roots), &pool));

    // Negative: extra live borrowed slot disagrees with sparse stored state.
    let mut extra_slot = WorkState::default();
    extra_slot.copy_from_sparse(&dirty, &borrowed_roots);
    extra_slot.regions[1] = RegionHandle::WHOLE_VACANT;
    assert!(!entering.matches_work_state_sparse(0, &extra_slot, Some(&borrowed_roots), &pool));

    // Negative: nominal component partition mismatch is refused.
    let mut partitioned = WorkState::default();
    partitioned.copy_from(&dirty);
    partitioned.regions[4] = pool.partition(RegionHandle::WHOLE_AVAILABLE, &[]);
    assert!(matches!(
        entering.meet_with(
            0,
            &partitioned,
            Some(&borrowed_roots),
            &mut pool,
            &mut scratch_active
        ),
        Err(Error::Unsupported {
            detail: "arrivals disagree on the nominal component partition",
            ..
        })
    ));

    // Negative: reversed active establishment order at reconvergence is refused.
    entering.store_from_sparse(1, &first, &borrowed_roots);
    let mut reversed = WorkState::default();
    reversed.copy_from(&first);
    reversed.active.reverse();
    assert!(matches!(
        entering.meet_with(
            1,
            &reversed,
            Some(&borrowed_roots),
            &mut pool,
            &mut scratch_active
        ),
        Err(Error::Unsupported {
            detail: "owned homes established in different orders at a reconvergence",
            ..
        })
    ));

    // Positive + negative: `has_runtime_selector` stays false for static segments
    // and flips true once a runtime index child is allocated.
    let mut selector_pool = RegionPool::default();
    let static_path = [AffineSegment::Static(Segment::Field(
        semantic_vocabulary::StructuralFieldId::new(1).expect("field 1"),
    ))];
    let _ = selector_pool.set_with(
        RegionHandle::WHOLE_AVAILABLE,
        &static_path,
        false,
        &mut static_index_relation,
    );
    assert!(!selector_pool.has_runtime_selector());
    let runtime_path = [AffineSegment::RuntimeIndex(
        semantic_vocabulary::ValueId::new(1).expect("value 1"),
    )];
    let _ = selector_pool.set_with(
        RegionHandle::WHOLE_AVAILABLE,
        &runtime_path,
        false,
        &mut static_index_relation,
    );
    assert!(selector_pool.has_runtime_selector());
}

#[test]
fn bitset_work_state_matches_sparse_table_across_large_place_set_and_joins() {
    let place_count = 320usize;
    let mut borrowed_roots: Vec<usize> = (0..160).collect();
    borrowed_roots.sort_unstable();
    let mut pool = RegionPool::default();

    let mut first = WorkState {
        regions: vec![RegionHandle::NONE; place_count],
        active: vec![id(201), id(250), id(319)],
        ..WorkState::default()
    };
    first.regions[3] = RegionHandle::WHOLE_AVAILABLE;
    first.regions[77] = RegionHandle::WHOLE_VACANT;
    first.regions[155] = RegionHandle::WHOLE_AVAILABLE;
    first.regions[200] = RegionHandle::WHOLE_AVAILABLE;
    first.regions[249] = RegionHandle::WHOLE_AVAILABLE;
    first.regions[318] = RegionHandle::WHOLE_VACANT;
    first.sync_bitsets_from_regions();
    assert_eq!(first.live_count, 6);
    assert!(first.has_any_non_whole());

    let mut second = WorkState {
        regions: vec![RegionHandle::NONE; place_count],
        active: vec![id(201), id(319)],
        ..WorkState::default()
    };
    second.regions[3] = RegionHandle::WHOLE_AVAILABLE;
    second.regions[77] = RegionHandle::WHOLE_AVAILABLE;
    second.regions[200] = RegionHandle::WHOLE_AVAILABLE;
    second.regions[318] = RegionHandle::WHOLE_AVAILABLE;
    second.sync_bitsets_from_regions();
    assert_eq!(second.live_count, 4);
    assert!(!second.has_any_non_whole());

    let mut copied = WorkState::default();
    copied.copy_from_sparse(&first, &borrowed_roots);
    assert_eq!(copied, first);
    assert_eq!(copied.live_count, first.live_count);
    assert!(copied.bitsets_synced);

    copied.copy_from_sparse(&second, &borrowed_roots);
    assert_eq!(copied, second);
    assert_eq!(copied.live_count, second.live_count);
    assert!(!copied.has_any_non_whole());

    let mut entering = EnteringTable::default();
    entering.reset_for(2, place_count, 0);
    entering.store_from_sparse(0, &first, &borrowed_roots);
    assert!(entering.matches_work_state_sparse(0, &first, Some(&borrowed_roots), &pool));
    assert!(!entering.matches_work_state_sparse(0, &second, Some(&borrowed_roots), &pool));

    let mut scratch_active = Vec::new();
    let changed = entering
        .meet_with(
            0,
            &second,
            Some(&borrowed_roots),
            &mut pool,
            &mut scratch_active,
        )
        .expect("compatible join succeeds");
    assert!(changed);

    let mut loaded = WorkState::default();
    entering.load_into_sparse(0, &mut loaded, &borrowed_roots);
    assert_eq!(loaded.live_count, 4);
    assert_eq!(loaded.regions[3], RegionHandle::WHOLE_AVAILABLE);
    assert_eq!(loaded.regions[77], RegionHandle::WHOLE_VACANT);
    assert_eq!(loaded.regions[155], RegionHandle::NONE);
    assert_eq!(loaded.regions[200], RegionHandle::WHOLE_AVAILABLE);
    assert_eq!(loaded.regions[249], RegionHandle::NONE);
    assert_eq!(loaded.regions[318], RegionHandle::WHOLE_VACANT);
    assert_eq!(loaded.active, vec![id(201), id(319)]);
    assert!(entering.matches_work_state_sparse(0, &loaded, Some(&borrowed_roots), &pool));

    // Negative twin: conflicting active order must still refuse!
    let mut bad_order = second.clone();
    bad_order.active = vec![id(319), id(201)];
    assert!(
        entering
            .meet_with(
                0,
                &bad_order,
                Some(&borrowed_roots),
                &mut pool,
                &mut scratch_active
            )
            .is_err(),
        "mismatched active order at join must refuse"
    );
}

fn pack_module_into_cleared_slab(
    module: &terminal_psi::TerminalModule,
) -> (
    WaveBodySlab,
    Vec<MachineBodySpan>,
    terminal_psi::TerminalModule,
) {
    let mut builder = terminal_psi::machines::body_slab::WaveBodyBuilder::new(0);
    let spans: Vec<MachineBodySpan> = module
        .machines
        .iter()
        .map(|machine| builder.push_blocks(&machine.blocks))
        .collect();
    let slab = builder.finish();
    let mut cleared = module.clone();
    for machine in &mut cleared.machines {
        machine.blocks.clear();
    }
    assert!(cleared.machines.iter().all(|m| m.blocks.is_empty()));
    (slab, spans, cleared)
}

fn pack_machine_into_cleared_slab(
    machine: &TerminalMachine,
) -> (WaveBodySlab, MachineBodySpan, TerminalMachine) {
    let mut builder = terminal_psi::machines::body_slab::WaveBodyBuilder::new(0);
    let span = builder.push_blocks(&machine.blocks);
    let slab = builder.finish();
    let mut cleared = machine.clone();
    cleared.blocks.clear();
    assert!(cleared.blocks.is_empty());
    (slab, span, cleared)
}

#[test]
fn slab_completion_checks_the_actual_write_with_cleared_blocks() {
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, Proposition, ScalarTerm, ScalarType,
    };
    use terminal_psi::{
        ContractClause, Operation, OperationKind, OperationResult, RegisterAccessEvent,
        ValueDeclaration,
    };

    let integer = |bits| IntegerType::new(IntegerSign::Unsigned, bits).unwrap();
    let literal = |bits, value| ScalarTerm::Integer {
        scalar_type: integer(bits),
        value: IntegerValue::Unsigned(value),
    };
    let constant = |slot, bits, value| {
        Operation::unsuspended(
            id(slot),
            OperationResult::Scalar(ValueDeclaration {
                secrecy: Default::default(),
                id: id(slot),
                scalar_type: ScalarType::Integer(integer(bits)),
                qualifications: Default::default(),
            }),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(value),
            },
        )
    };
    let write = |slot| {
        Operation::unsuspended(
            id(slot),
            OperationResult::Unit,
            OperationKind::RegisterAccess {
                service: None,
                event: RegisterAccessEvent::PortWrite {
                    port: id(1),
                    value: id(2),
                },
            },
        )
    };
    let mut machine = returning_relay(true);
    machine.contract.ensures.push(ContractClause {
        obligation: id(1),
        proposition: Proposition::PortWritten {
            port: literal(16, 32),
            byte: literal(8, 32),
        },
    });
    for (byte, writes) in [(32, 1), (32, 0), (32, 2), (33, 1)] {
        let mut ops = vec![constant(1, 16, 32), constant(2, 8, byte)];
        ops.extend((3..3 + writes).map(write));
        machine.blocks[0].operations = ops.into();
        let (slab, span, cleared) = pack_machine_into_cleared_slab(&machine);
        let result = walk::compute_must_execute_completion_effect(
            &cleared,
            BodyView::Slab { slab: &slab, span },
            0,
            true,
        );
        if writes > 1 || byte != 32 {
            assert!(result.is_err());
        } else {
            assert_eq!(result.unwrap(), vec![writes == 1; 2]);
        }
    }
}

fn assert_unavailable_eq(left: &Unavailable, right: &Unavailable) {
    assert_eq!(left.site, right.site);
    assert_eq!(left.place, right.place);
    assert_eq!(left.reason, right.reason);
}

fn assert_plan_eq(left: &Plan, right: &Plan) {
    assert_eq!(left.affine_roots, right.affine_roots);
    assert_eq!(left.scheduled_roots, right.scheduled_roots);
    assert_eq!(left.copyable_owned_roots, right.copyable_owned_roots);
    assert_eq!(left.cleanup, right.cleanup);
    assert_eq!(left.stores, right.stores);
    assert_eq!(left.unavailable.len(), right.unavailable.len());
    for (l, r) in left.unavailable.iter().zip(&right.unavailable) {
        assert_unavailable_eq(l, r);
    }
    assert_eq!(left.reference_ends.len(), right.reference_ends.len());
    for (l, r) in left.reference_ends.iter().zip(&right.reference_ends) {
        assert_eq!(l.at, r.at);
        assert_eq!(l.source, r.source);
        assert_eq!(l.structural_type, r.structural_type);
    }
    assert_eq!(left.borrowed_header_ends, right.borrowed_header_ends);
    assert_eq!(left.claims, right.claims);
    assert_eq!(left.graphed_machines, right.graphed_machines);
}

fn assert_error_matches(left: &Error, right: &Error) {
    assert_eq!(format!("{left:?}"), format!("{right:?}"));
}

#[test]
fn slab_plan_verify_claims_and_fences_match_blocks_with_cleared_machine_blocks() {
    use semantic_vocabulary::{ContractId, EdgeId, MachineId, OperationId};
    use terminal_psi::{
        Block, MachineContract, Operation, OperationKind, OperationResult,
        RegisterTargetApplicability, TerminalModule, Terminator,
    };

    // 1. Standalone + module-backed owned relay with affine & linear transfers and claims.
    for linear in [false, true] {
        let types = transfer_only_types(linear);
        let machine = returning_relay(linear);
        let (slab, span, cleared_machine) = pack_machine_into_cleared_slab(&machine);

        let expected_plan = plan(&machine, &types).expect("block plan");
        let actual_plan = plan_slab(&cleared_machine, &types, &slab, span).expect("slab plan");
        assert_plan_eq(&expected_plan, &actual_plan);

        let expected_verify = verify(&machine, &types).expect("block verify");
        let actual_verify =
            verify_slab(&cleared_machine, &types, &slab, span).expect("slab verify");
        assert_plan_eq(&expected_verify, &actual_verify);

        let mut module = TerminalModule::for_entry(machine.id);
        module.types.structural_types = types.to_vec();
        module.machines.push(machine.clone());
        let (mod_slab, spans, cleared_module) = pack_module_into_cleared_slab(&module);

        let p_blk = plan_in(&module, machine.id).expect("plan_in");
        let p_slb =
            plan_in_slab(&cleared_module, machine.id, &mod_slab, &spans).expect("plan_in_slab");
        assert_plan_eq(&p_blk, &p_slb);

        let v_blk = verify_in(&module, machine.id).expect("verify_in");
        let v_slb =
            verify_in_slab(&cleared_module, machine.id, &mod_slab, &spans).expect("verify_in_slab");
        assert_plan_eq(&v_blk, &v_slb);

        let pc_blk = plan_claims_in(&module, machine.id).expect("plan_claims_in");
        let pc_slb = plan_claims_in_slab(&cleared_module, machine.id, &mod_slab, &spans)
            .expect("plan_claims_in_slab");
        assert_eq!(pc_blk, pc_slb);

        // Install published claims, verify both ways with cleared blocks.
        let mut verified_module = module.clone();
        pc_blk
            .install(&mut verified_module.machines[0])
            .expect("install claims");
        let (ver_slab, ver_spans, cleared_verified) =
            pack_module_into_cleared_slab(&verified_module);

        let vc_blk = verify_claims_in(&verified_module, machine.id).expect("verify_claims_in");
        let vc_slb = verify_claims_in_slab(&cleared_verified, machine.id, &ver_slab, &ver_spans)
            .expect("verify_claims_in_slab");
        assert_eq!(vc_blk, vc_slb);

        // MachineAffine::new_slab, from_analyses_slab, and with_body_slab parity.
        let ma_blk = MachineAffine::new(&verified_module, machine.id).unwrap();
        let ma_slb =
            MachineAffine::new_slab(&cleared_verified, machine.id, &ver_slab, &ver_spans).unwrap();
        let analyses = crate::ModuleAnalyses::new(&cleared_verified).unwrap();
        let ma_anl =
            MachineAffine::from_analyses_slab(&analyses, machine.id, &ver_slab, &ver_spans)
                .unwrap();
        let ma_reb = MachineAffine::new(&cleared_verified, machine.id)
            .unwrap()
            .with_body_slab(&ver_slab, &ver_spans)
            .unwrap();

        assert_plan_eq(
            &ma_blk.plan_with_claims().unwrap(),
            &ma_slb.plan_with_claims().unwrap(),
        );
        assert_plan_eq(
            &ma_blk.plan_for_publication(true).unwrap(),
            &ma_anl.plan_for_publication(true).unwrap(),
        );
        let (vp_blk, vc_res_blk) = ma_blk.verify_with_claims().unwrap();
        let (vp_slb, vc_res_slb) = ma_slb.verify_with_claims().unwrap();
        let (vp_reb, vc_res_reb) = ma_reb.verify_with_claims().unwrap();
        assert_plan_eq(&vp_blk, &vp_slb);
        assert_plan_eq(&vp_blk, &vp_reb);
        assert_eq!(vc_res_blk.unwrap(), vc_res_slb.unwrap());
        assert_eq!(vc_res_reb.unwrap(), vc_blk);

        // plan_reference_ends_slab parity with empty candidate table.
        let candidates = crate::reference_ends::Candidates::default();
        let re_blk = plan_reference_ends(&verified_module, machine.id, &candidates).unwrap();
        let re_slb = plan_reference_ends_slab(
            &cleared_verified,
            machine.id,
            &ver_slab,
            &ver_spans,
            &candidates,
        )
        .unwrap();
        assert_plan_eq(&re_blk, &re_slb);
    }

    // 2. Call-fence propagation parity across caller -> callee with cleared blocks on both.
    let mut fence_module = TerminalModule::for_entry(MachineId::new(1).unwrap());
    let mut callee_contract = MachineContract::empty(ContractId::new(2).unwrap());
    callee_contract.published_service_ceiling = vec![id(1)];
    let callee = TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: MachineId::new(2).unwrap(),
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: id(1),
        blocks: vec![Block::plain(
            id(1),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        )]
        .into(),
        contract: callee_contract,
    };
    let mut caller_block = Block::plain(
        id(1),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    caller_block.operations = vec![Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Unit,
        OperationKind::CallUnit {
            callee: MachineId::new(2).unwrap(),
            arguments: Default::default(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            structural_arguments: Default::default(),
            claim_transfers: Default::default(),
            requirement_obligations: Default::default(),
            crash_continuations: Default::default(),
        },
    )]
    .into();
    let caller = TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: MachineId::new(1).unwrap(),
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: id(1),
        blocks: vec![caller_block].into(),
        contract: MachineContract::empty(ContractId::new(1).unwrap()),
    };
    fence_module.machines.push(caller);
    fence_module.machines.push(callee);
    let (fence_slab, fence_spans, cleared_fence_mod) = pack_module_into_cleared_slab(&fence_module);
    let fences_blk = fences::CallFences::new(&fence_module);
    let fences_slb = fences::CallFences::new_slab(&cleared_fence_mod, &fence_slab, &fence_spans);
    assert_eq!(
        fences_blk.machine(MachineId::new(1).unwrap()),
        Some(CallFence::ServiceReach)
    );
    assert_eq!(
        fences_blk.machine(MachineId::new(1).unwrap()),
        fences_slb.machine(MachineId::new(1).unwrap())
    );
    assert_eq!(
        fences_blk.machine(MachineId::new(2).unwrap()),
        fences_slb.machine(MachineId::new(2).unwrap())
    );

    // 3. Negative twin: missing span refuses cleanly (fail-closed, no panic).
    let err = MachineAffine::new_slab(
        &cleared_fence_mod,
        MachineId::new(2).unwrap(),
        &fence_slab,
        &fence_spans[..1],
    );
    assert!(matches!(err, Err(Error::Malformed { .. })));

    // 4. Negative twin: tampered cleanup schedule refuses identically on slab with cleared blocks.
    let types = transfer_only_types(false);
    let mut bad_machine = returning_relay(false);
    bad_machine.blocks[1].terminator = Terminator::ReturnUnit {
        edge: EdgeId::new(2).unwrap(),
        cleanup_actions: Vec::new().into(),
    };
    let (bad_slab, bad_span, cleared_bad) = pack_machine_into_cleared_slab(&bad_machine);
    let blk_err = verify(&bad_machine, &types).unwrap_err();
    let slb_err = verify_slab(&cleared_bad, &types, &bad_slab, bad_span).unwrap_err();
    assert_error_matches(&blk_err, &slb_err);
}

#[test]
fn slab_transferred_input_liveness_and_index_relations_match_blocks_with_cleared_machine_blocks() {
    use semantic_vocabulary::{
        BlockId, BooleanWidth, ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue,
        MachineId, OperationId, PlaceId, ScalarType, StructuralPlaceKind, ValueId,
    };
    use terminal_psi::{
        Block, MachineContract, Operation, OperationKind, OperationResult,
        RegisterTargetApplicability, StructuralPlaceDeclaration, SuccessorEdge, TerminalModule,
        Terminator, ValueDeclaration,
    };

    // 1. Double-move `transferred_input_at_slab` parity with cleared `machine.blocks`.
    let types = transfer_only_types(false);
    let mut dbl = transferring(
        &[id(3)],
        &[id(3)],
        vec![StructuralArgument::whole(id(1), StructuralAccess::Owned)],
    );
    dbl.structural_places.push(StructuralPlaceDeclaration {
        id: PlaceId::new(3).unwrap(),
        kind: StructuralPlaceKind::OperationResult {
            producer: OperationId::new(1).unwrap(),
            structural_type: id(3),
        },
    });
    dbl.structural_places.push(StructuralPlaceDeclaration {
        id: PlaceId::new(4).unwrap(),
        kind: StructuralPlaceKind::OperationResult {
            producer: OperationId::new(2).unwrap(),
            structural_type: id(3),
        },
    });
    let mk_move = |op_id: u64, dst: u64| {
        Operation::unsuspended(
            OperationId::new(op_id).unwrap(),
            OperationResult::Structural(
                terminal_psi::StructuralOperationResult {
                    place: PlaceId::new(dst).unwrap(),
                    structural_type: id(3),
                    multiplicity: terminal_psi::StructuralMultiplicity::Affine,
                    qualifications: Default::default(),
                    projected_qualifications: Default::default(),
                    additional_input_qualifications: Default::default(),
                    qualification_establishments: Default::default(),
                    claims: Default::default(),
                }
                .into(),
            ),
            OperationKind::MoveStructuralValue {
                source: StructuralArgument::whole(id(1), StructuralAccess::Owned),
            },
        )
    };
    dbl.blocks[0].operations = vec![mk_move(1, 3), mk_move(2, 4)].into();
    let mut module = TerminalModule::for_entry(dbl.id);
    module.types.structural_types = types.to_vec();
    module.machines.push(dbl.clone());
    let (dbl_slab, dbl_span, cleared_dbl) = pack_machine_into_cleared_slab(&dbl);
    let expected_moved = transferred_input_at(&module, &dbl, None).expect("double move detected");
    let actual_moved = transferred_input_at_slab(&module, &cleared_dbl, &dbl_slab, dbl_span, None)
        .expect("slab double move detected");
    assert_unavailable_eq(&expected_moved, &actual_moved);
    let expected_req =
        transferred_input_at(&module, &dbl, Some(OperationId::new(2).unwrap())).unwrap();
    let actual_req = transferred_input_at_slab(
        &module,
        &cleared_dbl,
        &dbl_slab,
        dbl_span,
        Some(OperationId::new(2).unwrap()),
    )
    .unwrap();
    assert_unavailable_eq(&expected_req, &actual_req);

    // 2. `borrowed_address_liveness_slab` parity on a borrowed backedge loop with cleared blocks.
    let backedge = borrowed_backedge(StructuralAccess::MutableBorrow);
    let (be_slab, be_span, cleared_be) = pack_machine_into_cleared_slab(&backedge);
    let live_blk = borrowed_address_liveness(&backedge, &types).expect("block liveness");
    let live_slb = borrowed_address_liveness_slab(&cleared_be, &types, &be_slab, be_span)
        .expect("slab liveness");
    for blk_raw in 1..=2u64 {
        for pos in 0..=2u32 {
            let at = (BlockId::new(blk_raw).unwrap(), pos);
            assert_eq!(
                live_blk.is_live(PlaceId::new(2).unwrap(), at),
                live_slb.is_live(PlaceId::new(2).unwrap(), at),
                "mismatch at {at:?}"
            );
        }
    }

    // 3. `IndexRelations` slab parity (`new_slab`, `with_module_slab`, `with_arrival_obligations_slab`).
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let bool_ty = ScalarType::BooleanBits(BooleanWidth::BYTE);
    let mut idx_contract = MachineContract::empty(ContractId::new(1).unwrap());
    idx_contract.parameters = vec![
        ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: u64_ty,
            qualifications: Default::default(),
            secrecy: Default::default(),
        },
        ValueDeclaration {
            id: ValueId::new(2).unwrap(),
            scalar_type: u64_ty,
            qualifications: Default::default(),
            secrecy: Default::default(),
        },
    ];
    let mut entry_block = Block::plain(
        BlockId::new(1).unwrap(),
        Vec::new(),
        Terminator::Conditional {
            condition: ValueId::new(4).unwrap(),
            when_true: SuccessorEdge {
                edge: EdgeId::new(1).unwrap(),
                target: BlockId::new(2).unwrap(),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: Vec::new().into(),
            }
            .into(),
            when_false: SuccessorEdge {
                edge: EdgeId::new(2).unwrap(),
                target: BlockId::new(3).unwrap(),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: Vec::new().into(),
            }
            .into(),
        },
    );
    entry_block.operations = vec![
        Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: ValueId::new(3).unwrap(),
                scalar_type: u64_ty,
                qualifications: Default::default(),
                secrecy: Default::default(),
            }),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(5),
            },
        ),
        Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: ValueId::new(4).unwrap(),
                scalar_type: bool_ty,
                qualifications: Default::default(),
                secrecy: Default::default(),
            }),
            OperationKind::IntegerLessThan {
                left: ValueId::new(1).unwrap(),
                right: ValueId::new(2).unwrap(),
            },
        ),
    ]
    .into();
    let idx_machine = TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: MachineId::new(1).unwrap(),
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: BlockId::new(1).unwrap(),
        blocks: vec![
            entry_block,
            Block::plain(
                BlockId::new(2).unwrap(),
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: EdgeId::new(3).unwrap(),
                    cleanup_actions: Vec::new().into(),
                },
            ),
            Block::plain(
                BlockId::new(3).unwrap(),
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: EdgeId::new(4).unwrap(),
                    cleanup_actions: Vec::new().into(),
                },
            ),
        ]
        .into(),
        contract: idx_contract,
    };
    let mut idx_module = TerminalModule::for_entry(idx_machine.id);
    idx_module.machines.push(idx_machine.clone());
    let (idx_slab, idx_span, cleared_idx) = pack_machine_into_cleared_slab(&idx_machine);

    let rel_blk = IndexRelations::new(&idx_machine);
    let rel_slb = IndexRelations::new_slab(&cleared_idx, &idx_slab, idx_span);
    let rel_arr_blk = IndexRelations::with_arrival_obligations(&idx_machine, &idx_module);
    let rel_arr_slb = IndexRelations::with_arrival_obligations_slab(
        &cleared_idx,
        &idx_slab,
        idx_span,
        &idx_module,
    );

    let s1 = IndexSelector::Runtime(ValueId::new(1).unwrap());
    let s2 = IndexSelector::Runtime(ValueId::new(2).unwrap());
    let s3 = ValueId::new(3).unwrap();
    for blk in [
        BlockId::new(1).unwrap(),
        BlockId::new(2).unwrap(),
        BlockId::new(3).unwrap(),
    ] {
        assert_eq!(rel_blk.relation(blk, s1, s2), rel_slb.relation(blk, s1, s2));
        assert_eq!(
            rel_arr_blk.relation(blk, s1, s2),
            rel_arr_slb.relation(blk, s1, s2)
        );
        assert_eq!(rel_blk.fixed_value(blk, s3), rel_slb.fixed_value(blk, s3));
        assert_eq!(rel_blk.fixed_value(blk, s3), Some(5));
        assert_eq!(
            rel_blk.survives_into(ValueId::new(1).unwrap(), blk),
            rel_slb.survives_into(ValueId::new(1).unwrap(), blk)
        );
    }
    assert_eq!(
        rel_slb.relation(BlockId::new(2).unwrap(), s1, s2),
        IndexRelation::NotEqual
    );
}

#[test]
fn whole_referent_restoration_linear_and_claims_positive_and_negative_twins() {
    use semantic_vocabulary::{
        BlockId, ContractId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, PlaceId,
        ScalarType, StructuralFieldId, StructuralPlaceKind, StructuralTypeId,
    };
    use terminal_psi::{
        Block, BoundaryParameterKind, MachineContract, Operation, OperationKind, OperationResult,
        RecordFieldInitializer, RecordFieldValue, RegisterTargetApplicability,
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralOperationResult, StructuralParameterDeclaration, StructuralPathSegment,
        StructuralPlaceDeclaration, StructuralRecordStorage, StructuralResultDeclaration,
        StructuralStoreDisposition, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalAffineCleanupAction, TerminalIdentityIndex, TerminalMachine, TerminalMachineResult,
        TerminalModule, Terminator,
    };

    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let make_types = |owns_linear_claim: bool| -> Vec<StructuralTypeDeclaration> {
        let linear_item = StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex(1),
            identity: TerminalIdentityIndex(1),
            id: StructuralTypeId::new(1).unwrap(),
            shape: StructuralTypeShape::Record {
                storage: StructuralRecordStorage::Packed,
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: TerminalIdentityIndex(2),
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(2),
                    relevance: Default::default(),
                    field_type: StructuralFieldType::Scalar(u64_scalar),
                    inline_carrier: None,
                    storage: None,
                }],
            },
            multiplicity: StructuralMultiplicity::Linear,
            owns_linear_claim,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            requires: Vec::new(),
            quotient_carrier: None,
            scalar_restriction: None,
        };
        let mut_ref_item = StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex(3),
            identity: TerminalIdentityIndex(3),
            id: StructuralTypeId::new(2).unwrap(),
            shape: StructuralTypeShape::Reference {
                referent: linear_item.id,
                access: StructuralAccess::MutableBorrow,
            },
            multiplicity: StructuralMultiplicity::Affine,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            requires: Vec::new(),
            quotient_carrier: None,
            scalar_restriction: None,
        };
        let pair_with_claimed_second = StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex(4),
            identity: TerminalIdentityIndex(4),
            id: StructuralTypeId::new(3).unwrap(),
            shape: StructuralTypeShape::Record {
                storage: StructuralRecordStorage::Packed,
                fields: vec![
                    StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex(5),
                        id: StructuralFieldId::new(2).unwrap(),
                        identity: TerminalIdentityIndex(5),
                        relevance: Default::default(),
                        field_type: StructuralFieldType::Scalar(u64_scalar),
                        inline_carrier: None,
                        storage: None,
                    },
                    StructuralFieldDeclaration {
                        declaration_identity: TerminalIdentityIndex(6),
                        id: StructuralFieldId::new(3).unwrap(),
                        identity: TerminalIdentityIndex(6),
                        relevance: Default::default(),
                        field_type: StructuralFieldType::Structural(linear_item.id),
                        inline_carrier: None,
                        storage: None,
                    },
                ],
            },
            multiplicity: StructuralMultiplicity::Linear,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            requires: Vec::new(),
            quotient_carrier: None,
            scalar_restriction: None,
        };
        vec![linear_item, mut_ref_item, pair_with_claimed_second]
    };

    let make_sink = |sink_id: MachineId, item_type: StructuralTypeId| -> TerminalMachine {
        let mut contract = MachineContract::empty(ContractId::new(sink_id.get()).unwrap());
        contract.parameter_order = vec![BoundaryParameterKind::Structural];
        contract.structural_parameters = vec![StructuralParameterDeclaration {
            place: PlaceId::new(1).unwrap(),
            position: 0,
            structural_type: item_type,
            multiplicity: StructuralMultiplicity::Linear,
            access: StructuralAccess::Owned,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }];
        TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: sink_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: PlaceId::new(1).unwrap(),
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }]
            .into(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: BlockId::new(1).unwrap(),
            blocks: Vec::new().into(),
            contract,
        }
    };

    let build_module = |owns_linear_claim: bool,
                        include_restore: bool,
                        read_while_vacant: bool,
                        explicit_retire_on_exit: bool,
                        restore_access: StructuralAccess|
     -> TerminalModule {
        let item_type = StructuralTypeId::new(1).unwrap();
        let ref_type = StructuralTypeId::new(2).unwrap();
        let home_place = PlaceId::new(1).unwrap();
        let replacement_place = PlaceId::new(2).unwrap();
        let loan_place = PlaceId::new(3).unwrap();
        let extracted_place = PlaceId::new(4).unwrap();
        let return_place = PlaceId::new(5).unwrap();

        let borrow_op = OperationId::new(1).unwrap();
        let move_op = OperationId::new(2).unwrap();
        let read_op = OperationId::new(3).unwrap();
        let store_op = OperationId::new(4).unwrap();
        let release_op = OperationId::new(5).unwrap();
        let consume_op = OperationId::new(6).unwrap();

        let mut operations = vec![
            Operation::unsuspended(
                borrow_op,
                OperationResult::Structural(
                    StructuralOperationResult {
                        place: loan_place,
                        structural_type: ref_type,
                        multiplicity: StructuralMultiplicity::Affine,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    }
                    .into(),
                ),
                OperationKind::EstablishReference {
                    source: StructuralArgument::whole(home_place, StructuralAccess::MutableBorrow),
                    storage: None,
                },
            ),
            Operation::unsuspended(
                move_op,
                OperationResult::Structural(
                    StructuralOperationResult {
                        place: extracted_place,
                        structural_type: item_type,
                        multiplicity: StructuralMultiplicity::Linear,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    }
                    .into(),
                ),
                OperationKind::MoveStructuralField {
                    source: loan_place,
                    path: vec![StructuralPathSegment::Referent],
                    field: None,
                },
            ),
        ];
        if read_while_vacant {
            operations.push(Operation::unsuspended(
                read_op,
                OperationResult::Scalar(terminal_psi::ValueDeclaration {
                    id: semantic_vocabulary::ValueId::new(1).unwrap(),
                    scalar_type: u64_scalar,
                    qualifications: Default::default(),
                    secrecy: Default::default(),
                }),
                OperationKind::ScalarStructuralField {
                    source: home_place,
                    path: Vec::new(),
                    field: StructuralFieldId::new(1).unwrap(),
                },
            ));
        }
        if include_restore {
            operations.push(Operation::unsuspended(
                store_op,
                OperationResult::Unit,
                OperationKind::StoreStructuralField {
                    destination: loan_place,
                    path: vec![StructuralPathSegment::Referent],
                    field: None,
                    value: StructuralArgument::whole(replacement_place, restore_access),
                    disposition: StructuralStoreDisposition::Vacant,
                    streaming: false,
                },
            ));
        }
        operations.push(Operation::unsuspended(
            release_op,
            OperationResult::Unit,
            OperationKind::ReleaseReference {
                source: loan_place,
                path: Vec::new(),
            },
        ));
        operations.push(Operation::unsuspended(
            consume_op,
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: MachineId::new(2).unwrap(),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: vec![StructuralArgument::whole(
                    extracted_place,
                    StructuralAccess::Owned,
                )]
                .into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        ));

        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.parameter_order = vec![
            BoundaryParameterKind::Structural,
            BoundaryParameterKind::Structural,
        ];
        contract.structural_parameters = vec![
            StructuralParameterDeclaration {
                place: home_place,
                position: 0,
                structural_type: item_type,
                multiplicity: StructuralMultiplicity::Linear,
                access: StructuralAccess::Owned,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            },
            StructuralParameterDeclaration {
                place: replacement_place,
                position: 1,
                structural_type: item_type,
                multiplicity: StructuralMultiplicity::Linear,
                access: StructuralAccess::Owned,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            },
        ];
        let terminator = if include_restore {
            contract.result = TerminalMachineResult::Structural(StructuralResultDeclaration {
                place: return_place,
                structural_type: item_type,
                multiplicity: StructuralMultiplicity::Linear,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                reference_sources: Vec::new().into(),
            });
            Terminator::ReturnStructural {
                edge: EdgeId::new(1).unwrap(),
                source: home_place,
                returned_claims: Vec::new(),
                cleanup_actions: Vec::new().into(),
            }
        } else {
            // Consume replacement_place as well so only the unrestored hole on home_place fails.
            operations.push(Operation::unsuspended(
                OperationId::new(7).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: MachineId::new(2).unwrap(),
                    arguments: Vec::new().into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: vec![StructuralArgument::whole(
                        replacement_place,
                        StructuralAccess::Owned,
                    )]
                    .into(),
                    claim_transfers: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                    crash_continuations: Vec::new().into(),
                },
            ));
            let cleanup = if explicit_retire_on_exit {
                vec![TerminalAffineCleanupAction::RetireHome(home_place)]
            } else {
                Vec::new()
            };
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: cleanup.into(),
            }
        };

        let mut structural_places = vec![
            StructuralPlaceDeclaration {
                id: home_place,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            },
            StructuralPlaceDeclaration {
                id: replacement_place,
                kind: StructuralPlaceKind::Parameter { position: 1 },
            },
            StructuralPlaceDeclaration {
                id: loan_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: borrow_op,
                    structural_type: ref_type,
                },
            },
            StructuralPlaceDeclaration {
                id: extracted_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: move_op,
                    structural_type: item_type,
                },
            },
        ];
        if include_restore {
            structural_places.push(StructuralPlaceDeclaration {
                id: return_place,
                kind: StructuralPlaceKind::Result,
            });
        }
        let mut entry_block = Block::plain(BlockId::new(1).unwrap(), Vec::new(), terminator);
        entry_block.operations = operations.into();
        let entry_machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(1).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: structural_places.into(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: BlockId::new(1).unwrap(),
            blocks: vec![entry_block].into(),
            contract,
        };
        let mut module = TerminalModule::for_entry(entry_machine.id);
        module.types.structural_types = make_types(owns_linear_claim);
        module.machines = vec![
            entry_machine,
            make_sink(MachineId::new(2).unwrap(), item_type),
        ];
        module
    };

    // Positive Twin 1a: Owned Linear home (without claims) moves out & restores cleanly.
    let linear_ok = build_module(false, true, false, false, StructuralAccess::Owned);
    let plan_linear = plan_in(&linear_ok, MachineId::new(1).unwrap()).expect("linear plan_in");
    assert!(plan_linear.unavailable.is_empty());
    assert_eq!(
        plan_linear.stores,
        vec![(
            OperationId::new(4).unwrap(),
            StructuralStoreDisposition::Vacant
        )]
    );
    let verify_linear =
        verify_in(&linear_ok, MachineId::new(1).unwrap()).expect("linear verify_in");
    assert_plan_eq(&plan_linear, &verify_linear);
    let (slab_linear, spans_linear, _) = pack_module_into_cleared_slab(&linear_ok);
    let slab_plan = plan_in_slab(
        &linear_ok,
        MachineId::new(1).unwrap(),
        &slab_linear,
        &spans_linear,
    )
    .expect("linear plan_in_slab");
    assert_plan_eq(&plan_linear, &slab_plan);

    // Positive Twin 1b: Owned Linear home carrying claims moves out, relocates claims, and restores.
    let mut claims_ok = build_module(true, true, false, false, StructuralAccess::Owned);
    let published_claims =
        plan_claims_in(&claims_ok, MachineId::new(1).unwrap()).expect("claims plan_claims_in");
    published_claims
        .install(&mut claims_ok.machines[0])
        .expect("install published claims");
    let verified_claims =
        verify_claims_in(&claims_ok, MachineId::new(1).unwrap()).expect("claims verify_claims_in");
    assert_eq!(published_claims, verified_claims);
    let (slab_claims, spans_claims, _) = pack_module_into_cleared_slab(&claims_ok);
    let slab_verified_claims = verify_claims_in_slab(
        &claims_ok,
        MachineId::new(1).unwrap(),
        &slab_claims,
        &spans_claims,
    )
    .expect("claims verify_claims_in_slab");
    assert_eq!(verified_claims, slab_verified_claims);

    // Negative Twin 1a: Returning an owned Linear home while its whole-referent hole is open rejects.
    let unrestored_linear = build_module(false, false, false, false, StructuralAccess::Owned);
    let unrestored_plan = plan_in(&unrestored_linear, MachineId::new(1).unwrap())
        .expect("unrestored linear plan records unavailable");
    assert!(
        unrestored_plan
            .unavailable
            .iter()
            .any(|item| item.place == PlaceId::new(1).unwrap()
                && item.reason == UnavailableReason::Unrestored),
        "expected Unrestored diagnostic on owned linear home, got {:?}",
        unrestored_plan.unavailable
    );
    let unrestored_claims_error =
        plan_claims_in(&unrestored_linear, MachineId::new(1).unwrap()).unwrap_err();
    assert!(matches!(
        unrestored_claims_error,
        Error::Unavailable(Unavailable {
            reason: UnavailableReason::Unrestored,
            ..
        })
    ));

    // Negative Twin 1b: Explicitly retiring an owned Linear home while its whole-referent hole is open rejects.
    let explicit_retire = build_module(false, false, false, true, StructuralAccess::Owned);
    let retire_error = plan_in(&explicit_retire, MachineId::new(1).unwrap()).unwrap_err();
    assert!(matches!(retire_error, Error::Violation { .. }));

    // Negative Twin 1c: Direct disposal on WHOLE_WINDOW_VACANT rejects fail-closed.
    {
        let types = make_types(false);
        let type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
        let mut analysis = owned_analysis(&type_index);
        let dispose_error = analysis
            .dispose(
                PlaceId::new(1).unwrap(),
                RegionHandle::WHOLE_WINDOW_VACANT,
                0,
            )
            .unwrap_err();
        assert!(matches!(dispose_error, Error::Violation { .. }));
    }

    // Negative Twin 1d: Overwriting an occupied Linear home without vacating first rejects with LinearReplacement.
    let mut overwrite_linear = build_module(false, true, false, false, StructuralAccess::Owned);
    overwrite_linear.machines[0].blocks[0].operations = vec![
        overwrite_linear.machines[0].blocks[0].operations[0].clone(),
        Operation::unsuspended(
            OperationId::new(4).unwrap(),
            OperationResult::Unit,
            OperationKind::StoreStructuralField {
                destination: PlaceId::new(3).unwrap(),
                path: vec![StructuralPathSegment::Referent],
                field: None,
                value: StructuralArgument::whole(PlaceId::new(2).unwrap(), StructuralAccess::Owned),
                disposition: StructuralStoreDisposition::ReplaceDiscardable,
                streaming: false,
            },
        ),
        overwrite_linear.machines[0].blocks[0].operations[3].clone(),
    ]
    .into();
    overwrite_linear.machines[0]
        .structural_places
        .retain(|place| place.id != PlaceId::new(4).unwrap());
    overwrite_linear.machines[0].structural_places[3].id = PlaceId::new(4).unwrap();
    if let TerminalMachineResult::Structural(result) =
        &mut overwrite_linear.machines[0].contract.result
    {
        result.place = PlaceId::new(4).unwrap();
    }
    let overwrite_error = plan_in(&overwrite_linear, MachineId::new(1).unwrap()).unwrap_err();
    assert!(matches!(overwrite_error, Error::LinearReplacement(_)));

    // Negative Twin 1e: Branch-join disagreement where one branch restores the whole-referent
    // hole and the other leaves it vacant rejects fail-closed with Violation.
    {
        let mut join_disagreement =
            build_module(false, true, false, false, StructuralAccess::Owned);
        let cond_value = semantic_vocabulary::ValueId::new(1).unwrap();
        let entry_ops = join_disagreement.machines[0].blocks[0].operations[..2].to_vec();
        let restore_op = join_disagreement.machines[0].blocks[0].operations[2].clone();
        let release_op = join_disagreement.machines[0].blocks[0].operations[3].clone();
        let consume_op = join_disagreement.machines[0].blocks[0].operations[4].clone();
        join_disagreement.machines[0]
            .contract
            .parameters
            .push(terminal_psi::ValueDeclaration {
                id: cond_value,
                scalar_type: semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
                qualifications: Default::default(),
                secrecy: Default::default(),
            });
        join_disagreement.machines[0]
            .contract
            .parameter_order
            .push(BoundaryParameterKind::Scalar);
        let mut entry = Block::plain(
            BlockId::new(1).unwrap(),
            Vec::new(),
            Terminator::Conditional {
                condition: cond_value,
                when_true: terminal_psi::SuccessorEdge {
                    edge: EdgeId::new(1).unwrap(),
                    target: BlockId::new(2).unwrap(),
                    arguments: Vec::new().into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                }
                .into(),
                when_false: terminal_psi::SuccessorEdge {
                    edge: EdgeId::new(2).unwrap(),
                    target: BlockId::new(3).unwrap(),
                    arguments: Vec::new().into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                }
                .into(),
            },
        );
        entry.operations = entry_ops.into();
        let mut branch_restore = Block::plain(
            BlockId::new(2).unwrap(),
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(3).unwrap(),
                target: BlockId::new(4).unwrap(),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: Vec::new().into(),
            },
        );
        branch_restore.operations = vec![restore_op].into();
        let mut branch_vacant = Block::plain(
            BlockId::new(3).unwrap(),
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(4).unwrap(),
                target: BlockId::new(4).unwrap(),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: Vec::new().into(),
            },
        );
        branch_vacant.operations = vec![Operation::unsuspended(
            OperationId::new(8).unwrap(),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: MachineId::new(2).unwrap(),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: vec![StructuralArgument::whole(
                    PlaceId::new(2).unwrap(),
                    StructuralAccess::Owned,
                )]
                .into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        )]
        .into();
        let mut merge = Block::plain(
            BlockId::new(4).unwrap(),
            Vec::new(),
            Terminator::ReturnStructural {
                edge: EdgeId::new(5).unwrap(),
                source: PlaceId::new(1).unwrap(),
                returned_claims: Vec::new(),
                cleanup_actions: Vec::new().into(),
            },
        );
        merge.operations = vec![release_op, consume_op].into();
        join_disagreement.machines[0].blocks =
            vec![entry, branch_restore, branch_vacant, merge].into();
        let join_error = plan_in(&join_disagreement, MachineId::new(1).unwrap()).unwrap_err();
        assert!(matches!(join_error, Error::Violation { .. }));
    }

    // Negative Twin 4a: Restoring a claimed home with non-owned / dropped claims rejects fail-closed.
    let dropped_claims = build_module(true, true, false, false, StructuralAccess::SharedBorrow);
    let dropped_claims_error =
        plan_claims_in(&dropped_claims, MachineId::new(1).unwrap()).unwrap_err();
    assert!(matches!(dropped_claims_error, Error::Violation { .. }));

    // Negative Twin 4b: Direct claim flow rejects restoring mismatched claim paths or missing claims.
    {
        let types = make_types(true);
        let type_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(&types);
        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.structural_parameters = vec![
            StructuralParameterDeclaration {
                place: PlaceId::new(1).unwrap(),
                position: 0,
                structural_type: StructuralTypeId::new(1).unwrap(),
                multiplicity: StructuralMultiplicity::Linear,
                access: StructuralAccess::Owned,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            },
            StructuralParameterDeclaration {
                place: PlaceId::new(2).unwrap(),
                position: 1,
                structural_type: StructuralTypeId::new(3).unwrap(),
                multiplicity: StructuralMultiplicity::Linear,
                access: StructuralAccess::Owned,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            },
        ];
        let mut block = Block::plain(
            BlockId::new(1).unwrap(),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        );
        block.operations = vec![Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Structural(
                StructuralOperationResult {
                    place: PlaceId::new(3).unwrap(),
                    structural_type: StructuralTypeId::new(1).unwrap(),
                    multiplicity: StructuralMultiplicity::Linear,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                    qualification_establishments: Vec::new().into(),
                    claims: Vec::new().into(),
                }
                .into(),
            ),
            OperationKind::EstablishRecord {
                fields: vec![RecordFieldInitializer {
                    field: StructuralFieldId::new(1).unwrap(),
                    value: RecordFieldValue::Uninitialized,
                }],
            },
        )]
        .into();
        let machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(1).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: vec![
                StructuralPlaceDeclaration {
                    id: PlaceId::new(1).unwrap(),
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: PlaceId::new(2).unwrap(),
                    kind: StructuralPlaceKind::Parameter { position: 1 },
                },
                StructuralPlaceDeclaration {
                    id: PlaceId::new(3).unwrap(),
                    kind: StructuralPlaceKind::OperationResult {
                        producer: OperationId::new(1).unwrap(),
                        structural_type: StructuralTypeId::new(1).unwrap(),
                    },
                },
            ]
            .into(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: BlockId::new(1).unwrap(),
            blocks: vec![block].into(),
            contract,
        };
        let roots = vec![
            Some(Root {
                lexical_cleanup: false,
                structural_type: StructuralTypeId::new(1).unwrap(),
                owned: true,
                affine: true,
                multiplicity: StructuralMultiplicity::Linear,
                whole_restoration: WholeRestorationContract::PLAIN,
                decomposition: Decomposition::Plain,
                parameter: true,
                exclusive: false,
                last_unavailable: None,
            }),
            Some(Root {
                lexical_cleanup: false,
                structural_type: StructuralTypeId::new(3).unwrap(),
                owned: true,
                affine: true,
                multiplicity: StructuralMultiplicity::Linear,
                whole_restoration: WholeRestorationContract::PLAIN,
                decomposition: Decomposition::Plain,
                parameter: true,
                exclusive: false,
                last_unavailable: None,
            }),
            Some(Root {
                lexical_cleanup: false,
                structural_type: StructuralTypeId::new(1).unwrap(),
                owned: true,
                affine: true,
                multiplicity: StructuralMultiplicity::Linear,
                whole_restoration: WholeRestorationContract::PLAIN,
                decomposition: Decomposition::Plain,
                parameter: false,
                exclusive: false,
                last_unavailable: None,
            }),
        ];
        // Overwriting an occupied claimed slot rejects fail-closed.
        let (mut flow, mut state) =
            claims::Flow::new(&machine, &types, claims::Mode::Publish, |_| None).unwrap();
        let overwrite_claimed_error = flow
            .operation_with_indices(
                &mut state,
                &Operation::unsuspended(
                    OperationId::new(2).unwrap(),
                    OperationResult::Unit,
                    OperationKind::StoreStructuralField {
                        destination: PlaceId::new(1).unwrap(),
                        path: vec![StructuralPathSegment::Referent],
                        field: None,
                        value: StructuralArgument::whole(
                            PlaceId::new(2).unwrap(),
                            StructuralAccess::Owned,
                        ),
                        disposition: StructuralStoreDisposition::Vacant,
                        streaming: false,
                    },
                ),
                &type_index,
                &roots,
                Some(&(PlaceId::new(1).unwrap(), Vec::new())),
                false,
                true,
                |_| None,
                |_| None,
            )
            .unwrap_err();
        assert!(matches!(
            overwrite_claimed_error,
            Error::Violation { .. } | Error::Malformed { .. }
        ));
        // First vacate place 1's claim via MoveStructuralField so only the path mismatch triggers.
        let (mut flow_vacant, mut state_vacant) =
            claims::Flow::new(&machine, &types, claims::Mode::Publish, |_| None).unwrap();
        flow_vacant
            .operation_with_indices(
                &mut state_vacant,
                &Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Structural(
                        StructuralOperationResult {
                            place: PlaceId::new(3).unwrap(),
                            structural_type: StructuralTypeId::new(1).unwrap(),
                            multiplicity: StructuralMultiplicity::Linear,
                            qualifications: Vec::new().into(),
                            projected_qualifications: Vec::new().into(),
                            additional_input_qualifications: Vec::new().into(),
                            qualification_establishments: Vec::new().into(),
                            claims: Vec::new().into(),
                        }
                        .into(),
                    ),
                    OperationKind::MoveStructuralField {
                        source: PlaceId::new(1).unwrap(),
                        path: vec![StructuralPathSegment::Referent],
                        field: None,
                    },
                ),
                &type_index,
                &roots,
                Some(&(PlaceId::new(1).unwrap(), Vec::new())),
                false,
                true,
                |_| None,
                |_| None,
            )
            .expect("vacate place 1 claim");
        let mismatch_error = flow_vacant
            .operation_with_indices(
                &mut state_vacant,
                &Operation::unsuspended(
                    OperationId::new(2).unwrap(),
                    OperationResult::Unit,
                    OperationKind::StoreStructuralField {
                        destination: PlaceId::new(1).unwrap(),
                        path: vec![StructuralPathSegment::Referent],
                        field: None,
                        value: StructuralArgument::whole(
                            PlaceId::new(2).unwrap(),
                            StructuralAccess::Owned,
                        ),
                        disposition: StructuralStoreDisposition::Vacant,
                        streaming: false,
                    },
                ),
                &type_index,
                &roots,
                Some(&(PlaceId::new(1).unwrap(), Vec::new())),
                false,
                true,
                |_| None,
                |_| None,
            )
            .unwrap_err();
        assert!(matches!(mismatch_error, Error::Violation { .. }));
    }

    // Negative Twin 5: Reading the owned home while vacated records UnavailableReason::Use.
    let read_vacated = build_module(false, true, true, false, StructuralAccess::Owned);
    let read_plan = plan_in(&read_vacated, MachineId::new(1).unwrap())
        .expect("read while vacated records unavailable");
    assert!(
        read_plan.unavailable.iter().any(|item| {
            item.place == PlaceId::new(1).unwrap()
                && item.site == Site::Operation(OperationId::new(3).unwrap())
                && item.reason == UnavailableReason::Use
        }),
        "expected Use diagnostic when reading vacated owned home, got {:?}",
        read_plan.unavailable
    );
    let read_claims_error = plan_claims_in(&read_vacated, MachineId::new(1).unwrap()).unwrap_err();
    assert!(matches!(
        read_claims_error,
        Error::Unavailable(Unavailable {
            reason: UnavailableReason::Use,
            ..
        })
    ));
}

#[test]
fn whole_referent_restoration_qualifications_content_and_access_policy_twins() {
    use semantic_vocabulary::{
        BlockId, BoundaryMachineId, ContentAlgebra, ContentAlgebraKind,
        ContentProjectionExpression, ContentProjectionIdentity, ContentProjectionScalar,
        ContractId, DomainSemanticId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId,
        PlaceId, ScalarType, StructuralDomainId, StructuralFieldId, StructuralPlaceKind,
        StructuralTypeId,
    };
    use terminal_psi::{
        Block, BoundaryMachineDeclaration, BoundaryMachineResult,
        BoundaryStructuralResultDeclaration, MachineContract, Operation, OperationKind,
        OperationResult, RegisterTargetApplicability, ResultQualificationEstablishment,
        StructuralContentProjection, StructuralDomainAccessPlan, StructuralDomainDeclaration,
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralOperationResult, StructuralPathQualification, StructuralPathSegment,
        StructuralPlaceDeclaration, StructuralRecordStorage, StructuralResultDeclaration,
        StructuralStoreDisposition, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityTableBuilder, TerminalMachine, TerminalMachineResult, TerminalModule,
        Terminator,
    };

    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let mut identities = TerminalIdentityTableBuilder::default();
    let inner_decl_name = identities.intern("pkg::Inner");
    let inner_field_name = identities.intern("pkg::Inner::value");
    let outer_decl_name = identities.intern("pkg::Outer");
    let outer_field_name = identities.intern("pkg::Outer::inner");
    let ref_decl_name = identities.intern("pkg::OuterRef");
    let dom_proj_name = identities.intern("pkg::ProjDom");
    let dom_add_name = identities.intern("pkg::AddDom");
    let dom_est_name = identities.intern("pkg::EstDom");
    let dom_content_name = identities.intern("pkg::ContentDom");
    let dom_policy_name = identities.intern("pkg::PolicyDom");
    let dom_inherited_name = identities.intern("pkg::InheritedDom");
    let boundary_name = identities.intern("pkg::produce_outer");
    let identity_table = identities.build();

    let inner_type = StructuralTypeId::new(1).unwrap();
    let outer_type = StructuralTypeId::new(2).unwrap();
    let ref_type = StructuralTypeId::new(3).unwrap();

    let make_types = || {
        vec![
            StructuralTypeDeclaration {
                declaration_identity: inner_decl_name,
                identity: inner_decl_name,
                id: inner_type,
                shape: StructuralTypeShape::Record {
                    storage: StructuralRecordStorage::Packed,
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: inner_field_name,
                        id: StructuralFieldId::new(1).unwrap(),
                        identity: inner_field_name,
                        relevance: Default::default(),
                        field_type: StructuralFieldType::Scalar(u64_scalar),
                        inline_carrier: None,
                        storage: None,
                    }],
                },
                multiplicity: StructuralMultiplicity::Affine,
                owns_linear_claim: false,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                requires: Vec::new(),
                quotient_carrier: None,
                scalar_restriction: None,
            },
            StructuralTypeDeclaration {
                declaration_identity: outer_decl_name,
                identity: outer_decl_name,
                id: outer_type,
                shape: StructuralTypeShape::Record {
                    storage: StructuralRecordStorage::Packed,
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: outer_field_name,
                        id: StructuralFieldId::new(2).unwrap(),
                        identity: outer_field_name,
                        relevance: Default::default(),
                        field_type: StructuralFieldType::Structural(inner_type),
                        inline_carrier: None,
                        storage: None,
                    }],
                },
                multiplicity: StructuralMultiplicity::Affine,
                owns_linear_claim: false,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                requires: Vec::new(),
                quotient_carrier: None,
                scalar_restriction: None,
            },
            StructuralTypeDeclaration {
                declaration_identity: ref_decl_name,
                identity: ref_decl_name,
                id: ref_type,
                shape: StructuralTypeShape::Reference {
                    referent: outer_type,
                    access: StructuralAccess::MutableBorrow,
                },
                multiplicity: StructuralMultiplicity::Affine,
                owns_linear_claim: false,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                requires: Vec::new(),
                quotient_carrier: None,
                scalar_restriction: None,
            },
        ]
    };

    let make_policy = |allow_take: bool,
                       allow_write: bool,
                       restrict_readers: bool,
                       restrict_writers: bool|
     -> StructuralDomainAccessPlan {
        let root_node = schema_reflection::SchemaNodeHandle::from_index(1);
        let field_node = schema_reflection::SchemaNodeHandle::from_index(2);
        let schema = schema_reflection::SemanticSchemaGraph::from_nodes(
            vec![
                schema_reflection::SchemaNode::Invalid,
                schema_reflection::SchemaNode::Declaration(
                    schema_reflection::DeclarationDescription {
                        owner_identity: "pkg::Outer".into(),
                        identity_is_hermetic: true,
                        name: "Outer".into(),
                        shape: schema_reflection::SchemaShape::Record,
                        supply: "Ordinary".into(),
                        multiplicity: "Affine".into(),
                        type_parameters: Vec::new(),
                        lifetime_parameters: Vec::new(),
                        parameter_references: Vec::new(),
                        application_identity: Some("pkg::Outer".into()),
                        members: vec![field_node],
                        retired_identities: Vec::new(),
                    },
                ),
                schema_reflection::SchemaNode::Field(schema_reflection::FieldDescription {
                    member_identity: "pkg::Outer::inner".into(),
                    name: "inner".into(),
                    declaration_position: 0,
                    stable_number: None,
                    owner_case: schema_reflection::SchemaNodeHandle::INVALID,
                    erased: false,
                    qualified_type: "pkg::Inner".into(),
                    nominal_references: Vec::new(),
                }),
            ],
            root_node,
            schema_reflection::SchemaQueryAuthority::OwningScope {
                requester_identity: "pkg::Outer".into(),
            },
            Vec::new(),
        )
        .unwrap();
        let observation = access_vocabulary::ObservationDemand::Stable {
            read: true,
            take: allow_take,
            write: allow_write,
            swap: true,
        };
        let plan = StructuralDomainAccessPlan {
            schema,
            issuance: None,
            readers: if restrict_readers {
                vec![((root_node, Some(Vec::new())), Vec::new())]
            } else {
                Vec::new()
            },
            writers: if restrict_writers {
                vec![((root_node, Some(Vec::new())), Vec::new())]
            } else {
                Vec::new()
            },
            consumers: Vec::new(),
            auto_cleanup: None,
            observations: vec![(
                (
                    field_node,
                    Some(vec![StructuralPathSegment::Field(outer_field_name)]),
                ),
                Some((observation, access_vocabulary::AccessExposure::Exported)),
            )],
            reach: Default::default(),
        };
        assert!(plan.has_operation_rules());
        plan
    };

    let d_proj = StructuralDomainId::new(1).unwrap();
    let d_add = StructuralDomainId::new(2).unwrap();
    let d_est = StructuralDomainId::new(3).unwrap();
    let d_content = StructuralDomainId::new(4).unwrap();
    let d_policy = StructuralDomainId::new(5).unwrap();
    let d_inherited = StructuralDomainId::new(6).unwrap();

    let make_domains = |policy: StructuralDomainAccessPlan| {
        let algebra = ContentAlgebra {
            kind: ContentAlgebraKind::Quantity,
            parameter: "Bytes".into(),
        };
        let expression =
            ContentProjectionExpression::Quantity(ContentProjectionScalar::Natural("1".into()));
        vec![
            StructuralDomainDeclaration {
                id: d_proj,
                semantic_domain: DomainSemanticId::new(1).unwrap(),
                identity: dom_proj_name,
                carrier: inner_type,
                subject_identity: inner_decl_name,
                predicate: None,
                byte_predicate: None,
                establishment_routes: None,
                access_policy: None,
                content_projection: None,
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: false,
            },
            StructuralDomainDeclaration {
                id: d_add,
                semantic_domain: DomainSemanticId::new(2).unwrap(),
                identity: dom_add_name,
                carrier: inner_type,
                subject_identity: inner_decl_name,
                predicate: None,
                byte_predicate: None,
                establishment_routes: None,
                access_policy: None,
                content_projection: None,
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: false,
            },
            StructuralDomainDeclaration {
                id: d_est,
                semantic_domain: DomainSemanticId::new(3).unwrap(),
                identity: dom_est_name,
                carrier: outer_type,
                subject_identity: outer_decl_name,
                predicate: None,
                byte_predicate: None,
                establishment_routes: None,
                access_policy: None,
                content_projection: None,
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: false,
            },
            StructuralDomainDeclaration {
                id: d_content,
                semantic_domain: DomainSemanticId::new(4).unwrap(),
                identity: dom_content_name,
                carrier: outer_type,
                subject_identity: outer_decl_name,
                predicate: None,
                byte_predicate: None,
                establishment_routes: None,
                access_policy: None,
                content_projection: Some(StructuralContentProjection {
                    identity: ContentProjectionIdentity {
                        domain: semantic_vocabulary::ContentDomainId::new(1).unwrap(),
                        projection_report_fingerprint: expression.report_fingerprint(&algebra),
                    },
                    algebra,
                    expression,
                }),
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: false,
            },
            StructuralDomainDeclaration {
                id: d_policy,
                semantic_domain: DomainSemanticId::new(5).unwrap(),
                identity: dom_policy_name,
                carrier: outer_type,
                subject_identity: outer_decl_name,
                predicate: None,
                byte_predicate: None,
                establishment_routes: None,
                access_policy: Some(policy),
                content_projection: None,
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: false,
            },
            StructuralDomainDeclaration {
                id: d_inherited,
                semantic_domain: DomainSemanticId::new(6).unwrap(),
                identity: dom_inherited_name,
                carrier: outer_type,
                subject_identity: outer_decl_name,
                predicate: None,
                byte_predicate: None,
                establishment_routes: None,
                access_policy: None,
                content_projection: None,
                required_memberships: Some(vec![DomainSemanticId::new(5).unwrap()]),
                complete_predicate_theory: false,
            },
        ]
    };

    let inner_path = vec![StructuralPathSegment::Field(outer_field_name)];
    let proj_row = StructuralPathQualification {
        path: inner_path.clone().into(),
        domain: d_proj,
    };
    let add_row = StructuralPathQualification {
        path: inner_path.clone().into(),
        domain: d_add,
    };

    struct Scenario<'case> {
        home_whole: &'case [StructuralDomainId],
        home_projected: &'case [StructuralPathQualification],
        home_additional: &'case [StructuralPathQualification],
        home_establishments: &'case [ResultQualificationEstablishment],
        extracted_whole: &'case [StructuralDomainId],
        replacement_whole: &'case [StructuralDomainId],
        replacement_projected: &'case [StructuralPathQualification],
        replacement_additional: &'case [StructuralPathQualification],
        replacement_establishments: &'case [ResultQualificationEstablishment],
        policy: StructuralDomainAccessPlan,
        vacate_first: bool,
    }

    let build_scenario = |scenario: Scenario<'_>| -> TerminalModule {
        let home_place = PlaceId::new(1).unwrap();
        let replacement_place = PlaceId::new(2).unwrap();
        let loan_place = PlaceId::new(3).unwrap();
        let extracted_place = PlaceId::new(4).unwrap();
        let return_place = PlaceId::new(5).unwrap();

        let boundary_id = BoundaryMachineId::new(1).unwrap();
        let produce_home_op = OperationId::new(1).unwrap();
        let produce_repl_op = OperationId::new(2).unwrap();
        let borrow_op = OperationId::new(3).unwrap();
        let move_op = OperationId::new(4).unwrap();
        let store_op = OperationId::new(5).unwrap();
        let release_op = OperationId::new(6).unwrap();

        let mut ref_projected: Vec<StructuralPathQualification> = scenario
            .home_whole
            .iter()
            .map(|&domain_id| StructuralPathQualification {
                path: vec![StructuralPathSegment::Referent].into(),
                domain: domain_id,
            })
            .collect();
        for row in scenario.home_projected {
            let mut referent_path = vec![StructuralPathSegment::Referent];
            referent_path.extend_from_slice(&row.path);
            ref_projected.push(StructuralPathQualification {
                path: referent_path.into(),
                domain: row.domain,
            });
        }

        let mut operations = vec![
            Operation::unsuspended(
                produce_home_op,
                OperationResult::Structural(
                    StructuralOperationResult {
                        place: home_place,
                        structural_type: outer_type,
                        multiplicity: StructuralMultiplicity::Affine,
                        qualifications: scenario.home_whole.to_vec().into(),
                        projected_qualifications: scenario.home_projected.to_vec().into(),
                        additional_input_qualifications: scenario.home_additional.to_vec().into(),
                        qualification_establishments: scenario.home_establishments.to_vec().into(),
                        claims: Vec::new().into(),
                    }
                    .into(),
                ),
                OperationKind::BoundaryCall {
                    boundary: boundary_id,
                    arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    completion_receipts: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                },
            ),
            Operation::unsuspended(
                produce_repl_op,
                OperationResult::Structural(
                    StructuralOperationResult {
                        place: replacement_place,
                        structural_type: outer_type,
                        multiplicity: StructuralMultiplicity::Affine,
                        qualifications: scenario.replacement_whole.to_vec().into(),
                        projected_qualifications: scenario.replacement_projected.to_vec().into(),
                        additional_input_qualifications: scenario
                            .replacement_additional
                            .to_vec()
                            .into(),
                        qualification_establishments: scenario
                            .replacement_establishments
                            .to_vec()
                            .into(),
                        claims: Vec::new().into(),
                    }
                    .into(),
                ),
                OperationKind::BoundaryCall {
                    boundary: boundary_id,
                    arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    completion_receipts: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                },
            ),
            Operation::unsuspended(
                borrow_op,
                OperationResult::Structural(
                    StructuralOperationResult {
                        place: loan_place,
                        structural_type: ref_type,
                        multiplicity: StructuralMultiplicity::Affine,
                        qualifications: Vec::new().into(),
                        projected_qualifications: ref_projected.into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    }
                    .into(),
                ),
                OperationKind::EstablishReference {
                    source: StructuralArgument::whole(home_place, StructuralAccess::MutableBorrow),
                    storage: None,
                },
            ),
        ];
        if scenario.vacate_first {
            operations.push(Operation::unsuspended(
                move_op,
                OperationResult::Structural(
                    StructuralOperationResult {
                        place: extracted_place,
                        structural_type: outer_type,
                        multiplicity: StructuralMultiplicity::Affine,
                        qualifications: scenario.extracted_whole.to_vec().into(),
                        projected_qualifications: scenario.home_projected.to_vec().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    }
                    .into(),
                ),
                OperationKind::MoveStructuralField {
                    source: loan_place,
                    path: vec![StructuralPathSegment::Referent],
                    field: None,
                },
            ));
        }
        operations.push(Operation::unsuspended(
            store_op,
            OperationResult::Unit,
            OperationKind::StoreStructuralField {
                destination: loan_place,
                path: vec![StructuralPathSegment::Referent],
                field: None,
                value: StructuralArgument::whole(replacement_place, StructuralAccess::Owned),
                disposition: if scenario.vacate_first {
                    StructuralStoreDisposition::Vacant
                } else {
                    StructuralStoreDisposition::ReplaceDiscardable
                },
                streaming: false,
            },
        ));
        operations.push(Operation::unsuspended(
            release_op,
            OperationResult::Unit,
            OperationKind::ReleaseReference {
                source: loan_place,
                path: Vec::new(),
            },
        ));

        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.result = TerminalMachineResult::Structural(StructuralResultDeclaration {
            place: return_place,
            structural_type: outer_type,
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: scenario.home_whole.to_vec().into(),
            projected_qualifications: scenario.home_projected.to_vec().into(),
            reference_sources: Vec::new().into(),
        });
        let mut structural_places = vec![
            StructuralPlaceDeclaration {
                id: home_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: produce_home_op,
                    structural_type: outer_type,
                },
            },
            StructuralPlaceDeclaration {
                id: replacement_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: produce_repl_op,
                    structural_type: outer_type,
                },
            },
            StructuralPlaceDeclaration {
                id: loan_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: borrow_op,
                    structural_type: ref_type,
                },
            },
        ];
        if scenario.vacate_first {
            structural_places.push(StructuralPlaceDeclaration {
                id: extracted_place,
                kind: StructuralPlaceKind::OperationResult {
                    producer: move_op,
                    structural_type: outer_type,
                },
            });
            structural_places.push(StructuralPlaceDeclaration {
                id: return_place,
                kind: StructuralPlaceKind::Result,
            });
        } else {
            structural_places.push(StructuralPlaceDeclaration {
                id: PlaceId::new(4).unwrap(),
                kind: StructuralPlaceKind::Result,
            });
            if let TerminalMachineResult::Structural(result) = &mut contract.result {
                result.place = PlaceId::new(4).unwrap();
            }
        }
        let return_cleanup = if scenario.vacate_first {
            vec![terminal_psi::TerminalAffineCleanupAction::DiscardRoot(
                extracted_place,
            )]
        } else {
            Vec::new()
        };
        let mut entry_block = Block::plain(
            BlockId::new(1).unwrap(),
            Vec::new(),
            Terminator::ReturnStructural {
                edge: EdgeId::new(1).unwrap(),
                source: home_place,
                returned_claims: Vec::new(),
                cleanup_actions: return_cleanup.into(),
            },
        );
        entry_block.operations = operations.into();
        let entry_machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(1).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: structural_places.into(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: BlockId::new(1).unwrap(),
            blocks: vec![entry_block].into(),
            contract,
        };
        let mut module = TerminalModule::for_entry(entry_machine.id);
        module.identities = identity_table.clone();
        module.types.structural_types = make_types();
        module.types.structural_domains = make_domains(scenario.policy);
        module.interfaces.boundary_machines = vec![BoundaryMachineDeclaration {
            id: boundary_id,
            declaration: None,
            numeric_intrinsic: None,
            role: terminal_psi::BoundaryDeclarationRole::Callable,
            kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
            completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            identity: boundary_name,
            owner: terminal_psi::NominalDeclarationIdentity::new(outer_decl_name),
            attachment: None,
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            scalar_secret_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
                structural_type: outer_type,
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
            }),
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
        }];
        module.machines = vec![entry_machine];
        module
    };

    let establishment = ResultQualificationEstablishment {
        domain: d_est,
        route: 0,
    };

    // Positive Twin 2: Owned home carrying projected, additional, established, content_projection,
    // and permitted access_policy rules restores cleanly!
    let compliant = build_scenario(Scenario {
        home_whole: &[d_content, d_policy],
        home_projected: std::slice::from_ref(&proj_row),
        home_additional: std::slice::from_ref(&add_row),
        home_establishments: std::slice::from_ref(&establishment),
        extracted_whole: &[d_content, d_policy],
        replacement_whole: &[d_content, d_policy],
        replacement_projected: std::slice::from_ref(&proj_row),
        replacement_additional: std::slice::from_ref(&add_row),
        replacement_establishments: std::slice::from_ref(&establishment),
        policy: make_policy(true, true, false, false),
        vacate_first: true,
    });
    let ok_plan = plan_in(&compliant, MachineId::new(1).unwrap())
        .expect("compliant qualified restoration must succeed");
    assert!(ok_plan.unavailable.is_empty());
    assert_eq!(
        ok_plan.stores,
        vec![(
            OperationId::new(5).unwrap(),
            StructuralStoreDisposition::Vacant
        )]
    );
    let ok_verify = verify_in(&compliant, MachineId::new(1).unwrap())
        .expect("compliant qualified verification must succeed");
    assert_plan_eq(&ok_plan, &ok_verify);
    let (ok_slab, ok_spans, _) = pack_module_into_cleared_slab(&compliant);
    let ok_slab_plan = plan_in_slab(&compliant, MachineId::new(1).unwrap(), &ok_slab, &ok_spans)
        .expect("compliant qualified slab plan must succeed");
    assert_plan_eq(&ok_plan, &ok_slab_plan);

    // Negative Twin 2a: Missing projected_qualification on replacement -> rejects as Violation.
    let missing_projected = build_scenario(Scenario {
        home_whole: &[],
        home_projected: std::slice::from_ref(&proj_row),
        home_additional: &[],
        home_establishments: &[],
        extracted_whole: &[],
        replacement_whole: &[],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(true, true, false, false),
        vacate_first: true,
    });
    assert!(matches!(
        plan_in(&missing_projected, MachineId::new(1).unwrap()),
        Err(Error::Violation { .. })
    ));

    // Negative Twin 2b: Missing additional_input_qualification on replacement -> rejects as Violation.
    let missing_additional = build_scenario(Scenario {
        home_whole: &[],
        home_projected: &[],
        home_additional: std::slice::from_ref(&add_row),
        home_establishments: &[],
        extracted_whole: &[],
        replacement_whole: &[],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(true, true, false, false),
        vacate_first: true,
    });
    assert!(matches!(
        plan_in(&missing_additional, MachineId::new(1).unwrap()),
        Err(Error::Violation { .. })
    ));

    // Negative Twin 2c: Missing qualification_establishment on replacement -> rejects as Violation.
    let missing_established = build_scenario(Scenario {
        home_whole: &[],
        home_projected: &[],
        home_additional: &[],
        home_establishments: std::slice::from_ref(&establishment),
        extracted_whole: &[],
        replacement_whole: &[],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(true, true, false, false),
        vacate_first: true,
    });
    assert!(matches!(
        plan_in(&missing_established, MachineId::new(1).unwrap()),
        Err(Error::Violation { .. })
    ));

    // Negative Twin 3a: Replacement missing content_projection -> rejects as Violation.
    let missing_content = build_scenario(Scenario {
        home_whole: &[d_content],
        home_projected: &[],
        home_additional: &[],
        home_establishments: &[],
        extracted_whole: &[d_content],
        replacement_whole: &[],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(true, true, false, false),
        vacate_first: true,
    });
    assert!(matches!(
        plan_in(&missing_content, MachineId::new(1).unwrap()),
        Err(Error::Violation { .. })
    ));

    // Negative Twin 3b: Extraction dropping content_projection -> rejects as Violation.
    let dropped_content_on_move = build_scenario(Scenario {
        home_whole: &[d_content],
        home_projected: &[],
        home_additional: &[],
        home_establishments: &[],
        extracted_whole: &[],
        replacement_whole: &[d_content],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(true, true, false, false),
        vacate_first: true,
    });
    assert!(matches!(
        plan_in(&dropped_content_on_move, MachineId::new(1).unwrap()),
        Err(Error::Violation { .. })
    ));

    // Negative Twin 3c: Overwriting an occupied content_projection home without vacating -> rejects as Violation.
    let overwrite_content = build_scenario(Scenario {
        home_whole: &[d_content],
        home_projected: &[],
        home_additional: &[],
        home_establishments: &[],
        extracted_whole: &[],
        replacement_whole: &[d_content],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(true, true, false, false),
        vacate_first: false,
    });
    assert!(matches!(
        plan_in(&overwrite_content, MachineId::new(1).unwrap()),
        Err(Error::Violation { .. })
    ));

    // Negative Twin 3d: access_policy forbidding take -> rejects on MoveStructuralField as Violation (not Unsupported).
    let forbid_take = build_scenario(Scenario {
        home_whole: &[d_policy],
        home_projected: &[],
        home_additional: &[],
        home_establishments: &[],
        extracted_whole: &[d_policy],
        replacement_whole: &[d_policy],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(false, true, false, false),
        vacate_first: true,
    });
    let forbid_take_error = plan_in(&forbid_take, MachineId::new(1).unwrap()).unwrap_err();
    assert!(matches!(forbid_take_error, Error::Violation { .. }));
    assert_eq!(
        forbid_take_error.site(),
        Some(Site::Operation(OperationId::new(4).unwrap()))
    );

    // Negative Twin 3e: access_policy forbidding write -> rejects on StoreStructuralField as Violation.
    let forbid_write = build_scenario(Scenario {
        home_whole: &[d_policy],
        home_projected: &[],
        home_additional: &[],
        home_establishments: &[],
        extracted_whole: &[d_policy],
        replacement_whole: &[d_policy],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(true, false, false, false),
        vacate_first: true,
    });
    let forbid_write_error = plan_in(&forbid_write, MachineId::new(1).unwrap()).unwrap_err();
    assert!(matches!(forbid_write_error, Error::Violation { .. }));
    assert_eq!(
        forbid_write_error.site(),
        Some(Site::Operation(OperationId::new(5).unwrap()))
    );

    // Negative Twin 3f: access_policy forbidding readers/writers AND inherited via required_domain_closure -> rejects.
    let forbid_inherited_readers = build_scenario(Scenario {
        home_whole: &[d_inherited],
        home_projected: &[],
        home_additional: &[],
        home_establishments: &[],
        extracted_whole: &[d_inherited],
        replacement_whole: &[d_inherited],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(true, true, true, false),
        vacate_first: true,
    });
    assert!(matches!(
        plan_in(&forbid_inherited_readers, MachineId::new(1).unwrap()),
        Err(Error::Violation { .. })
    ));
}
