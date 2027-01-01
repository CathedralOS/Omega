// Unit and scaling tests for default requirement inventories, byte qualification changes, window
// writes, and routed-domain restoration.

use super::*;
use semantic_vocabulary::{
    ByteSequencePredicate, ContractId, DomainSemanticId, IntegerSign, OperationId,
    StructuralPlaceKind,
};
use terminal_psi::{
    ArrayExtent, MachineContract, OperationResult, RegisterTargetApplicability, StructuralAccess,
    StructuralDomainPredicate, StructuralMultiplicity, StructuralParameterDeclaration,
    StructuralPathQualification, StructuralPlaceDeclaration, TerminalIdentityIndex,
};

fn ty(id: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: TerminalIdentityIndex::ABSENT,
        quotient_carrier: None,
        id: StructuralTypeId::new(id).unwrap(),
        identity: TerminalIdentityIndex::ABSENT,
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
        requires: Vec::new(),
    }
}

pub(super) fn types(length: u64) -> Vec<StructuralTypeDeclaration> {
    vec![
        ty(
            1,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
            )),
        ),
        ty(
            2,
            StructuralTypeShape::FixedArray {
                element: StructuralTypeId::new(1).unwrap(),
                length: ArrayExtent::Literal(length),
            },
        ),
    ]
}

pub(super) fn machine() -> TerminalMachine {
    let root = PlaceId::new(2).unwrap();
    let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
    contract
        .structural_parameters
        .push(StructuralParameterDeclaration {
            place: root,
            position: 0,
            structural_type: StructuralTypeId::new(2).unwrap(),
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::MutableBorrow,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        });
    TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: MachineId::new(1).unwrap(),
        attachment: None,
        ranked_scc: None,
        structural_places: vec![StructuralPlaceDeclaration {
            id: root,
            kind: StructuralPlaceKind::Parameter { position: 0 },
        }]
        .into(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: BlockId::new(1).unwrap(),
        blocks: Default::default(),
        contract,
    }
}

#[test]
fn byte_checks_validate_declarations_even_without_matching_changes() {
    use super::byte_qualification_change_judgments_in as check;
    let mut machine = machine();
    let mut module = TerminalModule::for_entry(machine.id);
    module.types.structural_types = types(8);
    let mut analysis = crate::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(
        &module.types.structural_types,
        &[],
    );
    assert!(check(&module, &machine, &mut analysis).unwrap().is_empty());
    let parameter = machine.contract.structural_parameters[0].clone();
    machine
        .contract
        .structural_parameters
        .push(parameter.clone());
    let error = check(&module, &machine, &mut analysis).unwrap_err();
    assert_eq!(error.machine, Some(machine.id));
    assert_eq!(
        error.detail,
        "a structural place declares its memberships twice"
    );
    machine.contract.structural_parameters.pop();
    machine.blocks.push(terminal_psi::Block {
        id: machine.entry,
        parameters: Default::default(),
        erased_scalar_formals: Vec::new().into(),
        erased_proof_formals: Vec::new().into(),
        structural_parameters: Default::default(),
        assembly_exit: None,
        operations: Default::default(),
        terminator: terminal_psi::Terminator::Jump {
            edge: EdgeId::new(1).unwrap(),
            target: BlockId::new(2).unwrap(),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            cleanup_actions: Vec::new().into(),
        },
    });
    let error = check(&module, &machine, &mut analysis).unwrap_err();
    assert_eq!(error.machine, Some(machine.id));
    assert_eq!(
        error.detail,
        "byte qualification successor names an absent block"
    );
    machine.blocks.clear();

    let change = terminal_psi::StructuralQualificationChange {
        machine: machine.id,
        edge: EdgeId::new(1).unwrap(),
        argument_ordinal: 0,
        source: parameter.place,
        destination: parameter.place,
        establishments: Vec::new(),
    };
    module
        .types
        .structural_qualification_changes
        .push(change.clone());
    assert_eq!(
        check(&module, &machine, &mut analysis).unwrap_err().detail,
        "byte qualification change names no successor argument"
    );
    module.types.structural_qualification_changes.push(change);
    assert_eq!(
        check(&module, &machine, &mut analysis).unwrap_err().detail,
        "byte qualification change repeats an exact successor argument"
    );
}

fn change(owner: u64, edge: u64, ordinal: u32) -> StructuralQualificationChange {
    StructuralQualificationChange {
        machine: MachineId::new(owner).unwrap(),
        edge: EdgeId::new(edge).unwrap(),
        argument_ordinal: ordinal,
        source: PlaceId::new(2).unwrap(),
        destination: PlaceId::new(2).unwrap(),
        establishments: Vec::new(),
    }
}

#[test]
fn shared_byte_changes_preserve_errors_and_rebind_to_the_new_module() {
    let body = machine();
    let mut module = TerminalModule::for_entry(body.id);
    module.types.structural_types = types(8);
    module.machines.push(body);
    module.types.structural_qualification_changes = vec![
        change(9, 1, 0),
        change(1, 3, 1),
        change(9, 1, 0),
        change(1, 2, 0),
        change(1, 3, 0),
        change(1, 3, 1),
    ];
    let mut carried = None;
    for (count, expected) in [
        (
            6,
            Some("byte qualification change repeats an exact successor argument"),
        ),
        (
            5,
            Some("byte qualification change names no successor argument"),
        ),
        (1, None),
        (0, None),
    ] {
        module
            .types
            .structural_qualification_changes
            .truncate(count);
        let bundle = match carried {
            None => crate::ModuleAnalyses::new(&module),
            Some(cache) => crate::ModuleAnalyses::from_reusable(&module, cache, &[0]),
        }
        .unwrap();
        let mut analysis =
            crate::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(
                &module.types.structural_types,
                &[],
            );
        let machine = &module.machines[0];
        let shared =
            byte_qualification_change_judgments_with_analyses(&bundle, machine, &mut analysis);
        assert_eq!(
            shared,
            byte_qualification_change_judgments_in(&module, machine, &mut analysis)
        );
        assert_eq!(shared.err().map(|error| error.detail), expected);
        let rows = bundle.qualification_changes(machine.id);
        assert!(rows.iter().all(|row| row.machine == machine.id));
        assert!(
            rows.iter()
                .is_sorted_by_key(|row| (row.edge, row.argument_ordinal))
        );
        assert!(
            bundle
                .qualification_changes(MachineId::new(8).unwrap())
                .is_empty()
        );
        carried = Some(bundle.into_reusable());
    }
}

#[test]
fn byte_check_scaling_with_unrelated_changes() {
    use std::hint::black_box;
    let machine = machine();
    for count in [0, 1024, 16384] {
        let mut module = TerminalModule::for_entry(machine.id);
        module.types.structural_types = types(8);
        module.types.structural_qualification_changes =
            (1..=count).rev().map(|edge| change(2, edge, 0)).collect();
        let mut analysis =
            crate::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(
                &module.types.structural_types,
                &[],
            );
        let bundle = crate::ModuleAnalyses::new(&module).unwrap();
        for indexed in [false, true] {
            let start = std::time::Instant::now();
            for _ in 0..512 {
                let rows = if indexed {
                    byte_qualification_change_judgments_with_analyses(
                        black_box(&bundle),
                        &machine,
                        &mut analysis,
                    )
                } else {
                    byte_qualification_change_judgments_in(
                        black_box(&module),
                        &machine,
                        &mut analysis,
                    )
                }
                .unwrap();
                assert!(rows.is_empty());
            }
            eprintln!(
                "changes={count} calls=512 indexed={indexed} elapsed_us={}",
                start.elapsed().as_micros()
            );
        }
    }
}

#[test]
fn byte_check_scaling_without_changes() {
    use crate::descriptors::descriptor_lifetimes::locations::SlotInventoryTemplate;
    use std::hint::black_box;
    use std::sync::OnceLock;
    let machine = machine();
    let mut module = TerminalModule::for_entry(machine.id);
    module.types.structural_types = types(8);
    let scalar = module.types.structural_types[0].shape.clone();
    eprintln!(
        "slot_bytes={}",
        std::mem::size_of::<OnceLock<Option<SlotInventoryTemplate>>>()
    );
    for count in [128, 1024, 4096] {
        while module.types.structural_types.len() < count {
            let id = module.types.structural_types.len() as u64 + 1;
            module.types.structural_types.push(ty(id, scalar.clone()));
        }
        let mut analysis =
            crate::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(
                &module.types.structural_types,
                &[],
            );
        let start = std::time::Instant::now();
        for _ in 0..2048 {
            let rows =
                byte_qualification_change_judgments_in(black_box(&module), &machine, &mut analysis)
                    .unwrap();
            assert!(rows.is_empty());
        }
        eprintln!(
            "types={count} calls=2048 elapsed_us={}",
            start.elapsed().as_micros()
        );
    }
}

pub(super) fn domain(carrier: StructuralTypeId) -> StructuralDomainDeclaration {
    let subject = PlaceId::new(9).unwrap();
    StructuralDomainDeclaration {
        required_memberships: Some(Vec::new()),
        complete_predicate_theory: true,
        predicate: Some(StructuralDomainPredicate {
            subject,
            proposition: Proposition::Equal(
                ScalarTerm::byte_sequence_predicate(
                    ByteSequencePredicate::ValidUtf8,
                    subject,
                    Vec::new(),
                ),
                ScalarTerm::Boolean(true),
            ),
        }),
        id: StructuralDomainId::new(1).unwrap(),
        semantic_domain: DomainSemanticId::new(1).unwrap(),
        identity: TerminalIdentityIndex(1),
        carrier,
        subject_identity: TerminalIdentityIndex::ABSENT,
        content_projection: None,
        byte_predicate: None,
        establishment_routes: None,
        access_policy: None,
    }
}

fn store(path: Vec<StructuralPathSegment>) -> Operation {
    Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Unit,
        OperationKind::WriteOnlyPrimitiveStore {
            destination: PlaceId::new(2).unwrap(),
            path,
            value: ValueId::new(1).unwrap(),
            range_obligation: None,
        },
    )
}

#[test]
fn a_partial_write_preserves_constant_content_and_still_owes_its_predicate() {
    use semantic_vocabulary::{
        ContentAlgebra, ContentAlgebraKind, ContentDomainId, ContentProjectionExpression,
        ContentProjectionIdentity, ContentProjectionScalar,
    };
    let types = types(2);
    let mut machine = machine();
    let mut owner = domain(types[1].id);
    let input = &mut machine.structural_parameters[0];
    input.qualifications.push(owner.id);
    let algebra = ContentAlgebra {
        kind: ContentAlgebraKind::Quantity,
        parameter: "Bytes".into(),
    };
    let value = ContentProjectionExpression::Quantity(ContentProjectionScalar::Natural("2".into()));
    owner.content_projection = Some(terminal_psi::StructuralContentProjection {
        identity: ContentProjectionIdentity {
            domain: ContentDomainId::new(owner.semantic_domain.get()).unwrap(),
            projection_report_fingerprint: value.report_fingerprint(&algebra),
        },
        algebra,
        expression: value,
    });
    let mut domains = [owner];
    let defaults = DefaultRequirements::new(&types, &domains, &machine).unwrap();
    let held = defaults.declared(|_, _, _| None).unwrap();
    assert_eq!(held.len(), 1);
    assert_eq!(held[0].origin, DefaultClause::Domain(domains[0].id));
    assert!(matches!(
        defaults.clause(&held[0]).unwrap(),
        Proposition::Equal(..)
    ));
    let changed = store(vec![StructuralPathSegment::FixedIndex(0)]);
    assert_eq!(defaults.declared_operation(&changed).unwrap(), held);
    assert!(
        defaults
            .storage(machine.structural_parameters[0].place, &[])
            .is_err()
    );
    let projection = domains[0].content_projection.as_mut().unwrap();
    projection.expression = ContentProjectionExpression::Quantity(
        ContentProjectionScalar::RuntimeScalarEmbedding(vec!["length".into()]),
    );
    projection.identity.projection_report_fingerprint = projection
        .expression
        .report_fingerprint(&projection.algebra);
    let defaults = DefaultRequirements::new(&types, &domains, &machine).unwrap();
    assert_eq!(
        defaults.declared_operation(&changed).unwrap_err().detail,
        "a named default has no complete storage predicate theory"
    );
}

/// A whole stored value carries the content domain its destination displays,
/// so the lender owes no predicate for it (allocation's `bump.omg` stores a
/// split's `rest` into its `@mutable` strategy's `tail`). Under a destination
/// that does not display the domain, the lender's content still owes a proof.
#[test]
fn a_whole_stored_value_delivers_the_content_domain_its_destination_displays() {
    use semantic_vocabulary::{
        ContentAlgebra, ContentAlgebraKind, ContentDomainId, ContentProjectionExpression,
        ContentProjectionIdentity, ContentProjectionScalar,
    };
    let types = types(2);
    let mut machine = machine();
    let mut owner = domain(types[1].id);
    owner.predicate.as_mut().unwrap().proposition = Proposition::Truth;
    machine.structural_parameters[0]
        .qualifications
        .push(owner.id);
    let algebra = ContentAlgebra {
        kind: ContentAlgebraKind::Quantity,
        parameter: "Bytes".into(),
    };
    let value = ContentProjectionExpression::Quantity(ContentProjectionScalar::Natural("2".into()));
    owner.content_projection = Some(terminal_psi::StructuralContentProjection {
        identity: ContentProjectionIdentity {
            domain: ContentDomainId::new(owner.semantic_domain.get()).unwrap(),
            projection_report_fingerprint: value.report_fingerprint(&algebra),
        },
        algebra,
        expression: value,
    });
    let domains = [owner];
    let defaults = DefaultRequirements::new(&types, &domains, &machine).unwrap();
    let root = PlaceId::new(2).unwrap();
    let mut lost = Vec::new();
    defaults
        .append_lost(&mut lost, root, &[], root, &[])
        .unwrap();
    assert!(lost.is_empty(), "{lost:?}");
    let element = [StructuralPathSegment::FixedIndex(0)];
    let error = defaults
        .append_lost(&mut lost, root, &element, root, &[])
        .unwrap_err();
    assert_eq!(
        error.detail,
        "a named default has no complete storage predicate theory"
    );
}

#[test]
fn member_store_in_a_record_view_restores_the_record_and_its_underlying_scalar() {
    let mut types = types(1);
    let mut record = ty(
        3,
        StructuralTypeShape::Record {
            fields: vec![terminal_psi::StructuralFieldDeclaration {
                id: StructuralFieldId::new(1).unwrap(),
                identity: TerminalIdentityIndex(1),
                declaration_identity: TerminalIdentityIndex::ABSENT,
                relevance: Default::default(),
                inline_carrier: None,
                field_type: terminal_psi::StructuralFieldType::Structural(types[0].id),
                storage: None,
            }],
            storage: terminal_psi::StructuralRecordStorage::Packed,
        },
    );
    types[0].requires.push(Proposition::Truth);
    record.requires.push(Proposition::Truth);
    let path = [
        StructuralPathSegment::FixedIndex(0),
        StructuralPathSegment::RepresentationView {
            structural_type: record.id,
            stored_scalar: None,
        },
    ];
    types.push(record);
    let machine = machine();
    let defaults = DefaultRequirements::new(&types, &[], &machine).unwrap();
    let root = machine.structural_parameters[0].place;
    let owners = defaults.owners(root, &path, true).unwrap();
    let paths = owners
        .iter()
        .map(|row| row.path.as_slice())
        .collect::<Vec<_>>();
    assert_eq!(paths, [path.as_slice(), &path[..1]]);

    // After stripping the representation step, the same scalar defaults
    // remain due. A field directly on the scalar is still impossible.
    let backing = &path[..1];
    let restored = defaults.owners(root, backing, false).unwrap();
    assert_eq!(restored, owners[1..]);
    assert!(defaults.owners(root, backing, true).is_err());
}

#[test]
fn named_defaults_are_rerooted_goals_not_membership_truth() {
    let mut types = types(2);
    types[1].requires.push(Proposition::Truth);
    let mut machine = machine();
    machine.structural_parameters[0]
        .qualifications
        .push(StructuralDomainId::new(1).unwrap());
    let domains = vec![domain(types[1].id)];
    let defaults = DefaultRequirements::new(&types, &domains, &machine).unwrap();
    let rows = defaults
        .declared_operation(&store(vec![StructuralPathSegment::FixedIndex(0)]))
        .unwrap();
    assert_eq!(rows.len(), 2);
    assert_eq!(defaults.clause(&rows[0]).unwrap(), Proposition::Truth);
    assert_eq!(
        defaults.clause(&rows[1]).unwrap(),
        Proposition::Equal(
            ScalarTerm::byte_sequence_predicate(
                ByteSequencePredicate::ValidUtf8,
                PlaceId::new(1).unwrap(),
                Vec::new()
            ),
            ScalarTerm::Boolean(true),
        )
    );
    assert_eq!(defaults.declared(|_, _, _| None).unwrap(), rows);
}

#[test]
fn exclusive_calls_owe_the_same_owner_defaults_as_a_store() {
    let mut types = types(2);
    types[1].requires.push(Proposition::Truth);
    let mut machine = machine();
    machine.structural_parameters[0]
        .qualifications
        .push(StructuralDomainId::new(1).unwrap());
    let domains = vec![domain(types[1].id)];
    let defaults = DefaultRequirements::new(&types, &domains, &machine).unwrap();
    let path = vec![StructuralPathSegment::FixedIndex(0)];
    let expected = defaults.declared_operation(&store(path.clone())).unwrap();
    assert_eq!(expected.len(), 2);
    for (access, path, owes) in [
        (StructuralAccess::MutableBorrow, path.clone(), true),
        (StructuralAccess::WriteOnlyBorrow, path.clone(), true),
        (StructuralAccess::SharedBorrow, path, false),
        (StructuralAccess::MutableBorrow, Vec::new(), false),
    ] {
        let call = Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: MachineId::new(2).unwrap(),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: vec![StructuralArgument {
                    place: PlaceId::new(2).unwrap(),
                    path: path.into(),
                    access,
                }]
                .into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        );
        let actual = defaults.declared_operation(&call).unwrap();
        if owes {
            assert_eq!(actual, expected);
        } else {
            assert!(actual.is_empty());
        }
    }
}

#[test]
fn additional_input_membership_is_not_a_declared_default() {
    let types = types(2);
    let mut machine = machine();
    machine.structural_parameters[0]
        .additional_input_qualifications
        .push(StructuralPathQualification {
            path: [].into(),
            domain: StructuralDomainId::new(1).unwrap(),
        });
    let result_place = PlaceId::new(3).unwrap();
    machine.result = terminal_psi::TerminalMachineResult::Structural(
        terminal_psi::StructuralResultDeclaration {
            place: result_place,
            structural_type: types[1].id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: vec![StructuralDomainId::new(1).unwrap()].into(),
            projected_qualifications: Vec::new().into(),
            reference_sources: Vec::new().into(),
        },
    );
    machine.structural_places.push(StructuralPlaceDeclaration {
        id: result_place,
        kind: StructuralPlaceKind::Result,
    });
    let domains = vec![domain(types[1].id)];
    let defaults = DefaultRequirements::new(&types, &domains, &machine).unwrap();
    assert!(defaults.declared(|_, _, _| None).unwrap().is_empty());
    assert!(
        defaults
            .declared_operation(&store(vec![StructuralPathSegment::FixedIndex(0)]))
            .unwrap()
            .is_empty()
    );
}

#[test]
fn a_window_write_must_preserve_domains_on_its_backing_elements() {
    let types = types(4);
    let domains = [domain(types[0].id)];
    let mut machine = machine();
    let root = machine.structural_parameters[0].place;
    for (qualified, allowed) in [
        (StructuralPathSegment::FixedIndex(0), true),
        (StructuralPathSegment::FixedIndex(1), false),
        (StructuralPathSegment::AllElements, false),
    ] {
        machine.structural_parameters[0].projected_qualifications =
            vec![StructuralPathQualification {
                path: [qualified].into(),
                domain: domains[0].id,
            }]
            .into();
        let defaults = DefaultRequirements::new(&types, &domains, &machine).unwrap();
        let range = StructuralPathSegment::FixedRange { start: 1, end: 3 };
        assert_eq!(
            defaults
                .check_window_element_domains(root, &[range])
                .is_ok(),
            allowed
        );
    }
}

#[test]
fn a_window_requires_coordinates_only_for_its_potential_owners() {
    use crate::borrowed_storage::Projection;

    let root = PlaceId::new(2).unwrap();
    let window = Projection::window(
        ValueId::new(1).unwrap(),
        ValueId::new(2).unwrap(),
        (BlockId::new(1).unwrap(), 0),
    );
    let project = |types: &[_], domains: &[_], machine: &TerminalMachine| {
        DefaultRequirements::new(types, domains, machine)
            .unwrap()
            .has_no_window_defaults(
                root,
                &window,
                &[],
                WindowWrite::Store(&[StructuralPathSegment::FixedIndex(1)]),
            )
            .unwrap()
    };
    let mut types = types(2);
    let record = StructuralTypeShape::Record {
        fields: Vec::new(),
        storage: terminal_psi::StructuralRecordStorage::Packed,
    };
    types[0].shape = record.clone();
    types[1].shape = StructuralTypeShape::ElementView {
        element: types[0].id,
        access: Some(StructuralAccess::MutableBorrow),
    };
    let mut unrelated = ty(3, record);
    unrelated.requires.push(Proposition::Truth);
    types.push(unrelated);
    let mut machine = machine();
    assert!(project(&types, &[], &machine));

    types[0].requires.push(Proposition::Truth);
    assert!(!project(&types, &[], &machine));
    let handback = |types: &[_], machine: &TerminalMachine, projection: &Projection, displayed| {
        DefaultRequirements::new(types, &[], machine)
            .unwrap()
            .has_no_window_defaults(root, projection, &[], WindowWrite::ExclusiveCall(displayed))
            .unwrap()
    };
    let selected = window.then(&Projection::new(&[StructuralPathSegment::FixedIndex(1)]));
    let element = types[0].id;
    let view = types[1].id;
    assert!(handback(&types, &machine, &selected, element));
    assert!(!handback(&types, &machine, &selected, view));
    let recast = selected.then(&Projection::new(&[
        StructuralPathSegment::RepresentationView {
            structural_type: element,
            stored_scalar: None,
        },
    ]));
    assert!(!handback(&types, &machine, &recast, element));
    assert!(handback(&types, &machine, &window, view));
    assert!(!handback(&types, &machine, &window, element));
    // This clause belongs to the containing collection. Handing back one
    // valid element, or every element of a subview, cannot establish it.
    types[1].requires.push(Proposition::Truth);
    assert!(!handback(&types, &machine, &selected, element));
    assert!(!handback(&types, &machine, &window, view));
    types[1].requires.clear();
    types[0].requires.clear();

    let owner = domain(types[1].id);
    machine.structural_parameters[0]
        .qualifications
        .push(owner.id);
    assert!(!handback(&types, &machine, &selected, element));
    assert!(!project(&types, &[owner], &machine));
}

#[test]
fn plain_arrays_do_not_enumerate_elements_for_default_inventory() {
    let types = types(u64::MAX);
    let machine = machine();
    let defaults = DefaultRequirements::new(&types, &[], &machine).unwrap();
    assert!(defaults.declared(|_, _, _| None).unwrap().is_empty());
    assert!(
        defaults
            .declared_operation(&store(vec![StructuralPathSegment::FixedIndex(0)]))
            .unwrap()
            .is_empty()
    );
}

#[test]
fn a_universal_marker_leaves_only_the_sparse_element_predicate() {
    use StructuralPathSegment::{AllElements, FixedIndex};

    let types = types(u64::MAX);
    let mut marker = domain(types[0].id);
    marker.predicate = None;
    let mut predicated = domain(types[0].id);
    predicated.id = StructuralDomainId::new(2).unwrap();
    predicated.semantic_domain = DomainSemanticId::new(2).unwrap();
    predicated.identity = TerminalIdentityIndex(2);
    let mut machine = machine();
    let index = u64::MAX - 1;
    machine.structural_parameters[0].projected_qualifications = vec![
        StructuralPathQualification {
            path: [AllElements].into(),
            domain: marker.id,
        },
        StructuralPathQualification {
            path: [FixedIndex(index)].into(),
            domain: predicated.id,
        },
    ]
    .into();
    let domains = [marker, predicated];
    let defaults = DefaultRequirements::new(&types, &domains, &machine).unwrap();
    let rows = defaults.declared(|_, _, _| None).unwrap();
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].path, [FixedIndex(index)]);
    assert_eq!(rows[0].origin, DefaultClause::Domain(domains[1].id));
}

#[test]
fn a_nested_element_predicate_reaches_each_concrete_storage_path_once() {
    use StructuralPathSegment::{AllElements, FixedIndex};

    let mut types = types(3);
    types.push(ty(
        3,
        StructuralTypeShape::FixedArray {
            element: types[1].id,
            length: ArrayExtent::Literal(2),
        },
    ));
    let domains = [domain(types[0].id)];
    let mut machine = machine();
    let parameter = &mut machine.structural_parameters[0];
    parameter.structural_type = types[2].id;
    for path in [
        vec![AllElements, AllElements],
        vec![FixedIndex(1), FixedIndex(2)],
    ] {
        parameter
            .projected_qualifications
            .push(StructuralPathQualification {
                path: path.into(),
                domain: domains[0].id,
            });
    }
    let defaults = DefaultRequirements::new(&types, &domains, &machine).unwrap();
    let paths = defaults
        .declared(|_, _, _| None)
        .unwrap()
        .into_iter()
        .map(|row| row.path)
        .collect::<Vec<_>>();
    let expected = (0..2)
        .flat_map(|outer| (0..3).map(move |inner| vec![FixedIndex(outer), FixedIndex(inner)]))
        .collect::<Vec<_>>();
    assert_eq!(paths, expected);
}

#[test]
fn reference_display_owes_restoration_on_write_without_becoming_a_snapshot_default() {
    let mut types = types(2);
    types.push(ty(
        3,
        StructuralTypeShape::Reference {
            referent: types[1].id,
            access: StructuralAccess::MutableBorrow,
        },
    ));
    let mut machine = machine();
    machine.structural_parameters[0].structural_type = types[2].id;
    machine.structural_parameters[0]
        .projected_qualifications
        .push(StructuralPathQualification {
            path: [StructuralPathSegment::Referent].into(),
            domain: StructuralDomainId::new(1).unwrap(),
        });
    let domains = vec![domain(types[1].id)];
    let defaults = DefaultRequirements::new(&types, &domains, &machine).unwrap();
    let owed = defaults
        .declared_operation(&store(vec![
            StructuralPathSegment::Referent,
            StructuralPathSegment::FixedIndex(0),
        ]))
        .unwrap();
    assert_eq!(
        owed,
        vec![DefaultRequirement {
            root: machine.structural_parameters[0].place,
            path: vec![StructuralPathSegment::Referent],
            carrier: types[1].id,
            origin: DefaultClause::Domain(domains[0].id),
        }]
    );
    let refused = defaults
        .snapshot_at(
            machine.structural_parameters[0].place,
            &[StructuralPathSegment::Referent],
            types[1].id,
        )
        .unwrap_err();
    assert_eq!(
        refused.detail,
        "a reference display is not a lender's declared default"
    );
}

#[test]
fn sparse_snapshot_names_the_read_index_and_each_explicit_qualification() {
    use StructuralPathSegment::FixedIndex;

    let mut types = types(4096);
    types[0].shape = StructuralTypeShape::Record {
        fields: Vec::new(),
        storage: terminal_psi::StructuralRecordStorage::Packed,
    };
    types[0].requires.push(Proposition::Truth);
    let domains = [domain(types[0].id)];
    let mut machine = machine();
    machine.structural_parameters[0]
        .projected_qualifications
        .push(StructuralPathQualification {
            path: [FixedIndex(11)].into(),
            domain: domains[0].id,
        });
    let defaults = DefaultRequirements::new(&types, &domains, &machine).unwrap();
    let sparse = defaults.declared(|_, _, _| Some(vec![4095])).unwrap();
    let paths: Vec<_> = sparse.into_iter().map(|row| row.path).collect();
    assert_eq!(
        paths,
        [
            vec![FixedIndex(11)],
            vec![FixedIndex(11)],
            vec![FixedIndex(4095)]
        ]
    );
    assert_eq!(defaults.declared(|_, _, _| None).unwrap().len(), 4097);
}

#[test]
fn declared_snapshot_seeds_and_snapshot_at_avoid_expanding_fixed_arrays() {
    use StructuralPathSegment::FixedIndex;

    let mut types = types(4096);
    types[0].shape = StructuralTypeShape::Record {
        fields: Vec::new(),
        storage: terminal_psi::StructuralRecordStorage::Packed,
    };
    types[0].requires.push(Proposition::Truth);
    let domains = [domain(types[0].id)];
    let mut machine = machine();
    machine.structural_parameters[0]
        .projected_qualifications
        .push(StructuralPathQualification {
            path: [FixedIndex(11)].into(),
            domain: domains[0].id,
        });
    let defaults = DefaultRequirements::new(&types, &domains, &machine).unwrap();
    let seeds = defaults.declared_snapshot_seeds().unwrap();
    assert_eq!(
        seeds,
        vec![(PlaceId::new(2).unwrap(), vec![FixedIndex(11)], types[0].id)]
    );
    let clauses = defaults
        .snapshot_at(PlaceId::new(2).unwrap(), &[FixedIndex(11)], types[0].id)
        .unwrap();
    assert_eq!(clauses.len(), 2);
}

#[test]
fn zero_initialization_skips_inactive_sum_variant_wildcard_qualifications() {
    use semantic_vocabulary::{
        ContentAlgebra, ContentAlgebraKind, ContentDomainId, ContentProjectionExpression,
        ContentProjectionIdentity, ContentProjectionScalar, EdgeId, StructuralCaseId,
        StructuralFieldId,
    };
    use terminal_psi::{
        BindingRelevance, Block, StructuralCaseDeclaration, StructuralFieldDeclaration,
        StructuralFieldType, StructuralOperationResult, StructuralRecordStorage, Terminator,
    };

    let payload_id = StructuralTypeId::new(1).unwrap();
    let sum_id = StructuralTypeId::new(2).unwrap();
    let array_id = StructuralTypeId::new(3).unwrap();
    let empty_case = StructuralCaseId::new(1).unwrap();
    let held_case = StructuralCaseId::new(2).unwrap();
    let storage_field_id = StructuralFieldId::new(1).unwrap();
    let storage_field_name = TerminalIdentityIndex(10);

    let payload_type = ty(
        1,
        StructuralTypeShape::Record {
            fields: Vec::new(),
            storage: StructuralRecordStorage::Packed,
        },
    );
    let held_declaration = StructuralCaseDeclaration {
        declaration_identity: TerminalIdentityIndex::ABSENT,
        id: held_case,
        identity: TerminalIdentityIndex(11),
        fields: vec![StructuralFieldDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            inline_carrier: None,
            id: storage_field_id,
            identity: storage_field_name,
            relevance: BindingRelevance::default(),
            field_type: StructuralFieldType::Structural(payload_id),
            storage: None,
        }],
    };
    let empty_declaration = StructuralCaseDeclaration {
        declaration_identity: TerminalIdentityIndex::ABSENT,
        id: empty_case,
        identity: TerminalIdentityIndex(12),
        fields: Vec::new(),
    };
    let build_types = |cases: Vec<StructuralCaseDeclaration>| {
        vec![
            payload_type.clone(),
            ty(2, StructuralTypeShape::Sum { cases }),
            ty(
                3,
                StructuralTypeShape::FixedArray {
                    element: sum_id,
                    length: ArrayExtent::Literal(4),
                },
            ),
        ]
    };

    let mut content_domain = domain(payload_id);
    content_domain.predicate.as_mut().unwrap().proposition = Proposition::Truth;
    let algebra = ContentAlgebra {
        kind: ContentAlgebraKind::Quantity,
        parameter: "Bytes".into(),
    };
    let value = ContentProjectionExpression::Quantity(ContentProjectionScalar::Natural("1".into()));
    content_domain.content_projection = Some(terminal_psi::StructuralContentProjection {
        identity: ContentProjectionIdentity {
            domain: ContentDomainId::new(content_domain.semantic_domain.get()).unwrap(),
            projection_report_fingerprint: value.report_fingerprint(&algebra),
        },
        algebra,
        expression: value,
    });
    let domains = [content_domain];

    let zero_place = PlaceId::new(3).unwrap();
    let zero_op = Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
            place: zero_place,
            structural_type: array_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: vec![StructuralPathQualification {
                path: [
                    StructuralPathSegment::AllElements,
                    StructuralPathSegment::Case(held_case),
                    StructuralPathSegment::Field(storage_field_name),
                ]
                .into(),
                domain: domains[0].id,
            }]
            .into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        })),
        OperationKind::EstablishZeroedStructural {},
    );
    let mut machine = machine();
    machine.structural_parameters.clear();
    machine.structural_places = vec![StructuralPlaceDeclaration {
        id: zero_place,
        kind: StructuralPlaceKind::OperationResult {
            producer: OperationId::new(1).unwrap(),
            structural_type: array_id,
        },
    }]
    .into();
    machine.blocks.push(Block {
        id: BlockId::new(1).unwrap(),
        parameters: Default::default(),
        erased_scalar_formals: Vec::new().into(),
        erased_proof_formals: Vec::new().into(),
        structural_parameters: Default::default(),
        assembly_exit: None,
        operations: vec![zero_op.clone()].into(),
        terminator: Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    });

    // Positive: `Empty` is the first (zero-initialized) case, so `Held`'s
    // content-bearing domain qualification is inactive during zero-init.
    let positive_types = build_types(vec![empty_declaration.clone(), held_declaration.clone()]);
    let positive = DefaultRequirements::new(&positive_types, &domains, &machine).unwrap();
    assert!(
        positive.declared_operation(&zero_op).unwrap().is_empty(),
        "inactive non-first sum case must owe no zero-restoration clause"
    );

    // Negative twin: putting `Held` first makes its content-bearing domain
    // active under zero-initialization, which must still be rejected.
    let negative_types = build_types(vec![held_declaration, empty_declaration]);
    let negative = DefaultRequirements::new(&negative_types, &domains, &machine).unwrap();
    let error = negative.declared_operation(&zero_op).unwrap_err();
    assert_eq!(
        error.detail,
        "a named default has no complete storage predicate theory"
    );
}

#[test]
fn exclusive_call_honors_callee_membership_ensures_and_reference_display() {
    use semantic_vocabulary::{
        ContentAlgebra, ContentAlgebraKind, ContentDomainId, ContentPlaceVersion,
        ContentProjectionExpression, ContentProjectionIdentity, ContentProjectionScalar,
    };
    use terminal_psi::{RuntimeDomainMembership, StructuralArgument, TerminalModule};

    let carrier_id = StructuralTypeId::new(1).unwrap();
    let ref_id = StructuralTypeId::new(2).unwrap();
    let types = vec![
        ty(
            1,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
        ),
        ty(
            2,
            StructuralTypeShape::Reference {
                referent: carrier_id,
                access: StructuralAccess::MutableBorrow,
            },
        ),
    ];
    let content_domain = |id: u64| {
        let mut decl = domain(carrier_id);
        decl.id = StructuralDomainId::new(id).unwrap();
        decl.semantic_domain = DomainSemanticId::new(id).unwrap();
        decl.identity = TerminalIdentityIndex(id as u32);
        decl.predicate.as_mut().unwrap().proposition = Proposition::Truth;
        let algebra = ContentAlgebra {
            kind: ContentAlgebraKind::Quantity,
            parameter: "Bytes".into(),
        };
        let value =
            ContentProjectionExpression::Quantity(ContentProjectionScalar::Natural("1".into()));
        decl.content_projection = Some(terminal_psi::StructuralContentProjection {
            identity: ContentProjectionIdentity {
                domain: ContentDomainId::new(id).unwrap(),
                projection_report_fingerprint: value.report_fingerprint(&algebra),
            },
            algebra,
            expression: value,
        });
        decl
    };
    let granted = content_domain(1);
    let vacant = content_domain(2);
    let domains = [granted.clone(), vacant.clone()];

    // Caller holds a lender root with both Granted & Vacant, and passes a
    // weaker `@mutable` reference displaying only Granted (at `[Referent]`).
    let lender_place = PlaceId::new(2).unwrap();
    let weaker_ref_place = PlaceId::new(3).unwrap();
    let mut caller = machine();
    caller.structural_parameters = vec![
        StructuralParameterDeclaration {
            place: lender_place,
            position: 0,
            structural_type: carrier_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::MutableBorrow,
            qualifications: vec![granted.id, vacant.id].into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        },
        StructuralParameterDeclaration {
            place: weaker_ref_place,
            position: 1,
            structural_type: ref_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::Owned,
            qualifications: Vec::new().into(),
            projected_qualifications: vec![StructuralPathQualification {
                path: [StructuralPathSegment::Referent].into(),
                domain: granted.id,
            }]
            .into(),
            additional_input_qualifications: Vec::new().into(),
        },
    ];
    caller.structural_places = vec![
        StructuralPlaceDeclaration {
            id: lender_place,
            kind: StructuralPlaceKind::Parameter { position: 0 },
        },
        StructuralPlaceDeclaration {
            id: weaker_ref_place,
            kind: StructuralPlaceKind::Parameter { position: 1 },
        },
    ]
    .into();

    let callee_id = MachineId::new(2).unwrap();
    let callee_formal = PlaceId::new(4).unwrap();
    let mut callee = machine();
    callee.id = callee_id;
    callee.structural_parameters = vec![StructuralParameterDeclaration {
        place: callee_formal,
        position: 0,
        structural_type: carrier_id,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::MutableBorrow,
        qualifications: vec![granted.id].into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }];
    callee.membership_ensures = vec![RuntimeDomainMembership::Structural {
        root: callee_formal,
        path: Vec::new(),
        version: ContentPlaceVersion::Current,
        domain: vacant.id,
    }];

    let call = Operation::unsuspended(
        OperationId::new(2).unwrap(),
        OperationResult::Unit,
        OperationKind::CallUnit {
            callee: callee_id,
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: vec![StructuralArgument {
                place: weaker_ref_place,
                path: Vec::new().into(),
                access: StructuralAccess::MutableBorrow,
            }]
            .into(),
            claim_transfers: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
        },
    );

    let mut module = TerminalModule::for_entry(caller.id);
    module.machines = vec![caller.clone(), callee];

    // Positive: referent display delivers Granted and callee's checked
    // `membership_ensures` restores Vacant, so no storage predicate is owed.
    let defaults = DefaultRequirements::new(&types, &domains, &caller).unwrap();
    let delivered = defaults.delivered_domains(&module, &call, weaker_ref_place, &[], Some(0));
    let mut lost = Vec::new();
    defaults
        .append_lost_with_delivered(&mut lost, &delivered, lender_place, &[])
        .unwrap();
    assert!(lost.is_empty(), "{lost:?}");

    // Negative twin: without the callee's `membership_ensures` restoring
    // Vacant, passing the weaker `@mutable` view must still be rejected.
    module.machines[1].membership_ensures.clear();
    let undelivered = defaults.delivered_domains(&module, &call, weaker_ref_place, &[], Some(0));
    let error = defaults
        .append_lost_with_delivered(&mut lost, &undelivered, lender_place, &[])
        .unwrap_err();
    assert_eq!(
        error.detail,
        "a named default has no complete storage predicate theory"
    );
}

#[test]
fn a_byte_of_a_byte_view_is_plain_unless_its_view_declares_an_element_membership() {
    let root = PlaceId::new(2).unwrap();
    let byte = [StructuralPathSegment::FixedIndex(0)];
    let mut types = types(2);
    let mut machine = machine();

    // An element of `[u8; 2]` has the `u8` type row, so it is not this case.
    assert!(
        !DefaultRequirements::new(&types, &[], &machine)
            .unwrap()
            .plain_view_byte(root, &byte)
    );

    types[1].shape =
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::MutableBorrow),
        });
    let defaults = DefaultRequirements::new(&types, &[], &machine).unwrap();
    assert!(defaults.carrier(root, &byte).is_err());
    assert!(defaults.plain_view_byte(root, &byte));
    // The view itself has a type row and keeps its own clauses.
    assert!(!defaults.plain_view_byte(root, &[]));

    // A view whose elements carry a membership does not lend a plain byte.
    let domains = vec![domain(types[0].id)];
    machine.contract.structural_parameters[0].projected_qualifications =
        vec![StructuralPathQualification {
            path: [StructuralPathSegment::AllElements].into(),
            domain: domains[0].id,
        }]
        .into();
    assert!(
        !DefaultRequirements::new(&types, &domains, &machine)
            .unwrap()
            .plain_view_byte(root, &byte)
    );
}

#[test]
fn routed_domain_weakening_checks_restoration_without_blocking_field_writes() {
    use semantic_vocabulary::{
        ContentPlaceVersion, EdgeId, ScalarQualificationSetId, StructuralFieldId,
    };
    use terminal_psi::{
        BindingRelevance, Block, NominalDeclarationIdentity, OperationResult,
        RuntimeDomainMembership, StructuralArgument, StructuralEstablishmentRoute,
        StructuralFieldDeclaration, StructuralFieldType, StructuralOperationResult,
        StructuralRecordStorage, TerminalModule, Terminator, ValueDeclaration,
    };

    let carrier_id = StructuralTypeId::new(1).unwrap();
    let ref_id = StructuralTypeId::new(2).unwrap();
    let field_id = StructuralFieldId::new(1).unwrap();
    let field_name = TerminalIdentityIndex(10);
    let u32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let types = vec![
        ty(
            1,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: TerminalIdentityIndex(11),
                    inline_carrier: None,
                    id: field_id,
                    identity: field_name,
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Scalar(u32_ty),
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        ty(
            2,
            StructuralTypeShape::Reference {
                referent: carrier_id,
                access: StructuralAccess::MutableBorrow,
            },
        ),
    ];

    let mut routed = domain(carrier_id);
    routed.id = StructuralDomainId::new(1).unwrap();
    routed.semantic_domain = DomainSemanticId::new(1).unwrap();
    routed.predicate.as_mut().unwrap().proposition = Proposition::Truth;
    routed.establishment_routes = Some(vec![StructuralEstablishmentRoute::ExactMachine {
        declaration: NominalDeclarationIdentity::new(TerminalIdentityIndex(20)),
        machine_identity: TerminalIdentityIndex(21),
    }]);
    let domains = vec![routed.clone()];

    let block_id = BlockId::new(1).unwrap();
    let lender_place = PlaceId::new(2).unwrap();
    let weak_ref_place = PlaceId::new(3).unwrap();
    let callee_id = MachineId::new(2).unwrap();
    let callee_formal = PlaceId::new(4).unwrap();
    let field_store_op = OperationId::new(1).unwrap();
    let borrow_op = OperationId::new(2).unwrap();
    let call_op = OperationId::new(3).unwrap();

    let mut caller = machine();
    caller.structural_parameters = vec![StructuralParameterDeclaration {
        place: lender_place,
        position: 0,
        structural_type: carrier_id,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::MutableBorrow,
        qualifications: vec![routed.id].into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }];
    caller.structural_places = vec![
        StructuralPlaceDeclaration {
            id: lender_place,
            kind: StructuralPlaceKind::Parameter { position: 0 },
        },
        StructuralPlaceDeclaration {
            id: weak_ref_place,
            kind: StructuralPlaceKind::OperationResult {
                producer: borrow_op,
                structural_type: ref_id,
            },
        },
    ]
    .into();
    let scalar_val = ValueId::new(1).unwrap();
    caller.parameters = vec![ValueDeclaration {
        id: scalar_val,
        scalar_type: u32_ty,
        qualifications: ScalarQualificationSetId::default(),
        secrecy: Default::default(),
    }];
    caller.blocks = vec![Block {
        id: block_id,
        parameters: Default::default(),
        erased_scalar_formals: Vec::new().into(),
        erased_proof_formals: Vec::new().into(),
        structural_parameters: Default::default(),
        operations: vec![
            Operation::unsuspended(
                field_store_op,
                OperationResult::Unit,
                OperationKind::WriteOnlyPrimitiveStore {
                    destination: lender_place,
                    path: vec![StructuralPathSegment::Field(field_name)],
                    value: scalar_val,
                    range_obligation: None,
                },
            ),
            Operation::unsuspended(
                borrow_op,
                OperationResult::Structural(terminal_psi::SlabItem::new(
                    StructuralOperationResult {
                        place: weak_ref_place,
                        structural_type: ref_id,
                        multiplicity: StructuralMultiplicity::Affine,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    },
                )),
                OperationKind::EstablishReference {
                    source: StructuralArgument {
                        place: lender_place,
                        path: Vec::new().into(),
                        access: StructuralAccess::MutableBorrow,
                    },
                    storage: None,
                },
            ),
            Operation::unsuspended(
                call_op,
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: callee_id,
                    arguments: Vec::new().into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: vec![StructuralArgument {
                        place: weak_ref_place,
                        path: vec![StructuralPathSegment::Referent].into(),
                        access: StructuralAccess::MutableBorrow,
                    }]
                    .into(),
                    claim_transfers: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                    crash_continuations: Vec::new().into(),
                },
            ),
        ]
        .into(),
        terminator: Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
        assembly_exit: None,
    }]
    .into();

    let mut callee = machine();
    callee.id = callee_id;
    callee.structural_parameters = vec![StructuralParameterDeclaration {
        place: callee_formal,
        position: 0,
        structural_type: carrier_id,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::MutableBorrow,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }];
    callee.membership_ensures = vec![RuntimeDomainMembership::Structural {
        root: callee_formal,
        path: Vec::new(),
        version: ContentPlaceVersion::Current,
        domain: routed.id,
    }];

    let mut module = TerminalModule::for_entry(caller.id);
    module.types.structural_types = types;
    module.types.structural_domains = domains;
    module.machines = vec![caller, callee];

    // Positive: field write keeps the existing issued value, and the callee's
    // checked `membership_ensures` restores the routed domain at handback.
    let mut rows = DescriptorRowSource::new(&module);
    validate_routed_replacements(&mut rows).expect("field write and restored weakened loan pass");

    // Negative twin: without restoring `membership_ensures`, passing the
    // weakened `@mutable` reference to a non-issuer rejects at the call.
    module.machines[1].membership_ensures.clear();
    let mut rows = DescriptorRowSource::new(&module);
    let error = validate_routed_replacements(&mut rows).unwrap_err();
    assert_eq!(
        error.violation,
        Some(QualificationViolation::Operation {
            machine: module.machines[0].id,
            operation: call_op,
        })
    );
}

#[test]
fn indexed_membership_queries_agree_with_the_row_scan() {
    use StructuralPathSegment::{AllElements, FixedIndex, Referent};
    let domain = |raw| StructuralDomainId::new(raw).unwrap();
    let field = |raw| StructuralPathSegment::Field(TerminalIdentityIndex(raw));
    let paths: Vec<Vec<StructuralPathSegment>> = vec![
        vec![],
        vec![field(1)],
        vec![field(1), field(2)],
        vec![field(1), field(2), Referent],
        vec![field(1), field(3)],
        vec![field(2)],
        vec![AllElements],
        vec![AllElements, field(1)],
        vec![FixedIndex(3)],
        vec![FixedIndex(3), field(1)],
        vec![field(1), AllElements, field(2)],
        vec![field(1), FixedIndex(0), field(2)],
    ];
    let rows: Vec<_> = paths
        .iter()
        .rev()
        .enumerate()
        .flat_map(|(position, path)| {
            [9, 1 + position as u64 % 3].map(|raw| StructuralPathQualification {
                path: path.as_slice().into(),
                domain: domain(raw),
            })
        })
        .collect();
    let memberships = Memberships::of(&[domain(7), domain(4)], &rows);
    for path in paths.iter().chain([
        &vec![field(1), field(2), field(9)],
        &vec![field(0)],
        &vec![Referent],
        &vec![FixedIndex(8)],
        &vec![field(1), FixedIndex(8), field(2)],
    ]) {
        let (whole, projected) =
            StructuralPathQualification::select(&memberships.whole, &memberships.projected, path);
        assert_eq!(
            memberships.beneath(path),
            Memberships {
                whole: whole.clone(),
                projected
            },
            "{path:?}"
        );
        if !path.is_empty() {
            assert_eq!(memberships.whole_at(path), whole, "{path:?}");
        }
    }
}

#[test]
fn whole_referent_restoration_structural_qualifications_and_access_policy_twins() {
    use semantic_vocabulary::{
        BoundaryMachineId, ContentAlgebra, ContentAlgebraKind, ContentProjectionExpression,
        ContentProjectionIdentity, ContentProjectionScalar, ContractId, DomainSemanticId,
        IntegerSign, IntegerType,
    };
    use terminal_psi::{
        Block, BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind,
        BoundaryStructuralResultDeclaration, MachineContract, Operation, OperationKind,
        OperationResult, RegisterTargetApplicability, ResultQualificationEstablishment,
        StructuralAccess, StructuralArgument, StructuralContentProjection,
        StructuralDomainAccessPlan, StructuralDomainDeclaration, StructuralFieldDeclaration,
        StructuralFieldType, StructuralMultiplicity, StructuralOperationResult,
        StructuralParameterDeclaration, StructuralPathQualification, StructuralPathSegment,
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

    let d_proj = StructuralDomainId::new(1).unwrap();
    let d_add = StructuralDomainId::new(2).unwrap();
    let d_est = StructuralDomainId::new(3).unwrap();
    let d_content = StructuralDomainId::new(4).unwrap();
    let d_policy = StructuralDomainId::new(5).unwrap();
    let d_inherited = StructuralDomainId::new(6).unwrap();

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
        StructuralDomainAccessPlan {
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
        }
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
    let add_policy_row = StructuralPathQualification {
        path: Vec::new().into(),
        domain: d_policy,
    };
    let establishment = ResultQualificationEstablishment {
        domain: d_est,
        route: 0,
    };

    struct QualScenario<'case> {
        home_whole: &'case [StructuralDomainId],
        home_projected: &'case [StructuralPathQualification],
        home_additional: &'case [StructuralPathQualification],
        home_establishments: &'case [ResultQualificationEstablishment],
        replacement_whole: &'case [StructuralDomainId],
        replacement_projected: &'case [StructuralPathQualification],
        replacement_additional: &'case [StructuralPathQualification],
        replacement_establishments: &'case [ResultQualificationEstablishment],
        policy: StructuralDomainAccessPlan,
    }

    let build_module = |scenario: QualScenario<'_>| -> TerminalModule {
        let home_place = PlaceId::new(1).unwrap();
        let replacement_place = PlaceId::new(2).unwrap();
        let loan_place = PlaceId::new(3).unwrap();
        let extracted_place = PlaceId::new(4).unwrap();
        let return_place = PlaceId::new(5).unwrap();

        let home_boundary = BoundaryMachineId::new(1).unwrap();
        let repl_boundary = BoundaryMachineId::new(2).unwrap();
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

        let algebra = ContentAlgebra {
            kind: ContentAlgebraKind::Quantity,
            parameter: "Bytes".into(),
        };
        let expression =
            ContentProjectionExpression::Quantity(ContentProjectionScalar::Natural("1".into()));

        let use_boundary = !scenario.home_establishments.is_empty()
            || !scenario.replacement_establishments.is_empty();
        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        if !use_boundary {
            contract.parameter_order = vec![
                BoundaryParameterKind::Structural,
                BoundaryParameterKind::Structural,
            ];
            contract.structural_parameters = vec![
                StructuralParameterDeclaration {
                    place: home_place,
                    position: 0,
                    structural_type: outer_type,
                    multiplicity: StructuralMultiplicity::Affine,
                    access: StructuralAccess::Owned,
                    qualifications: scenario.home_whole.to_vec().into(),
                    projected_qualifications: scenario.home_projected.to_vec().into(),
                    additional_input_qualifications: scenario.home_additional.to_vec().into(),
                },
                StructuralParameterDeclaration {
                    place: replacement_place,
                    position: 1,
                    structural_type: outer_type,
                    multiplicity: StructuralMultiplicity::Affine,
                    access: StructuralAccess::Owned,
                    qualifications: scenario.replacement_whole.to_vec().into(),
                    projected_qualifications: scenario.replacement_projected.to_vec().into(),
                    additional_input_qualifications: scenario
                        .replacement_additional
                        .to_vec()
                        .into(),
                },
            ];
        }
        contract.result = TerminalMachineResult::Structural(StructuralResultDeclaration {
            place: return_place,
            structural_type: outer_type,
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: scenario.home_whole.to_vec().into(),
            projected_qualifications: scenario.home_projected.to_vec().into(),
            reference_sources: Vec::new().into(),
        });

        let mut entry_block = Block::plain(
            BlockId::new(1).unwrap(),
            Vec::new(),
            Terminator::ReturnStructural {
                edge: EdgeId::new(1).unwrap(),
                source: home_place,
                returned_claims: Vec::new(),
                cleanup_actions: Vec::new().into(),
            },
        );
        let mut operations = Vec::new();
        if use_boundary {
            operations.push(Operation::unsuspended(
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
                    boundary: home_boundary,
                    arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    completion_receipts: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                },
            ));
            operations.push(Operation::unsuspended(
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
                    boundary: repl_boundary,
                    arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    completion_receipts: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                },
            ));
        }
        operations.extend([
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
            Operation::unsuspended(
                move_op,
                OperationResult::Structural(
                    StructuralOperationResult {
                        place: extracted_place,
                        structural_type: outer_type,
                        multiplicity: StructuralMultiplicity::Affine,
                        qualifications: scenario.home_whole.to_vec().into(),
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
            ),
            Operation::unsuspended(
                store_op,
                OperationResult::Unit,
                OperationKind::StoreStructuralField {
                    destination: loan_place,
                    path: vec![StructuralPathSegment::Referent],
                    field: None,
                    value: StructuralArgument::whole(replacement_place, StructuralAccess::Owned),
                    disposition: StructuralStoreDisposition::Vacant,
                    streaming: false,
                },
            ),
            Operation::unsuspended(
                release_op,
                OperationResult::Unit,
                OperationKind::ReleaseReference {
                    source: loan_place,
                    path: Vec::new(),
                },
            ),
        ]);
        entry_block.operations = operations.into();

        let entry_machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(1).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: vec![
                StructuralPlaceDeclaration {
                    id: home_place,
                    kind: if use_boundary {
                        StructuralPlaceKind::OperationResult {
                            producer: produce_home_op,
                            structural_type: outer_type,
                        }
                    } else {
                        StructuralPlaceKind::Parameter { position: 0 }
                    },
                },
                StructuralPlaceDeclaration {
                    id: replacement_place,
                    kind: if use_boundary {
                        StructuralPlaceKind::OperationResult {
                            producer: produce_repl_op,
                            structural_type: outer_type,
                        }
                    } else {
                        StructuralPlaceKind::Parameter { position: 1 }
                    },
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
                        structural_type: outer_type,
                    },
                },
                StructuralPlaceDeclaration {
                    id: return_place,
                    kind: StructuralPlaceKind::Result,
                },
            ]
            .into(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: BlockId::new(1).unwrap(),
            blocks: vec![entry_block].into(),
            contract,
        };

        let make_boundary =
            |id: BoundaryMachineId,
             whole: Vec<StructuralDomainId>,
             projected: Vec<StructuralPathQualification>| {
                BoundaryMachineDeclaration {
                    id,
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
                    result: BoundaryMachineResult::Structural(
                        BoundaryStructuralResultDeclaration {
                            structural_type: outer_type,
                            multiplicity: StructuralMultiplicity::Affine,
                            qualifications: whole,
                            projected_qualifications: projected,
                        },
                    ),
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

        let mut module = TerminalModule::for_entry(entry_machine.id);
        module.identities = identity_table.clone();
        module.types.structural_types = vec![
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
        ];
        module.types.structural_domains = vec![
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
                access_policy: Some(scenario.policy),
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
        ];
        module.interfaces.boundary_machines = vec![
            make_boundary(
                home_boundary,
                scenario.home_whole.to_vec(),
                scenario.home_projected.to_vec(),
            ),
            make_boundary(
                repl_boundary,
                scenario.replacement_whole.to_vec(),
                scenario.replacement_projected.to_vec(),
            ),
        ];
        module.machines = vec![entry_machine];
        module
    };

    // Positive Twin A: projected, additional, content_projection, and permitted access_policy pass.
    let compliant_params = build_module(QualScenario {
        home_whole: &[d_content, d_policy],
        home_projected: std::slice::from_ref(&proj_row),
        home_additional: std::slice::from_ref(&add_row),
        home_establishments: &[],
        replacement_whole: &[d_content, d_policy],
        replacement_projected: std::slice::from_ref(&proj_row),
        replacement_additional: std::slice::from_ref(&add_row),
        replacement_establishments: &[],
        policy: make_policy(true, true, false, false),
    });
    validate(&compliant_params).expect("compliant parameter whole-referent restoration validates");
    validate_shape(&compliant_params)
        .expect("compliant parameter whole-referent restoration shape validates");

    // Positive Twin B: qualification_establishments via BoundaryCall (alongside projected, additional,
    // and content_projection) passes when replacement re-establishes them.
    let compliant_established = build_module(QualScenario {
        home_whole: &[d_content],
        home_projected: std::slice::from_ref(&proj_row),
        home_additional: std::slice::from_ref(&add_row),
        home_establishments: std::slice::from_ref(&establishment),
        replacement_whole: &[d_content],
        replacement_projected: std::slice::from_ref(&proj_row),
        replacement_additional: std::slice::from_ref(&add_row),
        replacement_establishments: std::slice::from_ref(&establishment),
        policy: make_policy(true, true, false, false),
    });
    validate(&compliant_established)
        .expect("compliant established whole-referent restoration validates");
    validate_shape(&compliant_established)
        .expect("compliant established whole-referent restoration shape validates");

    // Negative Twin 1: missing projected_qualification on replacement -> rejects.
    let missing_projected = build_module(QualScenario {
        home_whole: &[],
        home_projected: std::slice::from_ref(&proj_row),
        home_additional: &[],
        home_establishments: &[],
        replacement_whole: &[],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(true, true, false, false),
    });
    assert!(validate(&missing_projected).is_err());

    // Negative Twin 2: missing additional_input_qualification on replacement -> rejects at store_op.
    let missing_additional = build_module(QualScenario {
        home_whole: &[],
        home_projected: &[],
        home_additional: std::slice::from_ref(&add_row),
        home_establishments: &[],
        replacement_whole: &[],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(true, true, false, false),
    });
    let err_additional = validate(&missing_additional).unwrap_err();
    assert_eq!(
        err_additional.violation,
        Some(QualificationViolation::Operation {
            machine: MachineId::new(1).unwrap(),
            operation: OperationId::new(5).unwrap(),
        })
    );

    // Negative Twin 3: missing qualification_establishment on replacement -> rejects at store_op.
    let missing_established = build_module(QualScenario {
        home_whole: &[],
        home_projected: &[],
        home_additional: &[],
        home_establishments: std::slice::from_ref(&establishment),
        replacement_whole: &[],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(true, true, false, false),
    });
    let err_established = validate(&missing_established).unwrap_err();
    assert_eq!(
        err_established.violation,
        Some(QualificationViolation::Operation {
            machine: MachineId::new(1).unwrap(),
            operation: OperationId::new(5).unwrap(),
        })
    );

    // Negative Twin 4: missing content_projection on replacement -> rejects.
    let missing_content = build_module(QualScenario {
        home_whole: &[d_content],
        home_projected: &[],
        home_additional: &[],
        home_establishments: &[],
        replacement_whole: &[],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(true, true, false, false),
    });
    assert!(validate(&missing_content).is_err());

    // Negative Twin 5: access_policy forbidding take -> operation_permissions rejects at move_op (no intact_transfer bypass).
    let forbid_take = build_module(QualScenario {
        home_whole: &[d_policy],
        home_projected: &[],
        home_additional: &[],
        home_establishments: &[],
        replacement_whole: &[d_policy],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(false, true, false, false),
    });
    let err_take = validate(&forbid_take).unwrap_err();
    assert_eq!(
        err_take.violation,
        Some(QualificationViolation::Operation {
            machine: MachineId::new(1).unwrap(),
            operation: OperationId::new(4).unwrap(),
        })
    );

    // Negative Twin 6: access_policy forbidding write -> operation_permissions rejects at store_op.
    let forbid_write = build_module(QualScenario {
        home_whole: &[d_policy],
        home_projected: &[],
        home_additional: &[],
        home_establishments: &[],
        replacement_whole: &[d_policy],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(true, false, false, false),
    });
    let err_write = validate(&forbid_write).unwrap_err();
    assert_eq!(
        err_write.violation,
        Some(QualificationViolation::Operation {
            machine: MachineId::new(1).unwrap(),
            operation: OperationId::new(5).unwrap(),
        })
    );

    // Negative Twin 7: forbidding access_policy attached via additional_input_qualifications -> still enforced!
    let forbid_additional_policy = build_module(QualScenario {
        home_whole: &[],
        home_projected: &[],
        home_additional: std::slice::from_ref(&add_policy_row),
        home_establishments: &[],
        replacement_whole: &[],
        replacement_projected: &[],
        replacement_additional: std::slice::from_ref(&add_policy_row),
        replacement_establishments: &[],
        policy: make_policy(true, true, true, false),
    });
    let err_additional_policy = validate(&forbid_additional_policy).unwrap_err();
    assert_eq!(
        err_additional_policy.violation,
        Some(QualificationViolation::Operation {
            machine: MachineId::new(1).unwrap(),
            operation: OperationId::new(4).unwrap(),
        })
    );

    // Negative Twin 8: forbidding access_policy inherited through required_domain_closure -> still enforced!
    let forbid_inherited = build_module(QualScenario {
        home_whole: &[d_inherited],
        home_projected: &[],
        home_additional: &[],
        home_establishments: &[],
        replacement_whole: &[d_inherited],
        replacement_projected: &[],
        replacement_additional: &[],
        replacement_establishments: &[],
        policy: make_policy(false, true, false, false),
    });
    let err_inherited = validate(&forbid_inherited).unwrap_err();
    assert_eq!(
        err_inherited.violation,
        Some(QualificationViolation::Operation {
            machine: MachineId::new(1).unwrap(),
            operation: OperationId::new(4).unwrap(),
        })
    );
}
