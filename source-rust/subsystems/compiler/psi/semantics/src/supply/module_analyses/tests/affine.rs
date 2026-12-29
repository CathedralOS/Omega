// Affine-walk equivalence tests for `module_analyses`, checking that
// `ModuleAnalyses::affine` matches `MachineAffine::new` while sharing rows,
// summaries, and type-permission checks across threads.

use super::{ROOT, SELECTING, call, id, machine};
use crate::module_analyses::{DescriptorRows, ModuleAnalyses, kind_index};
use crate::plain_affine::{Error, MachineAffine};
use semantic_vocabulary::{PlaceId, StructuralFieldId, StructuralPlaceKind, StructuralTypeId};
use terminal_psi::{
    BindingRelevance, BoundaryParameterKind, StructuralAccess, StructuralFieldDeclaration,
    StructuralFieldType, StructuralMultiplicity, StructuralParameterDeclaration,
    StructuralPlaceDeclaration, StructuralRecordStorage, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalIdentityIndex, TerminalModule,
};

use crate::descriptors::descriptor_results::DescriptorSlotKind;

const REALIZATION: u64 = 3;
const RECORD: u64 = 1;
const REFERENCE: u64 = 2;
const COPYABLE_PARENT: u64 = 3;

fn declared_type(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id: StructuralTypeId::new(raw).unwrap(),
        identity: TerminalIdentityIndex(raw as u32),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Affine,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        quotient_carrier: None,
        scalar_restriction: None,
        requires: Vec::new(),
        shape,
    }
}

fn record(raw: u64, fields: Vec<StructuralFieldDeclaration>) -> StructuralTypeDeclaration {
    declared_type(
        raw,
        StructuralTypeShape::Record {
            fields,
            storage: StructuralRecordStorage::Packed,
        },
    )
}

/// Machines are declared in identity order, as affine walks require. The
/// root borrows a reference to an empty record and calls machine 2.
fn affine_module() -> TerminalModule {
    let mut module = TerminalModule::for_entry(id(ROOT));
    let mut reference = declared_type(
        REFERENCE,
        StructuralTypeShape::Reference {
            referent: StructuralTypeId::new(RECORD).unwrap(),
            access: StructuralAccess::SharedBorrow,
        },
    );
    reference.multiplicity = StructuralMultiplicity::Unrestricted;
    module.types.structural_types = vec![record(RECORD, Vec::new()), reference];
    let mut root = machine(ROOT, vec![call(1, SELECTING)]);
    let place = PlaceId::new(1).unwrap();
    root.contract.structural_parameters = vec![StructuralParameterDeclaration {
        place,
        position: 0,
        structural_type: StructuralTypeId::new(REFERENCE).unwrap(),
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::SharedBorrow,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }];
    root.contract.parameter_order = vec![BoundaryParameterKind::Structural];
    root.structural_places = vec![StructuralPlaceDeclaration {
        id: place,
        kind: StructuralPlaceKind::Parameter { position: 0 },
    }]
    .into();
    module.machines = vec![
        root,
        machine(SELECTING, Vec::new()),
        machine(REALIZATION, Vec::new()),
    ];
    module
}

/// Adds a copyable record whose field holds the affine record, a permission
/// that would erase the field's ownership obligation.
fn with_invalid_type_permissions(mut module: TerminalModule) -> TerminalModule {
    let mut parent = record(
        COPYABLE_PARENT,
        vec![StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(StructuralTypeId::new(RECORD).unwrap()),
            storage: None,
            inline_carrier: None,
        }],
    );
    parent.multiplicity = StructuralMultiplicity::Unrestricted;
    module.types.structural_types.push(parent);
    module
}

/// Every answer of the walks, printed so plans and refusals compare whole.
fn answers(walks: &MachineAffine<'_>) -> [String; 4] {
    [
        format!("{:?}", walks.plan()),
        format!("{:?}", walks.verify()),
        format!("{:?}", walks.plan_claims()),
        format!("{:?}", walks.verify_claims()),
    ]
}

fn alone(module: &TerminalModule, machine: u64) -> [String; 4] {
    answers(&MachineAffine::new(module, id(machine)).unwrap())
}

/// Whether the bundle has adapted `machine`'s shared borrowed-storage row.
fn shares_row(analyses: &ModuleAnalyses<'_>, machine: u64) -> bool {
    analyses.rows[kind_index(DescriptorSlotKind::BorrowedStorage)]
        .get()
        .zip(analyses.machine_slots.slot(id(machine)))
        .is_some_and(|(family, slot)| family.adapted(slot).is_some())
}

#[test]
fn bundle_walks_without_a_dynamic_call_read_the_shared_rows_and_answer_as_a_walk_alone() {
    let module = affine_module();
    let analyses = ModuleAnalyses::new(&module).unwrap();
    let walks = analyses.affine(id(ROOT)).unwrap();
    let expected = alone(&module, ROOT);
    assert_eq!(answers(&walks), expected);
    // The walk needed the closure, and it is the bundle's shared one.
    let plan = walks.plan().unwrap();
    assert_eq!(plan.graphed_machines, [id(SELECTING)]);
    assert!(shares_row(&analyses, ROOT) && shares_row(&analyses, SELECTING));
    assert!(!shares_row(&analyses, REALIZATION));
    assert!(matches!(
        analyses.descriptor_closure(DescriptorSlotKind::BorrowedStorage, [id(ROOT)]),
        Ok(DescriptorRows::Shared { .. })
    ));
    // The walk published its callee's summary, and a second walk over the
    // same bundle takes it and gives the same answers.
    assert!(analyses.holds_summary(id(SELECTING)));
    assert_eq!(answers(&analyses.affine(id(ROOT)).unwrap()), expected);
    for machine in [SELECTING, REALIZATION] {
        assert_eq!(
            answers(&analyses.affine(id(machine)).unwrap()),
            alone(&module, machine)
        );
    }
}

#[test]
fn a_failed_root_after_eviction_overrides_its_cached_callees() {
    let mut module = affine_module();
    let kind = DescriptorSlotKind::BorrowedStorage;
    let mut analyses = ModuleAnalyses::new(&module).unwrap();
    analyses.descriptor_closure(kind, [id(ROOT)]).unwrap();
    analyses.evict_descriptor_rows();
    let reusable = analyses.into_reusable();

    // The callee now requires a structural argument that its caller omits.
    // Re-adapting the caller must report the same failure as a fresh walk.
    module.machines[1].contract = module.machines[0].contract.clone();
    module.machines[1].structural_places = module.machines[0].structural_places.clone();
    let fresh = ModuleAnalyses::new(&module).unwrap();
    let error = fresh.descriptor_closure(kind, [id(ROOT)]).err();
    assert!(error.is_some());
    let updated = ModuleAnalyses::from_reusable(&module, reusable, &[1]).unwrap();
    assert_eq!(updated.descriptor_closure(kind, [id(ROOT)]).err(), error);
}

#[test]
fn a_machine_outside_the_catalog_is_refused_as_a_walk_alone_refuses_it() {
    let module = affine_module();
    let analyses = ModuleAnalyses::new(&module).unwrap();
    let refused = |walks: Result<MachineAffine<'_>, Error>| format!("{:?}", walks.err());
    assert_eq!(
        refused(analyses.affine(id(9))),
        refused(MachineAffine::new(&module, id(9)))
    );
    assert!(analyses.affine(id(9)).is_err());
}

#[test]
fn type_permissions_are_checked_on_the_first_walk_and_refused_as_a_walk_alone_refuses_them() {
    let module = with_invalid_type_permissions(affine_module());
    let analyses = ModuleAnalyses::new(&module).unwrap();
    // Building the bundle checks no type.
    assert!(analyses.type_permissions.get().is_none());
    let expected = alone(&module, ROOT);
    assert!(
        expected
            .iter()
            .all(|answer| answer.contains("parent type permissions erase")),
        "{expected:?}"
    );
    assert_eq!(answers(&analyses.affine(id(ROOT)).unwrap()), expected);
    assert!(matches!(
        analyses.type_permissions.get(),
        Some(Err(Error::Malformed { .. }))
    ));
    // The answer stays with the bundle for every later walk.
    assert_eq!(
        answers(&analyses.affine(id(SELECTING)).unwrap()),
        alone(&module, SELECTING)
    );

    let valid = affine_module();
    let analyses = ModuleAnalyses::new(&valid).unwrap();
    analyses.affine(id(ROOT)).unwrap().plan().unwrap();
    assert!(matches!(analyses.type_permissions.get(), Some(Ok(()))));
}

#[test]
fn bundle_walks_can_run_on_several_threads() {
    let module = affine_module();
    let analyses = ModuleAnalyses::new(&module).unwrap();
    let expected = alone(&module, ROOT);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            let (analyses, expected) = (&analyses, &expected);
            scope.spawn(move || {
                assert_eq!(&answers(&analyses.affine(id(ROOT)).unwrap()), expected);
            });
        }
    });
}

#[test]
fn content_claim_checks_through_a_bundle_answer_as_a_walk_alone() {
    use crate::content_transformations::forwarding::validate_claims;
    let module = affine_module();
    let analyses = ModuleAnalyses::new(&module).unwrap();
    // A bundle over an equal copy is not this module's bundle, so the
    // check walks alone rather than reading another module's rows.
    let copy = affine_module();
    let other = ModuleAnalyses::new(&copy).unwrap();
    for machine in &module.machines {
        let alone = validate_claims(&module, None, machine);
        assert_eq!(validate_claims(&module, Some(&analyses), machine), alone);
        assert_eq!(validate_claims(&module, Some(&other), machine), alone);
    }
    assert!(
        other.rows[kind_index(DescriptorSlotKind::BorrowedStorage)]
            .get()
            .is_none()
    );
    assert!(shares_row(&analyses, ROOT));
}

#[test]
fn shared_claim_catalogue_matches_standalone_across_reusable_and_rejects_duplicates() {
    let module = affine_module();
    let analyses = ModuleAnalyses::new(&module).unwrap();
    let expected = alone(&module, ROOT);
    assert_eq!(answers(&analyses.affine(id(ROOT)).unwrap()), expected);
    assert!(analyses.claim_catalogue.get().is_some());

    // Surviving into_reusable / from_reusable keeps identical claim verification answers.
    let reusable = analyses.into_reusable();
    let rebound = ModuleAnalyses::from_reusable(&module, reusable, &[]).unwrap();
    assert!(rebound.claim_catalogue.get().is_some());
    assert_eq!(answers(&rebound.affine(id(ROOT)).unwrap()), expected);

    // Negative twin: duplicate structural type declarations fail closed through the shared catalogue.
    let mut malformed = affine_module();
    let duplicate = malformed.types.structural_types[0].clone();
    malformed.types.structural_types.push(duplicate);
    let malformed_analyses = ModuleAnalyses::new(&malformed).unwrap();
    let standalone_result = MachineAffine::new(&malformed, id(ROOT))
        .unwrap()
        .verify_claims();
    let shared_result = malformed_analyses.affine(id(ROOT)).unwrap().verify_claims();
    let Err(standalone_error) = standalone_result else {
        panic!("duplicate structural type must fail");
    };
    let Err(shared_error) = shared_result else {
        panic!("shared catalogue must reject duplicate structural type");
    };
    assert_eq!(format!("{shared_error:?}"), format!("{standalone_error:?}"));
}

fn assert_tile_parity(module: &TerminalModule, eligible: bool) {
    let mut analyses = ModuleAnalyses::new(module).unwrap();
    analyses.prepare_tiles(true);
    assert_eq!(analyses.tile_summary(0).is_some(), eligible);
    for kind in super::KINDS {
        let expected =
            crate::descriptor_results::terminal_graph_closure(module, [id(ROOT)], kind, &[])
                .map(|rows| super::shapes(&rows));
        let actual = analyses
            .descriptor_closure(kind, [id(ROOT)])
            .map(|rows| super::shapes(rows.iter()));
        assert_eq!(actual, expected, "{kind:?}");
    }
    assert_eq!(
        answers(&analyses.affine(id(ROOT)).unwrap()),
        alone(module, ROOT)
    );
}

#[test]
fn tile_matches_full_descriptor_and_affine_walk_at_place_limit_and_overflow() {
    for count in [1, 64, 65] {
        let mut module = affine_module();
        let root = &mut module.machines[0];
        let parameter = root.structural_parameters[0].clone();
        root.contract.structural_parameters = (0..count)
            .map(|position| StructuralParameterDeclaration {
                position,
                place: PlaceId::new(u64::from(position) + 1).unwrap(),
                ..parameter.clone()
            })
            .collect();
        root.contract.parameter_order = vec![BoundaryParameterKind::Structural; count as usize];
        root.structural_places = root
            .structural_parameters
            .iter()
            .map(|parameter| StructuralPlaceDeclaration {
                id: parameter.place,
                kind: StructuralPlaceKind::Parameter {
                    position: parameter.position,
                },
            })
            .collect::<Vec<_>>()
            .into();
        assert_tile_parity(&module, count <= 64);
    }
}

#[test]
fn tile_matches_full_descriptor_and_affine_walk_at_block_limit_and_overflow() {
    for count in [64, 65] {
        let mut module = affine_module();
        let root = &mut module.machines[0];
        root.blocks = (1..=count)
            .map(|raw| {
                terminal_psi::Block::plain(
                    semantic_vocabulary::BlockId::new(raw).unwrap(),
                    Vec::new(),
                    terminal_psi::Terminator::ReturnUnit {
                        edge: semantic_vocabulary::EdgeId::new(raw).unwrap(),
                        cleanup_actions: Default::default(),
                    },
                )
            })
            .collect::<Vec<_>>()
            .into();
        assert_tile_parity(&module, count <= 64);
    }
}

#[test]
fn recursive_and_dynamic_calls_use_general_machine_plan() {
    let mut module = affine_module();
    module.machines[1] = machine(SELECTING, vec![call(1, ROOT)]);
    assert_tile_parity(&module, false);
    let dynamic = terminal_psi::Operation::unsuspended(
        semantic_vocabulary::OperationId::new(1).unwrap(),
        terminal_psi::OperationResult::Unit,
        terminal_psi::OperationKind::CallMachine {
            callee: semantic_vocabulary::ValueId::new(1).unwrap(),
            contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
            arguments: Default::default(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            structural_arguments: Default::default(),
            claim_transfers: Default::default(),
            requirement_obligations: Default::default(),
            crash_continuations: Default::default(),
        },
    );
    module.machines[0] = machine(ROOT, vec![dynamic]);
    assert_tile_parity(&module, false);
}

#[test]
fn local_edits_discard_only_the_edited_tile() {
    let mut module = affine_module();
    let mut analyses = ModuleAnalyses::new(&module).unwrap();
    analyses.prepare_tiles(false);
    assert!(analyses.tile_summary(0).is_some());
    let reusable = analyses.into_reusable();
    module.machines[0] = machine(ROOT, Vec::new());
    let rebound = ModuleAnalyses::from_reusable_split(&module, reusable, &[0], &[]).unwrap();
    assert!(rebound.tile_summary(0).is_none());
    assert!(rebound.tile_summary(1).is_some());
    assert_eq!(
        answers(&rebound.affine(id(ROOT)).unwrap()),
        alone(&module, ROOT)
    );
}
