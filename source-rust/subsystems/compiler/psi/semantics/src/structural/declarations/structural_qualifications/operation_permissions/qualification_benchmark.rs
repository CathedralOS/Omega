//! Run qualification_benchmark alone with --nocapture --test-threads=1.
//! Test-only counters include the workers in the current process.
use super::super::default_requirement_tests::{machine, types};
use super::*;
use semantic_vocabulary::{ContractId, DomainSemanticId, ScalarDomainId, StructuralPlaceKind};
use std::sync::atomic::{AtomicUsize, Ordering};
use terminal_psi::{
    ArrayExtent, Block, BoundaryParameterKind, ScalarDomainDeclaration, StructuralAccess,
    StructuralDomainAccessPlan, StructuralMultiplicity, StructuralPlaceDeclaration,
    StructuralResultDeclaration, TerminalIdentityIndex, TerminalMachineResult,
};

pub(in super::super) static PREPARATIONS: AtomicUsize = AtomicUsize::new(0);
pub(in super::super) static DECLARATION_NS: AtomicUsize = AtomicUsize::new(0);
pub(super) static VISITS: AtomicUsize = AtomicUsize::new(0);

pub(in super::super) fn record_preparation() {
    PREPARATIONS.fetch_add(1, Ordering::Relaxed);
}

pub(super) fn record_visits(count: usize) {
    VISITS.fetch_add(count, Ordering::Relaxed);
}

pub(super) fn scalar_policy() -> StructuralDomainAccessPlan {
    let atom = schema_reflection::BuiltinTypeAtom::Bool;
    let root_node = schema_reflection::SchemaNodeHandle::from_index(1);
    let schema = schema_reflection::SemanticSchemaGraph::from_nodes(
        vec![
            schema_reflection::SchemaNode::Invalid,
            schema_reflection::SchemaNode::Declaration(schema_reflection::DeclarationDescription {
                owner_identity: application_identity::type_identity::compiler_type_name(
                    &atom.identity(),
                )
                .into(),
                identity_is_hermetic: true,
                name: atom.symbol_name().as_ref().into(),
                shape: schema_reflection::SchemaShape::Primitive(atom),
                supply: "".into(),
                multiplicity: "Copy".into(),
                type_parameters: Vec::new(),
                lifetime_parameters: Vec::new(),
                parameter_references: Vec::new(),
                application_identity: Some(
                    application_identity::type_identity::compiler_type_identity(&atom.identity())
                        .into(),
                ),
                members: Vec::new(),
                retired_identities: Vec::new(),
            }),
        ],
        root_node,
        schema_reflection::SchemaQueryAuthority::ForeignScope {
            requester_identity: "pkg::Flag".into(),
        },
        Vec::new(),
    )
    .unwrap();
    StructuralDomainAccessPlan {
        schema,
        issuance: None,
        readers: vec![((root_node, Some(Vec::new())), Vec::new())],
        writers: Vec::new(),
        consumers: Vec::new(),
        auto_cleanup: None,
        observations: Vec::new(),
        reach: Default::default(),
    }
}

// Generic bodies with distinct array applications sharing an inner type.
// Every 64th body returns an owned proved-empty value on a no-normal path.
fn fixture(count: u64, depth: u64) -> TerminalModule {
    let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
    module
        .types
        .scalar_qualifications
        .domains
        .push(ScalarDomainDeclaration {
            id: ScalarDomainId::new(1).unwrap(),
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            carrier: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            predicate: None,
            establishment_routes: None,
            required_memberships: None,
            access_policy: Some(scalar_policy()),
        });
    let mut catalog = types(1);
    let empty = catalog[1].id;
    catalog[1].requires.push(Proposition::Falsehood);
    let mut inner = catalog[0].id;
    for offset in 1..=depth + count {
        let mut wrapper = catalog[0].clone();
        wrapper.id = StructuralTypeId::new(offset + 2).unwrap();
        wrapper.shape = StructuralTypeShape::FixedArray {
            element: inner,
            length: ArrayExtent::Literal(offset.saturating_sub(depth).max(1)),
        };
        let outer = wrapper.id;
        catalog.push(wrapper);
        if offset <= depth {
            inner = outer;
            continue;
        }
        let identity = offset - depth;
        let mut body = machine();
        body.id = MachineId::new(identity).unwrap();
        body.contract.id = ContractId::new(identity).unwrap();
        body.contract
            .parameter_order
            .push(BoundaryParameterKind::Structural);
        let parameter = &mut body.contract.structural_parameters[0];
        parameter.access = StructuralAccess::Owned;
        parameter.structural_type = if identity.is_multiple_of(64) {
            empty
        } else {
            outer
        };
        let source = parameter.place;
        let place = PlaceId::new(3).unwrap();
        body.structural_places.push(StructuralPlaceDeclaration {
            id: place,
            kind: StructuralPlaceKind::Result,
        });
        body.contract.result = TerminalMachineResult::Structural(StructuralResultDeclaration {
            place,
            structural_type: outer,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            reference_sources: Vec::new().into(),
        });
        body.blocks.push(Block::plain(
            body.entry,
            Vec::new(),
            Terminator::ReturnStructural {
                source,
                edge: EdgeId::new(1).unwrap(),
                returned_claims: Vec::new(),
                cleanup_actions: Vec::new().into(),
            },
        ));
        module.machines.push(body);
    }
    module.types.structural_types = catalog;
    module
}

fn validate(module: &TerminalModule) -> Result<(), Vec<StructuralQualificationError>> {
    let memberships = crate::membership_facts::BodyMemberships::new(module, Default::default());
    validate_generic_shape(GenericShapeValidationRequest::new(&memberships))
}

#[test]
fn ordered_refusals() {
    let mut module = fixture(128, 4);
    validate(&module).unwrap();
    let empty = module.types.structural_types[1].id;
    let mut domain = super::super::default_requirement_tests::domain(empty);
    domain.predicate = None;
    for index in [63, 127] {
        module.machines[index].contract.structural_parameters[0]
            .qualifications
            .push(domain.id);
    }
    module.types.structural_domains.push(domain);
    // Only an owned, proved-empty source can skip the result domain check.
    validate(&module).unwrap();
    let mut expected = Vec::new();
    for index in [63, 127] {
        let body = &mut module.machines[index];
        body.contract.structural_parameters[0].access = StructuralAccess::SharedBorrow;
        expected.push(StructuralQualificationError {
            machine: Some(body.id),
            violation: None,
            detail: "a structural return does not deliver its result's exact domains",
        });
    }
    assert_eq!(validate(&module), Err(expected.clone()));
    for index in [63, 127] {
        module.machines[index].contract.structural_parameters[0].access = StructuralAccess::Owned;
    }
    module.types.structural_types[1].requires.clear();
    assert_eq!(validate(&module), Err(expected));
}

#[test]
fn malformed_inventories_preserve_permission_error_order() {
    let mut module = fixture(4, 1);
    module.machines[0].blocks.clear();
    let mut expected = Vec::new();
    for index in [0, 2, 3] {
        let body = &mut module.machines[index];
        let parameter = body.contract.structural_parameters[0].clone();
        body.contract.structural_parameters.push(parameter);
        expected.push(StructuralQualificationError {
            machine: Some(body.id),
            violation: None,
            detail: "a structural place declares its memberships twice",
        });
    }
    // Each body reports its own transfer error. Permission discovery then
    // stops at the first malformed body with executable blocks.
    expected.push(expected[1].clone());
    assert_eq!(validate(&module), Err(expected.clone()));
}

#[test]
fn qualify_shared_types() {
    {
        let workers = 1usize;
        let mut samples = Vec::new();
        for _ in 0..5 {
            let module = fixture(18_089, 128);
            let elapsed = {
                VISITS.store(0, Ordering::Relaxed);
                PREPARATIONS.store(0, Ordering::Relaxed);
                let start = std::time::Instant::now();
                validate(&module).unwrap();
                let elapsed = start.elapsed();
                eprintln!(
                    "workers={workers} ms={:.3} visits={} preparations={} declarations_ms={:.3}",
                    elapsed.as_secs_f64() * 1000.0,
                    VISITS.load(Ordering::Relaxed),
                    PREPARATIONS.load(Ordering::Relaxed),
                    DECLARATION_NS.load(Ordering::Relaxed) as f64 / 1e6
                );
                elapsed.as_secs_f64() * 1000.0
            };
            samples.push(elapsed);
        }
        samples.sort_by(f64::total_cmp);
        eprintln!(
            "workers={workers} ms min={:.3} avg={:.3} max={:.3}",
            samples[0],
            samples.iter().sum::<f64>() / samples.len() as f64,
            samples.last().unwrap()
        );
    }
}

#[test]
fn multi_wave_operation_permissions_agree_between_owned_and_shared_and_refuse_unauthorized() {
    use semantic_vocabulary::{QualifiedScalarType, ScalarQualificationSetId};
    use terminal_psi::{ScalarPrimitiveQualification, ScalarQualificationSet};

    // 270 machines exceed PERMISSION_WAVE_MACHINES (256) in closure extraction.
    let mut module = fixture(270, 1);
    let governed_domain = ScalarDomainId::new(1).unwrap();
    let governed_set = ScalarQualificationSetId::new(1);
    module
        .types
        .scalar_qualifications
        .sets
        .push(ScalarQualificationSet {
            id: governed_set,
            domains: vec![governed_domain],
        });
    let governed_scalar = module.types.structural_types[0].id;
    module
        .types
        .scalar_qualifications
        .primitives
        .push(ScalarPrimitiveQualification {
            structural_type: governed_scalar,
            value_type: QualifiedScalarType {
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                qualifications: governed_set,
                secrecy: Default::default(),
            },
        });

    // Positive twin: all 270 machines carry the governed scalar parameter through
    // the unified wave cursor without reading or writing it.
    for body in &mut module.machines {
        body.contract.result = TerminalMachineResult::Unit;
        let param_places: Vec<_> = body
            .structural_places
            .iter()
            .filter(|place| !matches!(place.kind, StructuralPlaceKind::Result))
            .cloned()
            .collect();
        body.structural_places = param_places.into();
        body.blocks[0].terminator = Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        };
    }

    let analyses = crate::ModuleAnalyses::new(&module).unwrap();
    assert_eq!(
        crate::structural_qualifications::validate(&module),
        Ok(()),
        "owned evicting wave cursor must accept authorized multi-wave module"
    );
    assert_eq!(
        crate::structural_qualifications::validate_in(&analyses),
        Ok(()),
        "shared cursor must match owned evicting wave cursor"
    );

    // Negative twin: wave-2 machine #1 performs an unauthorized PrimitiveScalarRead
    // on the governed scalar leaf (scalar_policy denies readers).
    let wave_two_index = 0usize;
    let read_op = semantic_vocabulary::OperationId::new(1).unwrap();
    let source_place = module.machines[wave_two_index]
        .contract
        .structural_parameters[0]
        .place;
    let expected_machine = module.machines[wave_two_index].id;
    module.machines[wave_two_index].blocks[0].operations =
        vec![terminal_psi::Operation::unsuspended(
            read_op,
            terminal_psi::OperationResult::Scalar(terminal_psi::ValueDeclaration {
                id: semantic_vocabulary::ValueId::new(1).unwrap(),
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                qualifications: ScalarQualificationSetId::ZERO,
                secrecy: Default::default(),
            }),
            terminal_psi::OperationKind::PrimitiveScalarRead {
                source: source_place,
                path: vec![
                    terminal_psi::StructuralPathSegment::FixedIndex(0),
                    terminal_psi::StructuralPathSegment::FixedIndex(0),
                ],
            },
        )]
        .into();

    let owned_err = crate::structural_qualifications::validate(&module)
        .expect_err("owned evicting wave cursor must reject unauthorized wave-2 read");
    let analyses_bad = crate::ModuleAnalyses::new(&module).unwrap();
    let shared_err = crate::structural_qualifications::validate_in(&analyses_bad)
        .expect_err("shared cursor must reject unauthorized wave-2 read");
    assert_eq!(owned_err, shared_err);
    assert_eq!(owned_err.machine, Some(expected_machine));
    assert_eq!(
        owned_err.violation,
        Some(
            crate::structural_qualifications::QualificationViolation::Operation {
                machine: expected_machine,
                operation: read_op,
            }
        )
    );
}
