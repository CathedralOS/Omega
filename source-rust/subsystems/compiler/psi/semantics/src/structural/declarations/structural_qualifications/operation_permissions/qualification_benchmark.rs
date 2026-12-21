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

pub(super) fn scalar_policy() -> StructuralDomainAccessPlan {
    let atom = schema_reflection::BuiltinTypeAtom::Bool;
    let root_node = schema_reflection::SchemaNodeHandle::from_index(1);
    let schema = schema_reflection::SemanticSchemaGraph::from_nodes(
        vec![
            schema_reflection::SchemaNode::Invalid,
            schema_reflection::SchemaNode::Declaration(schema_reflection::DeclarationDescription {
                owner_identity: application_identity::type_identity::compiler_type_name(
                    &atom.identity(),
                ),
                identity_is_hermetic: true,
                name: atom.symbol_name().into_owned(),
                shape: schema_reflection::SchemaShape::Primitive(atom),
                supply: String::new(),
                multiplicity: "Copy".into(),
                type_parameters: Vec::new(),
                lifetime_parameters: Vec::new(),
                parameter_references: Vec::new(),
                application_identity: Some(
                    application_identity::type_identity::compiler_type_identity(&atom.identity()),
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
            carrier: ScalarType::Boolean,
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
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            reference_sources: Vec::new(),
        });
        body.blocks.push(Block::plain(
            body.entry,
            Vec::new(),
            Terminator::ReturnStructural {
                source,
                edge: EdgeId::new(1).unwrap(),
                returned_claims: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        ));
        module.machines.push(body);
    }
    module.types.structural_types = catalog;
    module
}

fn validate(module: &TerminalModule) -> Result<(), Vec<StructuralQualificationError>> {
    let memberships = crate::membership_facts::BodyMemberships::new(module, Default::default());
    validate_generic_shape_with_memberships_all(&memberships, &[], &[], &[], &[])
}

#[test]
fn ordered_refusals() {
    let mut module = fixture(128, 4);
    for workers in [1, 16] {
        let budget = worker_budget::ExecutionBudget::with_workers(workers).unwrap();
        budget.run(|| validate(&module)).unwrap();
    }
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
    for workers in [1, 16] {
        let budget = worker_budget::ExecutionBudget::with_workers(workers).unwrap();
        assert_eq!(budget.run(|| validate(&module)), Err(expected.clone()));
    }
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
    for workers in [1, 16] {
        let budget = worker_budget::ExecutionBudget::with_workers(workers).unwrap();
        assert_eq!(budget.run(|| validate(&module)), Err(expected.clone()));
    }
}

#[test]
fn qualify_shared_types() {
    for workers in [1, 16] {
        let budget = worker_budget::ExecutionBudget::with_workers(workers).unwrap();
        let mut samples = Vec::new();
        for _ in 0..5 {
            let module = fixture(18_089, 128);
            let elapsed = budget.run(|| {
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
            });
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
