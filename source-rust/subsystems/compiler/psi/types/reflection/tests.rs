// Unit tests for SemanticSchemaGraph validation, revision binding, and runtime-image round-trips.

use super::*;
use numerics::integer_carrier::FixedInteger;
use symbols::BuiltinTypeAtom;

fn declaration(atom: BuiltinTypeAtom) -> DeclarationDescription {
    let identity = application_identity::type_identity::compiler_type_name(&atom.identity());
    DeclarationDescription {
        owner_identity: identity.into(),
        identity_is_hermetic: true,
        name: atom.symbol_name().as_ref().into(),
        shape: SchemaShape::Primitive(atom),
        supply: "".into(),
        multiplicity: "Copy".into(),
        type_parameters: Vec::new(),
        lifetime_parameters: Vec::new(),
        application_identity: Some(
            application_identity::type_identity::compiler_type_identity(&atom.identity()).into(),
        ),
        parameter_references: Vec::new(),
        members: Vec::new(),
        retired_identities: Vec::new(),
    }
}

fn graph(declaration: DeclarationDescription) -> Result<SemanticSchemaGraph, String> {
    SemanticSchemaGraph::from_nodes(
        vec![SchemaNode::Invalid, SchemaNode::Declaration(declaration)],
        SchemaNodeHandle::from_index(1),
        SchemaQueryAuthority::ForeignScope {
            requester_identity: "schema-test".into(),
        },
        Vec::new(),
    )
}

#[test]
fn schema_images_bind_the_owning_source_revision_and_read_older_graphs() {
    let original = graph(declaration(BuiltinTypeAtom::U8)).unwrap();
    let old_image = original.runtime_image();
    assert!(
        SemanticSchemaGraph::from_runtime_image(&old_image)
            .unwrap()
            .source_revision()
            .is_empty()
    );
    let bound = SemanticSchemaGraph::from_nodes(
        original.nodes().to_vec(),
        original.root(),
        original.authority().clone(),
        b"source revision".to_vec(),
    )
    .unwrap();
    assert_ne!(original.revision(), bound.revision());
    let mut image = bound.runtime_image();
    assert_eq!(
        SemanticSchemaGraph::from_runtime_image(&image).unwrap(),
        bound
    );
    *image.last_mut().unwrap() ^= 1;
    assert!(SemanticSchemaGraph::from_runtime_image(&image).is_err());
    // Bytes 56..64 are header word 7 (`source_revision` length); corrupting it checks overflow guarding.
    image[56..64].copy_from_slice(&u64::MAX.to_le_bytes());
    assert!(SemanticSchemaGraph::from_runtime_image(&image).is_err());
}

#[test]
fn primitive_schemas_preserve_exact_carriers_and_reject_old_images() {
    assert_eq!(
        application_identity::type_identity::compiler_type_identity(
            &BuiltinTypeAtom::U64.identity()
        ),
        r"named(name(compiler-type\(atom\(u64\)\)))",
    );
    let mut images = Vec::new();
    for atom in [
        BuiltinTypeAtom::Integer(FixedInteger::unsigned(13)),
        BuiltinTypeAtom::Integer(FixedInteger::signed(13)),
        BuiltinTypeAtom::Address,
        BuiltinTypeAtom::F32,
        BuiltinTypeAtom::F64,
    ] {
        let graph = graph(declaration(atom)).unwrap();
        assert_eq!(graph.declaration().shape, SchemaShape::Primitive(atom));
        assert_eq!(graph.fields().count(), 0);
        let image = graph.runtime_image();
        assert_eq!(
            SemanticSchemaGraph::from_runtime_image(&image).unwrap(),
            graph
        );
        assert!(!images.contains(&image));
        let mut old = image.clone();
        old[..8].copy_from_slice(&1u64.to_le_bytes());
        assert!(
            SemanticSchemaGraph::from_runtime_image(&old)
                .unwrap_err()
                .contains("version")
        );
        images.push(image);
    }
}

#[test]
fn qualified_primitives_preserve_their_application_and_validate_its_carrier() {
    let original = declaration(BuiltinTypeAtom::U8);
    let atom = original.application_identity.clone().unwrap();
    let qualified: std::sync::Arc<str> =
        format!("constrained({atom},arithmetic-domain(name(Wrapping)))").into();
    let mut selected = original.clone();
    selected.application_identity = Some(std::sync::Arc::clone(&qualified));
    let described = graph(selected.clone()).unwrap();
    assert_ne!(described.revision(), graph(original).unwrap().revision());
    let restored = SemanticSchemaGraph::from_runtime_image(&described.runtime_image()).unwrap();
    assert_eq!(restored.declaration().application_identity, Some(qualified));

    let other = declaration(BuiltinTypeAtom::Integer(FixedInteger::signed(8)))
        .application_identity
        .unwrap();
    for invalid in [
        format!("constrained({other},arithmetic-domain(name(Wrapping)))"),
        format!("constrained({atom},unknown-constraint)"),
    ] {
        selected.application_identity = Some(invalid.into());
        assert!(
            graph(selected.clone())
                .unwrap_err()
                .contains("exact scalar identity")
        );
    }
}

#[test]
fn primitive_schemas_reject_forged_identity_and_structural_members() {
    let original = declaration(BuiltinTypeAtom::U64);
    let mut changed = original.clone();
    changed.shape = SchemaShape::Primitive(BuiltinTypeAtom::Address);
    assert!(
        graph(changed)
            .unwrap_err()
            .contains("exact scalar identity")
    );
    let mut changed = original.clone();
    changed.members.push(SchemaNodeHandle::from_index(1));
    assert!(graph(changed).unwrap_err().contains("adds data members"));
    let mut changed = original;
    changed.shape = SchemaShape::Primitive(BuiltinTypeAtom::AtomicU64);
    assert!(graph(changed).unwrap_err().contains("non-scalar carrier"));
}

#[test]
fn a_saved_declaration_cannot_introduce_a_source_carry_policy() {
    let graph = graph(declaration(BuiltinTypeAtom::U8)).unwrap();
    let mut image = graph.runtime_image();
    // The node directory follows eight header words. Point the declaration's
    // reserved span at its nonempty name, leaving every other field intact.
    let directory = (8 + graph.root().index() * 2) * 8;
    let node = u64::from_le_bytes(image[directory..directory + 8].try_into().unwrap());
    let node = usize::try_from(node).unwrap();
    image.copy_within(node + 10 * 8..node + 12 * 8, node + 22 * 8);
    assert_eq!(
        SemanticSchemaGraph::from_runtime_image(&image).unwrap_err(),
        "a reflected declaration cannot have a carry policy"
    );
}

#[test]
fn schema_parameter_edges_require_distinct_identified_binders_in_the_same_graph() {
    let root = SchemaNodeHandle::from_index(1);
    let parameter = SchemaNodeHandle::from_index(2);
    let mut owner = declaration(BuiltinTypeAtom::U8);
    owner.shape = SchemaShape::Record;
    owner.name = "Ledger".into();
    owner.owner_identity = "pkg::Ledger".into();
    owner.application_identity = Some("pkg::Ledger<helper::T>".into());
    let make = |references: &[SchemaNodeHandle], declaring_owner: &str, revision: &[u8]| {
        let mut owner = owner.clone();
        owner.parameter_references = references.to_vec();
        SemanticSchemaGraph::from_nodes(
            vec![
                SchemaNode::Invalid,
                SchemaNode::Declaration(owner),
                SchemaNode::ParameterReference(ParameterReferenceDescription {
                    declaring_owner: declaring_owner.into(),
                    declaring_source_revision: revision.to_vec(),
                    declaration_position: 0,
                    parameter_identity: "helper::T".into(),
                    name: "T".into(),
                    application_identity: "type-argument".into(),
                }),
            ],
            root,
            SchemaQueryAuthority::OwningScope {
                requester_identity: "helper".into(),
            },
            b"ledger revision".to_vec(),
        )
    };
    let graph = make(&[parameter], "helper", b"revision").unwrap();
    let decoded = SemanticSchemaGraph::from_runtime_image(&graph.runtime_image()).unwrap();
    assert_eq!(decoded.declaration().parameter_references, [parameter]);
    let observed = |nodes, revision| {
        SemanticSchemaGraph::from_nodes(nodes, root, graph.authority().clone(), revision)
    };
    assert!(observed(graph.nodes().to_vec(), vec![]).is_err());
    let mut detached = graph.nodes().to_vec();
    let SchemaNode::Declaration(subject) = &mut detached[root.index()] else {
        unreachable!()
    };
    subject.application_identity = None;
    assert!(observed(detached, graph.source_revision().to_vec()).is_err());
    assert_ne!(
        graph.revision(),
        make(&[parameter], "other", b"revision").unwrap().revision()
    );
    assert_ne!(
        graph.revision(),
        make(&[parameter], "helper", b"changed").unwrap().revision()
    );
    assert!(make(&[parameter], "helper", b"").is_err());
    assert!(make(&[], "helper", b"revision").is_err());
    assert!(make(&[root], "helper", b"revision").is_err());
    assert!(make(&[SchemaNodeHandle::INVALID], "helper", b"revision").is_err());
    assert!(make(&[parameter, parameter], "helper", b"revision").is_err());
    assert!(make(&[parameter], "", b"revision").is_err());
}
