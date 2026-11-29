use super::*;
use numerics::integer_carrier::FixedInteger;
use symbols::BuiltinTypeAtom;

fn declaration(atom: BuiltinTypeAtom) -> DeclarationDescription {
    let identity = application_identity::type_identity::compiler_type_name(&atom.identity());
    DeclarationDescription {
        owner_identity: identity.clone(),
        identity_is_hermetic: true,
        name: atom.symbol_name().into_owned(),
        shape: SchemaShape::Primitive(atom),
        supply: String::new(),
        multiplicity: "Copy".into(),
        type_parameters: Vec::new(),
        lifetime_parameters: Vec::new(),
        application_identity: Some(application_identity::type_identity::compiler_type_identity(
            &atom.identity(),
        )),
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
