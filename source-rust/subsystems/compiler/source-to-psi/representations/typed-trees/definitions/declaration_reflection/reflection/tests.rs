use super::*;
use crate::source_state::TypedTrees;
use crate::source_state::data::{DataDefinition, DataField, DataMember, TypeParameter};
use crate::source_state::name::Identifier;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use crate::source_symbols::SymbolTableBuilder;
use symbols::{SymbolHandle, SymbolKind, SymbolNameRef};

fn named(program: &mut TypedTrees, symbol: SymbolHandle, name: &str) -> TypeReferenceHandle {
    program
        .type_reference_table
        .insert(TypeReferenceNode::Named {
            symbol,
            name: Identifier::generated(name),
        })
}

#[test]
fn schema_construction_retains_selected_application_and_nominal_edges() {
    let mut symbols = SymbolTableBuilder::default();
    let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static(""));
    let declarations = symbols.insert_children(
        root,
        [
            (SymbolKind::Data, SymbolNameRef::Static("Cell")),
            (SymbolKind::Data, SymbolNameRef::Static("Left")),
            (SymbolKind::Data, SymbolNameRef::Static("Right")),
        ],
    );
    let mut declarations = declarations.handles();
    let cell = declarations.next().unwrap();
    let left = declarations.next().unwrap();
    let right = declarations.next().unwrap();
    let parameter = symbols
        .insert_children(
            cell,
            [(SymbolKind::TypeParameter, SymbolNameRef::Static("T"))],
        )
        .handles()
        .next()
        .unwrap();
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..TypedTrees::default()
    };
    let parameters = program.data_type_parameters.insert_many([TypeParameter {
        symbol: parameter,
        name: Identifier::generated("T"),
        ..TypeParameter::default()
    }]);
    program.push_data_definition(DataDefinition {
        symbol: cell,
        name: Identifier::generated("Cell"),
        type_parameters: parameters,
        ..DataDefinition::default()
    });
    for (symbol, name) in [(left, "Left"), (right, "Right")] {
        program.push_data_definition(DataDefinition {
            symbol,
            name: Identifier::generated(name),
            ..DataDefinition::default()
        });
    }
    let mut graphs = Vec::new();
    for (actual, name) in [(left, "CellLeft"), (right, "CellRight")] {
        let actual_name = program.symbols.name(actual).to_owned();
        let actual = named(&mut program, actual, &actual_name);
        let arguments = program
            .type_reference_table
            .insert_type_reference_handles([actual]);
        let application = program
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: cell,
                base_name: Identifier::generated("Cell"),
                lifetime_arguments: Vec::new(),
                arguments,
            });
        let selected = program
            .symbols
            .insert_generated_root_from(cell, SymbolKind::Data, name);
        let fields = program.symbols.insert_generated_children(
            selected,
            [(SymbolKind::Field, "first"), (SymbolKind::Field, "second")],
        );
        let members = program
            .data_members
            .insert_many(fields.handles().enumerate().map(|(position, symbol)| {
                DataMember::Field(DataField {
                    symbol,
                    name: Identifier::generated(if position == 0 { "first" } else { "second" }),
                    identity: Some(position as u64 + 7),
                    type_reference: actual,
                    ..DataField::default()
                })
            }));
        program.push_data_definition(DataDefinition {
            symbol: selected,
            name: Identifier::generated("Cell"),
            is_public: true,
            generic_instance: Some(application),
            members,
            ..DataDefinition::default()
        });
        let graph = construct_semantic_schema_graph(
            &program,
            selected,
            SchemaQueryAuthority::ForeignScope {
                requester_identity: "consumer".to_owned(),
            },
        )
        .unwrap();
        assert_eq!(
            graph.declaration().application_identity.as_deref(),
            Some(
                program
                    .package_qualified_type_identity_text(application)
                    .as_str()
            )
        );
        let fields: Vec<_> = graph.fields().map(|(_, field)| field).collect();
        assert_eq!(
            fields
                .iter()
                .map(|field| field.name.as_str())
                .collect::<Vec<_>>(),
            ["first", "second"]
        );
        assert_eq!(fields[0].stable_number, Some(7));
        assert_eq!(fields[1].stable_number, Some(8));
        assert_eq!(fields[0].nominal_references, fields[1].nominal_references);
        let [reference] = fields[0].nominal_references.as_slice() else {
            panic!("one nominal edge is required")
        };
        assert!(matches!(
            graph.node(*reference),
            SchemaNode::NominalReference(_)
        ));
        let image = graph.runtime_image();
        assert_eq!(
            SemanticSchemaGraph::from_runtime_image(&image).unwrap(),
            graph,
            "the published image retains the entire selected application and nominal graph"
        );
        let mut wrong_root = image.clone();
        wrong_root[16..24].copy_from_slice(&0u64.to_le_bytes());
        assert!(
            SemanticSchemaGraph::from_runtime_image(&wrong_root).is_err(),
            "the graph fingerprint alone does not authenticate its root"
        );
        let mut overflow = image.clone();
        overflow[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(
            SemanticSchemaGraph::from_runtime_image(&overflow).is_err(),
            "scratch is bounded by the actual encoded node table"
        );
        let mut extra = image.clone();
        extra.push(0);
        assert!(
            SemanticSchemaGraph::from_runtime_image(&extra).is_err(),
            "all bytes belong to the same canonical image"
        );
        assert!(SemanticSchemaGraph::from_runtime_image(&image[..image.len() - 1]).is_err());
        graphs.push(graph);
    }
    assert_ne!(
        graphs[0].declaration().application_identity,
        graphs[1].declaration().application_identity
    );
    assert_ne!(graphs[0].revision(), graphs[1].revision());
    assert_ne!(graphs[0].runtime_image(), graphs[1].runtime_image());
    assert_eq!(graphs[0].runtime_image(), graphs[0].clone().runtime_image());
}

#[test]
fn schema_construction_preserves_self_edge_and_visibility_refusal() {
    let mut symbols = SymbolTableBuilder::default();
    let recursive = symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static("Recursive"));
    let field = symbols
        .insert_children(
            recursive,
            [(SymbolKind::Field, SymbolNameRef::Static("next"))],
        )
        .handles()
        .next()
        .unwrap();
    let machine = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("run"));
    let mut program = TypedTrees {
        symbols: symbols.finish(),
        ..TypedTrees::default()
    };
    let referent = named(&mut program, recursive, "Recursive");
    let reference = program
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: referent,
            access: language_core::ReferenceAccess::Shared,
            lifetime: None,
        });
    let members = program
        .data_members
        .insert_many([DataMember::Field(DataField {
            symbol: field,
            name: Identifier::generated("next"),
            type_reference: reference,
            ..DataField::default()
        })]);
    program.push_data_definition(DataDefinition {
        symbol: recursive,
        name: Identifier::generated("Recursive"),
        members,
        ..DataDefinition::default()
    });
    let owning = SchemaQueryAuthority::OwningScope {
        requester_identity: "owner".to_owned(),
    };
    let graph = construct_semantic_schema_graph(&program, recursive, owning.clone()).unwrap();
    assert_eq!(
        graph.fields().next().unwrap().1.nominal_references,
        [graph.root()]
    );
    assert_eq!(graph.nodes().len(), 3);
    assert!(
        graph
            .fields()
            .next()
            .unwrap()
            .1
            .qualified_type
            .contains("elided-region")
    );
    assert!(
        crate::source_state::type_identity::portable_applied_type_identity(
            &program,
            reference,
            field,
            &[],
        )
        .is_none(),
        "a declared description does not establish a portable reference region"
    );
    let foreign = SchemaQueryAuthority::ForeignScope {
        requester_identity: "consumer".to_owned(),
    };
    assert!(
        construct_semantic_schema_graph(&program, recursive, foreign)
            .unwrap_err()
            .contains("not public")
    );
    for invalid in [SymbolHandle::invalid(), machine] {
        assert!(
            construct_semantic_schema_graph(&program, invalid, owning.clone())
                .unwrap_err()
                .contains("exact data declaration")
        );
    }
}
