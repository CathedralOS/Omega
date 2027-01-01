//! Positive and fail-closed negative Stage 02 resolution regression twins.

use source_lexer::lex_unit_reusing;
use source_parser::parse_into;
use source_text::SourceId;
use symbol_resolved_trees::side_table::{ResolveRefusalKind, ResolvedSyntaxProgram};
use syntax_trees::SyntaxTrees;
use syntax_trees::types::TypeReferenceNode;
use syntax_trees_to_symbol_resolved_trees::{ResolutionRequest, resolve_to_side_table};
use tokens::TokenScratch;

fn resolve_program(source: &str) -> ResolvedSyntaxProgram {
    let mut scratch = TokenScratch::default();
    let tokens = lex_unit_reusing(source, &mut scratch).expect("input must lex");
    let source_id = SourceId(1);
    let mut syntax_trees = SyntaxTrees::new(source_id);
    parse_into(&mut syntax_trees, source_id, &tokens).expect("input must parse");
    resolve_to_side_table(ResolutionRequest {
        syntax: syntax_trees,
        sources: None,
        top_level_bindings: Vec::new(),
    })
}

fn resolve_source(source: &str) -> Vec<ResolveRefusalKind> {
    resolve_program(source)
        .side_table
        .resolve_refusals
        .into_iter()
        .map(|refusal| refusal.kind)
        .collect()
}

#[test]
fn nested_operator_chains_resolve_both_sides_of_the_call() {
    let source = "
        machine take(value: u64) -> u64 { value }
        machine sum(left: u64, right: u64) -> u64 { take(left + 1) + right }
    ";
    assert_eq!(resolve_source(source), []);
    for invalid in [
        source.replace("left +", "missing +"),
        source.replace("+ right", "+ missing"),
    ] {
        assert_eq!(
            resolve_source(&invalid),
            [ResolveRefusalKind::UndeclaredIdentifier]
        );
    }
}

#[test]
fn sibling_callback_receivers_share_only_the_declaring_method() {
    let program = resolve_program(
        r#"
        boundary trait Entry { machine enter() reaches none; }
        boundary trait First: Entry {}
        boundary trait Second: Entry {}
        boundary trait Install {
            machine register<const A: First::enter, const B: Second::enter>() reaches none;
        }
    "#,
    );
    assert!(program.is_ok(), "{:?}", program.resolution_diagnostics());
    let resolved = &program.side_table;
    let receivers = &resolved.inherited_receivers;
    assert_eq!(receivers.len(), 2);
    assert_ne!(receivers[0].1, receivers[1].1);
    let first = program.type_symbol(receivers[0].0).unwrap();
    let second = program.type_symbol(receivers[1].0).unwrap();
    assert_eq!(first, second);
    let (declaring, _) = resolved.trait_method(first).unwrap();
    assert!(receivers.iter().all(|&(_, owner)| owner != declaring));
}

#[test]
fn trait_parents_inherit_members_and_refuse_unknown_member() {
    let positive = r#"
data NoState {}
trait ClockOps<S> {
    machine now(state: @mutable S) -> u64;
}
boundary trait WallClock: ClockOps<NoState> {}
machine entry() -> u64 {
    mutable none: NoState = NoState {};
    WallClock::now(@mutable none)
}
"#;
    assert!(
        resolve_source(positive).is_empty(),
        "inherited parent trait member must resolve cleanly"
    );

    let negative = positive.replace("WallClock::now", "WallClock::missing");
    assert!(
        resolve_source(&negative).contains(&ResolveRefusalKind::UndeclaredIdentifier),
        "unknown member on boundary trait with parent must fail closed"
    );
}

#[test]
fn named_package_openings_bind_a_local_type_only_at_a_witness_slot() {
    let source = r#"
data Reader<'source, some Storage> { state: @'source Storage; }
machine inspect(reader: @Reader<some State>) {
    let state: @State = reader.state;
}
"#;
    assert_eq!(resolve_source(source), []);
    let outside = format!("{source}\nmachine unrelated(value: @State) {{}}");
    assert!(resolve_source(&outside).contains(&ResolveRefusalKind::UndeclaredType));
    let partial = source.replace("some Storage", "some Storage, some Metadata");
    assert_eq!(resolve_source(&partial), []);

    let duplicate = source.replace(
        "reader: @Reader<some State>",
        "reader: @Reader<some State>, other: @Reader<some State>",
    );
    let builtin = source.replace("State", "u64");
    for conflict in [duplicate, builtin] {
        assert!(resolve_source(&conflict).contains(&ResolveRefusalKind::BindingNameConflict));
    }
    let ordinary = source.replace("some Storage", "Storage");
    assert!(resolve_source(&ordinary).contains(&ResolveRefusalKind::InvalidConstructorApplication));
}

#[test]
fn nested_qualified_type_alias_resolves_under_owner_and_refuses_unknown_member() {
    let positive = r#"
data Flag { value: bool8; }
data Worker<some S> {
    task: Task<S>;
    data Task<T> = machine(x: @T) -> bool8 reaches none;
}
machine invoke(task: Worker::Task<Flag>, x: @Flag) -> bool8 { invoke task(x) }
"#;
    assert!(
        resolve_source(positive).is_empty(),
        "nested qualified type alias Worker::Task must resolve cleanly"
    );

    let negative = positive.replace("Worker::Task<Flag>", "Worker::Missing<Flag>");
    assert!(
        resolve_source(&negative).contains(&ResolveRefusalKind::UndeclaredType),
        "unknown nested type alias must fail closed"
    );
}

#[test]
fn trait_requires_facts_resolve_declared_fields_and_refuse_unknown_field() {
    let positive = r#"
trait PositiveBias requires bias > 0u32 {
    machine apply(x: u32) -> u32 reaches none;
    bias: u32;
}
"#;
    assert!(
        resolve_source(positive).is_empty(),
        "trait requires clause referencing declared field must resolve cleanly"
    );

    let negative = positive.replace("bias > 0u32", "unknown_field > 0u32");
    assert!(
        resolve_source(&negative).contains(&ResolveRefusalKind::UndeclaredIdentifier),
        "trait requires clause referencing undeclared field must fail closed"
    );
}

#[test]
fn record_pattern_variant_head_resolves_while_ordinary_type_annotation_refuses_variant() {
    let positive = r#"
data Shape [copy] {
    case Circle(radius: u64);
    case Empty;
}
machine from_requires(shape: Shape) -> u64
requires shape in Shape::Circle
{
    let Shape::Circle { radius } = shape;
    radius
}
"#;
    assert!(
        resolve_source(positive).is_empty(),
        "case-headed let destructure pattern must resolve variant head cleanly"
    );

    let negative = r#"
data Shape [copy] {
    case Circle(radius: u64);
}
machine bad(shape: Shape) {
    let x: Shape::Circle = shape;
}
"#;
    assert!(
        resolve_source(negative).contains(&ResolveRefusalKind::UndeclaredType),
        "ordinary type annotation naming a sum variant must still fail closed"
    );
}

#[test]
fn domain_cast_const_arg_and_erased_math_type_resolve_and_refuse_unknown() {
    let positive = r#"
data Units {}
const Units::METER: u32 = 1u32;
public domain<T, const U: u32> T::Quantity<U>;
machine convert(value: i64) -> i64 in Quantity<Units::METER> {
    value as +Quantity<Units::METER>
}
"#;
    assert!(
        resolve_source(positive).is_empty(),
        "qualified const argument in domain cast must resolve cleanly"
    );

    let negative = positive.replace("as +Quantity<Units::METER>", "as +Quantity<Units::UNKNOWN>");
    assert!(
        resolve_source(&negative).contains(&ResolveRefusalKind::UndeclaredType),
        "unknown const argument in domain cast must fail closed"
    );
}

#[test]
fn only_canonical_positive_decimal_widths_install_carrier_types() {
    for family in ["bool", "i", "u"] {
        for width in ["1", "8", "257", "18446744073709551615"] {
            let name = format!("{family}{width}");
            let source = format!("machine keep({name}: {name}) -> {name} {{ {name} }}");
            assert_eq!(resolve_source(&source), [], "{source}");
        }
        for width in ["0", "01", "18446744073709551616", "100000000000000000000"] {
            let name = format!("{family}{width}");
            let reference = format!("machine take(value: {name}) {{}}");
            assert_eq!(
                resolve_source(&reference),
                [ResolveRefusalKind::UndeclaredType],
                "{reference}"
            );
            let declaration = format!("data {name} {{ field: u8; }}");
            assert_eq!(
                resolve_source(&declaration),
                [ResolveRefusalKind::BindingNameConflict],
                "{declaration}"
            );
            let value = format!("machine keep({name}: u8) -> u8 {{ {name} }}");
            assert_eq!(resolve_source(&value), [], "{value}");
        }
    }
}

#[test]
fn literal_boolean_widths_resolve_to_the_decimal_type_symbol() {
    for width in ["8", "257", "18446744073709551615"] {
        let source = format!(
            "machine keep(bool{width}: bool<{width}>, flag: bool1, byte: u8) -> bool{width} {{ bool{width} }}"
        );
        let program = resolve_program(&source);
        assert!(program.side_table.resolve_refusals.is_empty(), "{source}");
        let type_symbol = |spelling: &str| {
            program
                .ast
                .type_references
                .iter_type_references()
                .find_map(|(handle, node)| {
                    let name = match node {
                        TypeReferenceNode::Generic { base_name, .. } => base_name,
                        TypeReferenceNode::Named(name) => name,
                        _ => return None,
                    };
                    (name.as_str(&program.ast) == spelling)
                        .then(|| program.type_symbol(handle).unwrap())
                })
                .unwrap()
        };
        let applied = type_symbol("bool");
        assert_eq!(applied, type_symbol(&format!("bool{width}")), "{source}");
        assert_ne!(applied, type_symbol("bool1"));
        assert_ne!(applied, type_symbol("u8"));
        let value = program
            .ast
            .expressions
            .iter_expressions()
            .find_map(|(handle, _)| program.expression_symbol(handle))
            .unwrap();
        assert_ne!(value, applied);
    }
}

#[test]
fn invalid_boolean_applications_cannot_resolve_as_plain_truth() {
    for spelling in [
        "bool<0>",
        "bool8<1>",
        "bool<1, 8>",
        "bool<18446744073709551616>",
    ] {
        let source = format!("machine take(flag: {spelling}) {{}}");
        assert_eq!(
            resolve_source(&source),
            [ResolveRefusalKind::InvalidConstructorApplication],
            "{source}"
        );
    }
}

#[test]
fn named_boolean_widths_still_resolve_their_arguments() {
    let source = "machine take<const Width: u64>(flag: bool<Width>) {}";
    assert_eq!(resolve_source(source), []);
    assert_eq!(
        resolve_source(&source.replace("bool<Width>", "bool<Missing>")),
        [ResolveRefusalKind::UndeclaredType]
    );
}

#[test]
fn fallback_imports_keep_package_instances_and_reject_ambiguous_targets() {
    use source_admission::SourceOrigin;
    use syntax_trees_to_symbol_resolved_trees::source_inputs::SourceMap;

    let imports = "use helper.omg as helper; use extra.omg as extra;";
    for ambiguous in [false, true] {
        let mut files = SourceMap::default();
        let mut add = |root: &str, path: &str, source: &str| {
            files
                .add_with_metadata(
                    std::path::Path::new(root).join(path),
                    source.to_owned(),
                    root.into(),
                    None,
                    SourceOrigin::User,
                )
                .source_id
        };
        let importer = add("app", "main.omg", imports);
        let foreign = add("other", "helper.omg", "");
        let helper = add("app", "helper.omg", "");
        let extra = add("app", "extra/mod.omg", "");
        if ambiguous {
            add("app", "helper/mod.omg", "");
        }
        let mut scratch = TokenScratch::default();
        let tokens = lex_unit_reusing(imports, &mut scratch).unwrap();
        let mut syntax = SyntaxTrees::new(importer);
        parse_into(&mut syntax, importer, &tokens).unwrap();
        let program = resolve_to_side_table(ResolutionRequest {
            syntax,
            sources: Some(files.into()),
            top_level_bindings: Vec::new(),
        });
        let aliases = &program.side_table.file_alias_spellings;
        assert!(program.side_table.imports_sibling(importer, extra));
        assert!(!program.side_table.imports_sibling(importer, foreign));
        assert_eq!(
            program.side_table.imports_sibling(importer, helper),
            !ambiguous
        );
        assert!(aliases.contains(&(importer, Box::from("extra"), extra)));
        assert_eq!(aliases.len(), if ambiguous { 1 } else { 2 });
        assert_eq!(
            aliases.contains(&(importer, Box::from("helper"), helper)),
            !ambiguous
        );
    }
}

#[test]
fn build_and_assembly_roles_require_toolchain_ownership() {
    use source_admission::{SourceOrigin, source_identity::BUILD_PRELUDE_ROOT};
    use symbol_resolved_trees::side_table::IntrinsicDeclaration;
    use syntax_trees_to_symbol_resolved_trees::source_inputs::SourceMap;

    for (path, source, kind) in [
        (
            BUILD_PRELUDE_ROOT,
            "public data BuildPlan {}",
            IntrinsicDeclaration::BuildPlan,
        ),
        (
            "assembly.omg",
            "public boundary trait PortIo {}",
            IntrinsicDeclaration::AssemblyPortIo,
        ),
    ] {
        for origin in [SourceOrigin::User, SourceOrigin::Toolchain] {
            let mut files = SourceMap::default();
            let importer = files
                .add_with_metadata(path.into(), source.to_owned(), ".".into(), None, origin)
                .source_id;
            let mut scratch = TokenScratch::default();
            let tokens = lex_unit_reusing(source, &mut scratch).unwrap();
            let mut syntax = SyntaxTrees::new(importer);
            parse_into(&mut syntax, importer, &tokens).unwrap();
            let program = resolve_to_side_table(ResolutionRequest {
                syntax,
                sources: Some(files.into()),
                top_level_bindings: Vec::new(),
            });
            assert_eq!(
                program.side_table.unique_intrinsic(kind).is_some(),
                origin.is_toolchain()
            );
        }
    }
}

#[test]
fn same_named_requirements_retain_their_distinct_trait_owners() {
    let program = resolve_program(
        "
        trait First<Value> { machine apply(item: @mutable Value); }
        trait Second<Value> { machine apply(item: @mutable Value); }
        machine reset(item: @mutable i32) satisfies First<i32>::apply {}
        machine clear(item: @mutable i32) satisfies Second<i32>::apply {}
    ",
    );
    assert!(program.is_ok(), "{:?}", program.resolution_diagnostics());
    let resolved = &program.side_table;
    let owners = program
        .ast
        .root_item_handles()
        .iter()
        .filter_map(|&handle| {
            let syntax_trees::item::Item::Trait(_) = program.ast.root_item(handle) else {
                return None;
            };
            resolved.item_symbol(&program.dense_index, handle)
        })
        .collect::<Vec<_>>();
    assert_eq!(owners.len(), 2);
    assert_ne!(owners[0], owners[1]);
    let selected = resolved
        .satisfied_traits
        .iter()
        .map(|&(_, owner)| owner)
        .collect::<Vec<_>>();
    assert_eq!(selected, owners);
}

#[test]
fn parallel_body_resolution_binds_doubly_nested_trait_default_helpers() {
    use std::fmt::Write;
    let mut base = String::from(
        "trait Step<Item> {\n             machine next(value: Item) -> Item {\n                 forward(value)\n                 machine forward(item: Item) -> Item {\n                     let probe: bool8 = true;\n                     pass::<bool8>(item, @probe)\n                     machine pass<Other>(input: Item, witness: @Other) -> Item { input }\n                 }\n             }\n         }\n",
    );
    // Exceed the 16-item parallel body threshold so BodyLocalScope overlays run.
    for index in 0..20 {
        writeln!(base, "machine peer_{index}(value: u64) -> u64 {{ value }}").unwrap();
    }

    let positive = resolve_program(&base);
    assert!(
        positive.is_ok(),
        "doubly-nested trait default helper must resolve under parallel workers: {:?}",
        positive.resolution_diagnostics()
    );

    let missing_helper = base.replace(
        "pass::<bool8>(item, @probe)",
        "missing::<bool8>(item, @probe)",
    );
    let negative_call = resolve_program(&missing_helper);
    assert!(
        !negative_call.is_ok(),
        "undeclared call inside nested trait default helper must still refuse"
    );

    let missing_type = base.replace("witness: @Other", "witness: @MissingType");
    let negative_type = resolve_program(&missing_type);
    assert!(
        !negative_type.is_ok(),
        "undeclared type parameter inside doubly-nested trait default helper must still refuse"
    );
}
