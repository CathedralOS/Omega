//! A token binding keeps its resolved semantic home without changing its lexical owner.

use std::sync::Arc;

fn typed(units: &[(&str, &str)]) -> crate::source_state::TypedTrees {
    checked(units).unwrap()
}

#[test]
fn indexed_domain_operators_infer_the_same_argument_from_both_operands() {
    use crate::source_state::expression::ExpressionNode;

    let declaration = "domain<const Axis: u64> i64::Coordinate<Axis>;
        machine + Coordinate::add<const Axis: u64>(
            left: i64 in Coordinate<Axis>, right: i64 in Coordinate<Axis>
        ) -> i64 in Coordinate<Axis> { left }";
    let source = |axis| {
        format!(
            "{declaration} machine combine(left: i64 in Coordinate<7>, right: i64 in Coordinate<{axis}>) -> i64 in Coordinate<7> {{ left + right }}"
        )
    };
    let selected = checked(&[("app.omg", &source(7))]).unwrap();
    let operator = selected.machine_token_bindings()[0].symbol;
    assert!(
        selected
            .expression_table
            .iter_expressions()
            .any(|(_, node)| {
                matches!(node, ExpressionNode::Call(call) if call.target_symbol == operator)
            })
    );
    let error = checked_diagnostic(&[("app.omg", &source(3))]).unwrap_err();
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            diagnostics::TypingRefusalKind::OperatorQualifiedBuiltinOperand
        )),
        "{error:?}"
    );
    let source_text = source(3);
    let span = error.source_span.expect("operator span").span;
    assert_eq!(&source_text[span.start..span.end], "+");
}

#[test]
fn compound_assignment_retains_the_written_integer_operator() {
    use crate::declaration_selection::{
        AuthoredDeclarationSelectionIntrinsic as Intrinsic,
        AuthoredDeclarationSelectionTarget as Target,
    };
    let source = "use {omega}/language/core/numeric/numeric_policy.omg;\n\
                  machine increment() { mutable value: i32 in |numeric_policy|::Wrapping = 0 as + |numeric_policy|::Wrapping; value += 1; }\n\
                  machine plain() { mutable value: i32 = 0; value += 1; }";
    let program = typed(&[("app.omg", source)]);
    let collect = |at: usize| {
        program
            .expression_table
            .iter_expressions()
            .filter_map(|(handle, _)| {
                let span = program.expression_table.source_span(handle).span;
                (span.start == at && span.end == at + 2).then_some(handle)
            })
            .flat_map(|handle| {
                program
                    .expression_table
                    .authored_selection_occurrences(handle)
            })
            .map(|id| {
                program
                    .authored_declaration_selections()
                    .get(id)
                    .unwrap()
                    .target()
            })
            .collect::<Vec<_>>()
    };
    let first_at = source.find("+=").unwrap();
    let second_at = source[first_at + 2..].find("+=").unwrap() + first_at + 2;
    let wrapped = collect(first_at);
    assert!(
        matches!(
            wrapped.as_slice(),
            [Target::Resolved(selected)]
                if program
                    .symbols
                    .display_path(selected.selected_symbol(), "::")
                    .contains("Wrapping::add")
        ),
        "{wrapped:?}"
    );
    let plain = collect(second_at);
    assert_eq!(
        plain,
        vec![Target::Intrinsic(Intrinsic::BuiltinOperator)],
        "{plain:?}"
    );
}

pub(crate) fn checked(units: &[(&str, &str)]) -> Result<crate::source_state::TypedTrees, String> {
    checked_diagnostic(units).map_err(|error| error.message)
}

pub(crate) fn checked_diagnostic(
    units: &[(&str, &str)],
) -> Result<crate::source_state::TypedTrees, diagnostics::Diagnostic> {
    packages_diagnostic(
        &units
            .iter()
            .map(|(path, text)| (31, *path, *text))
            .collect::<Vec<_>>(),
        &[],
    )
}

pub(crate) fn checked_with_equality(
    units: &[(&str, &str)],
) -> Result<crate::source_state::TypedTrees, String> {
    checked_with_equality_diagnostic(units).map_err(|error| error.message)
}

pub(crate) fn checked_with_equality_diagnostic(
    units: &[(&str, &str)],
) -> Result<crate::source_state::TypedTrees, diagnostics::Diagnostic> {
    let units: Vec<_> = units.iter().map(|&(path, text)| (31, path, text)).collect();
    packages_with_equality_diagnostic(&units, &[])
}

pub(crate) fn packages_with_equality_diagnostic(
    units: &[(u8, &str, &str)],
    dependencies: &[(u8, &str, u8)],
) -> Result<crate::source_state::TypedTrees, diagnostics::Diagnostic> {
    // Core equality's evidence traits state their laws with foundation's
    // `Identity`, so the bundled pair arrives together.
    let mut sources = vec![
        (
            0,
            "proof/equality.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/core/proof/equality.omg"
            )),
        ),
        (
            0,
            "proof/foundation.omg",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/core/proof/foundation.omg"
            )),
        ),
    ];
    sources.extend_from_slice(units);
    packages_diagnostic(&sources, dependencies)
}

pub(crate) fn packages(
    units: &[(u8, &str, &str)],
    dependencies: &[(u8, &str, u8)],
) -> Result<crate::source_state::TypedTrees, String> {
    packages_diagnostic(units, dependencies).map_err(|error| error.message)
}

pub(crate) fn numeric_policy_core_sources() -> &'static [(String, String)] {
    static FILES: std::sync::OnceLock<Vec<(String, String)>> = std::sync::OnceLock::new();
    FILES.get_or_init(|| {
        let core = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../../../../../source/library/core");
        ["numeric/integer.omg", "numeric/numeric_policy.omg"]
            .into_iter()
            .map(|relative| {
                let text = std::fs::read_to_string(core.join(relative)).unwrap();
                (relative.to_owned(), text)
            })
            .collect()
    })
}

pub(crate) fn packages_diagnostic(
    units: &[(u8, &str, &str)],
    dependencies: &[(u8, &str, u8)],
) -> Result<crate::source_state::TypedTrees, diagnostics::Diagnostic> {
    let mut seeded = units.to_vec();
    if seeded
        .iter()
        .any(|(_, _, text)| text.contains("use {omega}/language/core/numeric/numeric_policy.omg"))
    {
        for (path, text) in numeric_policy_core_sources() {
            if !seeded.iter().any(|(owner, existing, _)| {
                *owner == 0 && std::path::Path::new(existing) == std::path::Path::new(path)
            }) {
                seeded.push((0, path.as_str(), text.as_str()));
            }
        }
    }
    let units = seeded.as_slice();
    let mut sources = crate::source_inputs::SourceMap::default();
    let mut source_ids = Vec::with_capacity(units.len());
    let mut parsed_units = Vec::with_capacity(units.len());
    let identity = |key| semantic_vocabulary::PackageKeyIdentity::from_digest([key; 32]).unwrap();
    for (package, path, text) in units {
        let root = std::path::PathBuf::from(format!("package-{package}"));
        let id = sources
            .add_with_metadata(
                root.join(path),
                (*text).to_owned(),
                root,
                (*package != 0).then(|| identity(*package)),
                if *package == 0 {
                    source_admission::SourceOrigin::Toolchain
                } else {
                    source_admission::SourceOrigin::User
                },
            )
            .source_id;
        source_ids.push(id);
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        let parsed = crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap();
        parsed_units.push(parsed);
    }
    sources.retain_product_dependency_scope(
        dependencies
            .iter()
            .map(|(from, alias, to)| (identity(*from), *alias, identity(*to))),
    );
    let mut top_level_bindings = Vec::new();
    // Bind each authored file alias to its selected source, as package admission does.
    for ((owner, _, _), unit) in units.iter().zip(&parsed_units) {
        for item in unit.root_items() {
            let syntax_trees::item::Item::Use(syntax_trees::item::UseItem {
                root,
                components,
                alias,
                ..
            }) = item
            else {
                continue;
            };
            let mut components = unit
                .items
                .identifier_path_members(*components)
                .iter()
                .map(|part| part.as_str(unit));
            let root = root.as_ref().map(|name| name.as_str(unit));
            let dependency = root.filter(|root| *root != "omega").map(|alias| {
                let (_, _, target) = dependencies
                    .iter()
                    .find(|(from, name, _)| from == owner && *name == alias)
                    .expect("the requester declares the dependency alias");
                (alias, *target)
            });
            let target_owner = match root {
                Some("omega") => {
                    assert_eq!(
                        (components.next(), components.next()),
                        (Some("language"), Some("core"))
                    );
                    0
                }
                Some(_) => dependency.unwrap().1,
                None => *owner,
            };
            let mut path = components.collect::<std::path::PathBuf>();
            path.set_extension("omg");
            let target = units
                .iter()
                .position(|(owner, file, _)| {
                    *owner == target_owner && std::path::Path::new(file) == path
                })
                .expect("the fixture supplies the imported file");
            top_level_bindings.push(
                crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                    unit.source_id,
                    source_ids[target],
                    alias.as_str(unit),
                )
                .from_dependency(dependency.map(|(alias, package)| (alias, identity(package)))),
            );
        }
    }
    let syntax = parsed_units
        .into_iter()
        .reduce(|mut combined, unit| {
            combined.extend_from(&unit);
            combined
        })
        .unwrap();
    let mut request = crate::resolution::ResolutionRequest::new(syntax);
    // Package-qualified imports enter resolution with the loader's exact
    // source/alias association, alongside the authored `use` declaration.
    request.top_level_bindings = top_level_bindings;
    request.sources = Some(Arc::new(sources));
    let resolved =
        crate::resolution::test_support::resolve_complete(request).map_err(|errors| {
            if errors.len() == 1 {
                errors.into_iter().next().unwrap()
            } else {
                diagnostics::Diagnostic::error(
                    errors
                        .into_iter()
                        .map(|error| error.message)
                        .collect::<Vec<_>>()
                        .join("; "),
                )
            }
        })?;
    crate::lower_symbol_resolved_trees(&resolved)
}

const DOMAIN: &str = "public domain u32::Distance;";
const LOCAL_OPERATOR: &str = "public machine + Distance::add(left: u32 in Distance, right: u32 in Distance) -> u32 in Distance { ((left as -Distance) +% (right as -Distance)) as +Distance }";
const OPERATOR: &str = "public machine + |units|::Distance::add(left: u32 in |units|::Distance, right: u32 in |units|::Distance) -> u32 in |units|::Distance { ((left as - |units|::Distance) +% (right as - |units|::Distance)) as + |units|::Distance }";

const GENERIC_DOMAIN: &str = "public domain<T> T::Distance;";
const GENERIC_OPERATOR: &str = "use units/domains.omg as units; public machine + |units|::Distance::add<T [copy]>(left: T in |units|::Distance, right: T) -> T in |units|::Distance requires T == u32 { ((left as - |units|::Distance) +% right) as + |units|::Distance }";

pub(crate) fn bundled_core_sources() -> Vec<(String, String)> {
    let core = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../../../../source/library/core");
    let mut directories = vec![core.clone()];
    let mut files = Vec::new();
    while let Some(directory) = directories.pop() {
        for entry in std::fs::read_dir(directory).unwrap() {
            let entry = entry.unwrap();
            let path = entry.path();
            if entry.file_type().unwrap().is_dir() {
                directories.push(path);
            } else if path.extension().is_some_and(|extension| extension == "omg") {
                let relative = path
                    .strip_prefix(&core)
                    .unwrap()
                    .to_str()
                    .unwrap()
                    .replace('\\', "/");
                files.push((relative, std::fs::read_to_string(path).unwrap()));
            }
        }
    }
    files.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    files
}

#[test]
fn bundled_core_fixtures_resolve_their_authored_imports() {
    let files = bundled_core_sources();
    let mut units = files
        .iter()
        .map(|(name, text)| (0, name.as_str(), text.as_str()))
        .collect::<Vec<_>>();
    units.push((
        31,
        "unimported.omg",
        "machine unimported(value: f32) { classify_f32(value); }",
    ));
    units.push((31, "imported.omg", "use {omega}/language/core/float/float_accuracy.omg; machine imported(value: f32) { |float_accuracy|::classify_f32(value); }"));
    let program = packages(&units, &[])
        .expect("bundled Core imports resolve against the admitted Core package");
    let supply = program
        .traits()
        .iter()
        .find(|definition| definition.name.as_str() == "ResourceProfileSupply")
        .expect("layout declares ResourceProfileSupply");
    let profile = program
        .trait_machine_signatures(supply)
        .iter()
        .find(|signature| signature.name.as_str() == "profile")
        .expect("ResourceProfileSupply declares profile");
    let Some([storage]) = program.state_signature_parameters(profile).as_array() else {
        panic!("profile takes only its storage parameter");
    };
    let types = &program.type_reference_table;
    let crate::source_state::types::TypeReferenceNode::Reference { referee, .. } =
        types.type_reference(storage.type_reference)
    else {
        panic!("profile borrows storage");
    };
    assert_eq!(
        types
            .unconstrained_named_symbol(*referee)
            .and_then(|symbol| program.symbols.core_vocabulary(symbol)),
        Some(language_core::core_vocabulary::CoreVocabulary::Extent),
    );

    use crate::source_state::deferred_refusals::DeferredRequest;
    for (name, expected) in [
        ("unimported", Some(DeferredRequest::UndeclaredCallName)),
        ("imported", None),
    ] {
        let machine = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .unwrap();
        assert_eq!(
            program
                .deferred_refusal(machine.symbol)
                .map(|row| row.request),
            expected,
            "Core's imports do not expose classify_f32 in another file: {name}"
        );
    }
}

#[test]
fn core_policy_casts_of_imported_call_results_retain_the_subtraction_signature() {
    use crate::declaration_selection::AuthoredDeclarationSelectionTarget as Target;
    use crate::source_state::expression::ExpressionNode;

    let files = bundled_core_sources();
    let mut units = files
        .iter()
        .map(|(name, text)| (0, name.as_str(), text.as_str()))
        .collect::<Vec<_>>();
    units.push((
        31,
        "difference.omg",
        r#"
use {omega}/language/core/numeric/numeric_conversion.omg;
use {omega}/language/core/numeric/numeric_policy.omg;
data Time [copy] { seconds: i64; }
machine difference(time: @Time, earlier: Time) -> u64 in |numeric_policy|::Wrapping {
    let seconds: u64 in |numeric_policy|::Wrapping =
        (|numeric_conversion|::narrow_i64_to_u64_wrapping(time.seconds) as + |numeric_policy|::Wrapping)
        - (|numeric_conversion|::narrow_i64_to_u64_wrapping(earlier.seconds) as + |numeric_policy|::Wrapping);
    seconds
}
"#,
    ));
    let program = packages(&units, &[])
        .expect("the actual Core converter and its authored imports type successfully");
    let owner = program
        .machines()
        .iter()
        .find(|machine| {
            machine.name.as_str() == "difference"
                && program.symbols.symbol_source_origin(machine.symbol)
                    == Some(source_admission::SourceOrigin::User)
        })
        .expect("the user declaration in difference.omg")
        .symbol;
    let owners = crate::source_state::references::collect_program_operand_owners(&program);
    let subtractions = program
        .expression_table
        .iter_expressions()
        .filter_map(|(handle, node)| {
            (matches!(node, ExpressionNode::Call(call)
                if program.symbols.display_path(call.target_symbol, "::").contains("Wrapping::sub"))
                && owners.expression_owners(handle).any(|found| found == owner))
            .then_some(handle)
        })
        .collect::<Vec<_>>();
    let [subtraction] = subtractions.as_slice() else {
        panic!("one authored subtraction belongs to difference: {subtractions:?}");
    };
    let selected = program
        .expression_table
        .authored_selection_occurrences(*subtraction)
        .map(|occurrence| {
            program
                .authored_declaration_selections()
                .get(occurrence)
                .unwrap()
                .target()
        })
        .collect::<Vec<_>>();
    assert!(
        matches!(
            selected.as_slice(),
            [Target::Resolved(resolved)]
                if program
                    .symbols
                    .display_path(resolved.selected_symbol(), "::")
                    .contains("Wrapping::sub")
        ),
        "the imported call results retain the selected Wrapping subtraction, not CheckedOperator: {selected:?}"
    );
}

#[test]
fn core_policy_comparisons_read_selected_collection_lengths() {
    use crate::declaration_selection::AuthoredDeclarationSelectionTarget as Target;
    use crate::source_state::expression::ExpressionNode;

    let files = bundled_core_sources();
    let mut units = files
        .iter()
        .map(|(name, text)| (0, name.as_str(), text.as_str()))
        .collect::<Vec<_>>();
    units.push((
        31,
        "lengths.omg",
        r#"
use {omega}/language/core/numeric/numeric_policy.omg;
machine equal_length(items: @[u8], count: u64 in |numeric_policy|::Trapping) -> bool {
    count == items.length
}
machine bounded_length(items: @[u8], count: u64 in |numeric_policy|::Trapping) -> bool
    requires count < items.length
{ true }
machine reversed_length(items: @[u8], count: u64 in |numeric_policy|::Trapping) -> bool {
    items.length > count
}
machine fixed_length(items: @[u8; 4], count: u64 in |numeric_policy|::Trapping) -> bool {
    count <= items.length
}
"#,
    ));
    let program = packages(&units, &[]).expect("the actual Core declarations type");
    let owners = crate::source_state::references::collect_program_operand_owners(&program);
    for (name, expected_member) in [
        ("equal_length", "Trapping::eq"),
        ("bounded_length", "Trapping::lt"),
        ("reversed_length", "Trapping::gt"),
        ("fixed_length", "Trapping::le"),
    ] {
        let owner = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .unwrap()
            .symbol;
        let expressions = program
            .expression_table
            .iter_expressions()
            .filter_map(|(handle, node)| {
                (matches!(node, ExpressionNode::Call(call)
                    if program.symbols.display_path(call.target_symbol, "::").contains(expected_member))
                    && owners.expression_owners(handle).any(|found| found == owner))
                .then_some(handle)
            })
            .collect::<Vec<_>>();
        let [expression] = expressions.as_slice() else {
            panic!("one authored comparison in {name}: {expressions:?}");
        };
        let selected = program
            .expression_table
            .authored_selection_occurrences(*expression)
            .map(|occurrence| {
                program
                    .authored_declaration_selections()
                    .get(occurrence)
                    .unwrap()
                    .target()
            })
            .collect::<Vec<_>>();
        assert!(
            matches!(
                selected.as_slice(),
                [Target::Resolved(resolved)]
                    if program
                        .symbols
                        .display_path(resolved.selected_symbol(), "::")
                        .contains(expected_member)
            ),
            "{name} must retain its exact mixed-policy comparison rather than CheckedOperator: {selected:?}"
        );
    }
}

#[test]
fn local_initializers_retain_one_read_per_written_expression() {
    use crate::source_state::expression::{ExpressionNode, MemberSelection};
    use crate::source_state::statement::StatementNode;

    let program = typed(&[(
        "members.omg",
        r#"
use {omega}/language/core/numeric/numeric_policy.omg;
data Row [copy] { length: u16 in |numeric_policy|::Wrapping; }
machine position() -> u64 { 0 }
machine field(row: @Row) -> u16 in |numeric_policy|::Wrapping { let value: u16 in |numeric_policy|::Wrapping = row.length; value }
machine measure(items: @[u8]) -> u64 { let value: u64 = items.length; value }
machine element(items: @[u8]) -> u8 { let value: u8 = items[position()]; value }
"#,
    )]);
    let user_source = program
        .symbols
        .symbol_source_span(program.realized_machine_named("field").unwrap().symbol)
        .unwrap()
        .source_id;
    let owners = crate::source_state::references::collect_program_operand_owners(&program);
    let mut measures = 0;
    let mut fields = 0;
    let mut selectors = 0;
    for (handle, node) in program.expression_table.iter_expressions() {
        if program.expression_table.source_span(handle).source_id != user_source {
            continue;
        }
        match node {
            ExpressionNode::Member(member) => match member.selection {
                MemberSelection::Field(_) => fields += 1,
                MemberSelection::CollectionMeasure(
                    crate::declaration_selection::CollectionMeasure::Length,
                ) => measures += 1,
                other => panic!("unselected member {other:?}"),
            },
            ExpressionNode::Call(call) if call.target.as_str() == "position" => selectors += 1,
            _ => continue,
        }
        assert!(
            owners.expression_owners(handle).next().is_some(),
            "unused typed expression {node:?}"
        );
    }
    assert_eq!((fields, measures, selectors), (1, 1, 1));
    for name in ["field", "measure", "element"] {
        let machine = program.realized_machine_named(name).unwrap();
        let state = &program.machine_states(machine)[0];
        let local = state
            .statement_nodes
            .handles()
            .find_map(|handle| match program.statement_table.statement(handle) {
                StatementNode::LocalData(local) if local.name.as_str() == "value" => Some(local),
                _ => None,
            })
            .unwrap();
        assert_eq!(
            program.normalized_type_identity(local.type_reference),
            program.normalized_type_identity(state.return_type),
            "{name}"
        );
    }
}

#[test]
fn collection_length_type_queries_use_the_retained_selection() {
    use crate::declaration_selection::CollectionMeasure;
    use crate::source_state::expression::{ExpressionNode, MemberSelection};

    let mut program = typed(&[(
        "members.omg",
        r#"
use {omega}/language/core/numeric/numeric_policy.omg;
data Row [copy] { length: u16 in |numeric_policy|::Wrapping; }
machine selected(items: @[u8]) -> u64 { items.length }
machine field(row: @Row) -> u16 in |numeric_policy|::Wrapping { row.length }
"#,
    )]);
    for name in ["selected", "field"] {
        let machine = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .unwrap();
        let owner = machine.symbol;
        let state = program.machine_states(machine).first().unwrap().clone();
        let owners = crate::source_state::references::collect_program_operand_owners(&program);
        let members = program
            .expression_table
            .iter_expressions()
            .filter_map(|(handle, node)| {
                (matches!(node, ExpressionNode::Member(_))
                    && owners.expression_owners(handle).any(|found| found == owner))
                .then_some(handle)
            })
            .collect::<Vec<_>>();
        let [member] = members.as_slice() else {
            panic!("one selected member in {name}");
        };
        let member = *member;
        let expected_identity = program.normalized_type_identity(state.return_type);
        let query = |program: &crate::source_state::TypedTrees| {
            let declared =
                crate::types::typing_queries::declared_expression_type(program, owner, member)
                    .expect("declared type");
            assert_eq!(
                program.normalized_type_identity(declared),
                expected_identity,
                "{name}"
            );
            let scoped = crate::types::typing_queries::scoped_expression_type_reference(
                program,
                program.state_parameters(&state),
                state.return_type,
                member,
                Some(&state),
            )
            .unwrap()
            .expect("scoped type");
            assert_eq!(
                program.normalized_type_identity(scoped),
                expected_identity,
                "{name}"
            );
        };
        query(&program);
        let ExpressionNode::Member(node) = program.expression_table.expression_mut(member) else {
            unreachable!()
        };
        let selected = node.selection;
        node.member = "diagnostic_spelling_only".into();
        query(&program);
        let ExpressionNode::Member(node) = program.expression_table.expression_mut(member) else {
            unreachable!()
        };
        node.member = "length".into();
        node.selection = MemberSelection::Unresolved;
        assert_eq!(
            crate::types::typing_queries::declared_expression_type(&program, owner, member),
            None
        );
        assert_eq!(
            crate::types::typing_queries::scoped_expression_type_reference(
                &program,
                program.state_parameters(&state),
                state.return_type,
                member,
                Some(&state)
            )
            .unwrap(),
            None
        );
        let ExpressionNode::Member(node) = program.expression_table.expression_mut(member) else {
            unreachable!()
        };
        node.selection = if name == "selected" {
            MemberSelection::CollectionMeasure(CollectionMeasure::Capacity)
        } else {
            MemberSelection::CollectionMeasure(CollectionMeasure::Length)
        };
        assert_eq!(
            crate::types::typing_queries::declared_expression_type(&program, owner, member),
            None,
            "an unsupported measure or a noncollection receiver supplies no type"
        );
        let ExpressionNode::Member(node) = program.expression_table.expression_mut(member) else {
            unreachable!()
        };
        node.selection = selected;
    }
}

#[test]
fn a_carrier_generic_domain_retains_each_exact_application() {
    use crate::source_state::types::{TypeConstraintNode, TypeReferenceNode};
    let program = typed(&[
        ("units/domains.omg", GENERIC_DOMAIN),
        (
            "client.omg",
            "use units/domains.omg as units; machine first(value: u32 in |units|::Distance) -> u32 in |units|::Distance { value } machine second(value: u64 in |units|::Distance) -> u64 in |units|::Distance { value } machine repeated(value: u32 in |units|::Distance) -> u32 in |units|::Distance { value }",
        ),
    ]);
    let applied = |name| {
        let machine = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .unwrap();
        let state = program.machine_states(machine).first().unwrap();
        let reference = program.state_parameters(state)[0].type_reference;
        let TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } = program.type_reference_table.type_reference(reference)
        else {
            panic!("the formal keeps its qualification");
        };
        let [TypeConstraintNode::Domain(domain)] =
            program.type_reference_table.constraints(*constraints)
        else {
            panic!("one selected domain application");
        };
        (*base_type, domain)
    };
    let (first_carrier, first) = applied("first");
    let (second_carrier, second) = applied("second");
    let (_, repeated) = applied("repeated");
    assert_eq!(
        first.symbol, second.symbol,
        "one declaration owns the family"
    );
    assert_ne!(
        first.semantic_id, second.semantic_id,
        "membership cannot cross carriers"
    );
    assert_eq!(
        first.semantic_id, repeated.semantic_id,
        "the same application is shared"
    );
    for (carrier, constraint) in [(first_carrier, first), (second_carrier, second)] {
        let arguments = program
            .domain_arguments_for_instance(constraint.symbol, constraint.semantic_id)
            .expect("typing retains the whole declaration application");
        let [applied_carrier] = arguments else {
            panic!("the generic carrier is the family's only coordinate");
        };
        assert_eq!(
            program.package_qualified_type_identity(*applied_carrier),
            program.package_qualified_type_identity(carrier),
        );
        assert!(
            program
                .domain_definition_for_instance(constraint.symbol, constraint.semantic_id)
                .is_none(),
            "typing records no applied theory or checking verdict"
        );
    }
    assert_eq!(
        program
            .domain_type_parameters(&program.domain_definitions()[0])
            .len(),
        1,
        "applying a family does not rewrite its declaration"
    );
}

#[test]
fn a_generic_operator_retains_its_inferred_application_as_an_ordinary_call() {
    use crate::source_state::expression::ExpressionNode;
    let program = typed(&[
        ("units/domains.omg", GENERIC_DOMAIN),
        ("operator.omg", GENERIC_OPERATOR),
        (
            "client.omg",
            "use units/domains.omg as units; machine sum(left: u32 in |units|::Distance, right: u32) -> u32 in |units|::Distance { left + right }",
        ),
    ]);
    let target = program.machine_token_bindings()[0].symbol;
    let calls = program
        .expression_table
        .iter_expressions()
        .filter_map(|(_, node)| match node {
            ExpressionNode::Call(call) if call.target_symbol == target => Some(call),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [call] = calls.as_slice() else {
        panic!("one selected generic operator call: {calls:?}");
    };
    assert!(call.authored_machine_application.is_valid());
    let arguments = program
        .expression_table
        .static_machine_application_arguments(call.authored_machine_application);
    assert_eq!(arguments.len(), 1);
    let caller = program
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "sum")
        .unwrap();
    let state = program.machine_states(caller).first().unwrap();
    assert_eq!(
        program.normalized_type_identity_text(arguments[0].type_reference),
        program.normalized_type_identity_text(program.state_parameters(state)[1].type_reference)
    );
    let application = program
        .expression_table
        .static_machine_application(call.authored_machine_application);
    assert_eq!(application.lexical_owner, caller.symbol);
    assert_eq!(application.registration_operation, target);
    assert_eq!(application.binding_declaration, target);
}

#[test]
fn an_anonymous_operand_cannot_select_a_qualified_generic_operator() {
    use crate::source_state::expression::ExpressionNode;
    for literal in ["1", "1u32"] {
        let client = format!(
            "use units/domains.omg as units; machine sum(right: u32) -> u32 {{ {literal} + right }}"
        );
        let program = typed(&[
            ("units/domains.omg", GENERIC_DOMAIN),
            ("operator.omg", GENERIC_OPERATOR),
            ("client.omg", &client),
        ]);
        let target = program.machine_token_bindings()[0].symbol;
        assert!(!program.expression_table.iter_expressions().any(|(_, node)| matches!(node, ExpressionNode::Call(call) if call.target_symbol == target)),
            "a literal has no Distance qualification");
    }
}

#[test]
fn an_enclosing_cast_reads_a_generic_operators_applied_return() {
    use crate::source_state::expression::ExpressionNode;
    let program = typed(&[
        ("units/domains.omg", GENERIC_DOMAIN),
        ("operator.omg", GENERIC_OPERATOR),
        (
            "client.omg",
            "use units/domains.omg as units; machine sum(left: u32 in |units|::Distance, right: u32) -> u32 { (left + right) as - |units|::Distance }",
        ),
    ]);
    assert!(
        program.deferred_refusals.is_empty(),
        "{:?}",
        program.deferred_refusals
    );
    assert!(program.expression_table.iter_expressions().any(|(_, node)| matches!(node,
        ExpressionNode::Cast(cast) if cast.result_type.is_valid() && matches!(program.expression_table.expression(cast.value), ExpressionNode::Call(_)))));
}

#[test]
fn generic_operator_shapes_match_complete_qualifications_in_both_orders() {
    use crate::source_state::expression::ExpressionNode;
    let declarations = "use units/domains.omg as units;
        public machine + |units|::Distance::both<T [copy]>(left: T in |units|::Distance, right: T in |units|::Distance) -> T in |units|::Distance { left }
        public machine + |units|::Distance::left<T [copy]>(left: T in |units|::Distance, right: T) -> T in |units|::Distance { left }
        public machine + |units|::Distance::right<T [copy]>(left: T, right: T in |units|::Distance) -> T in |units|::Distance { right }";
    // domains.md, "Operands": with no declaration for its exact type, a
    // qualified operand has no builtin operator either, so typing rejects it.
    let unqualified_only = |value: &str, written: &str| {
        Err(format!(
            "builtin operator `+` requires unqualified operands, but `left` has type \
             `{written}` with no declared `+`; strip the domain first, e.g. `(left as {value})`"
        ))
    };
    for (left, right, selected) in [
        (
            "u32 in |units|::Distance",
            "u32 in |units|::Distance",
            Ok(Some("|units|::Distance::both")),
        ),
        (
            "u32 in |units|::Distance",
            "u32",
            Ok(Some("|units|::Distance::left")),
        ),
        (
            "u32",
            "u32 in |units|::Distance",
            Ok(Some("|units|::Distance::right")),
        ),
        (
            "u32 in |units|::Distance & |units|::Other",
            "u32",
            unqualified_only(
                "-|units|::Distance -|units|::Other",
                "u32 in |units|::Distance & |units|::Other",
            ),
        ),
        (
            "u32 in |units|::Distance",
            "u64",
            unqualified_only("-|units|::Distance", "u32 in |units|::Distance"),
        ),
        ("u32", "u32", Ok(None)),
    ] {
        let client = format!(
            "use units/domains.omg as units; machine sum(left: {left}, right: {right}) {{ left + right; }}"
        );
        let checked = checked(&[
            (
                "units/domains.omg",
                "public domain<T> T::Distance; public domain<T> T::Other;",
            ),
            ("operator.omg", declarations),
            ("client.omg", &client),
        ]);
        let selected = match (checked, selected) {
            (Ok(program), Ok(selected)) => (program, selected),
            (Err(error), Err(expected)) => {
                assert_eq!(error, expected, "{left} + {right}");
                continue;
            }
            (checked, expected) => {
                panic!("{left} + {right}: {:?} against {expected:?}", checked.err())
            }
        };
        let (program, selected) = selected;
        let calls = program
            .expression_table
            .iter_expressions()
            .filter_map(|(_, node)| match node {
                ExpressionNode::Call(call)
                    if program
                        .machine_token_bindings()
                        .iter()
                        .any(|binding| binding.symbol == call.target_symbol) =>
                {
                    Some(call.target.as_str())
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(
            calls,
            selected.into_iter().collect::<Vec<_>>(),
            "{left} + {right}"
        );
    }
}

#[test]
fn a_generic_operator_retains_an_inferred_const_argument_with_its_carrier() {
    use crate::source_state::expression::ExpressionNode;
    let program = typed(&[
        ("units/domains.omg", GENERIC_DOMAIN),
        (
            "operator.omg",
            "use units/domains.omg as units; public machine + |units|::Distance::merge<T [copy], const N: u64>(left: T in |units|::Distance, right: [T; N]) -> T in |units|::Distance { left }",
        ),
        (
            "client.omg",
            "use units/domains.omg as units; machine sum(left: u32 in |units|::Distance, right: [u32; 3]) -> u32 in |units|::Distance { left + right }",
        ),
    ]);
    let target = program.machine_token_bindings()[0].symbol;
    let call = program
        .expression_table
        .iter_expressions()
        .find_map(|(_, node)| match node {
            ExpressionNode::Call(call) if call.target_symbol == target => Some(call),
            _ => None,
        })
        .expect("the array shape closes both static arguments");
    let arguments = program
        .expression_table
        .static_machine_application_arguments(call.authored_machine_application);
    assert_eq!(arguments.len(), 2);
    let value =
        crate::source_state::canonical_const_argument_value(&program, arguments[1].type_reference)
            .expect("the inferred array extent retains its typed constant value");
    let expected = application_identity::const_value::CanonicalConstIdentity::integer(
        numeric_literals::LandedIntegerType::U64,
        3u64,
    );
    assert_eq!(value.type_name, expected.type_name);
    assert_eq!(value.encoding, expected.encoding);
}

#[test]
fn unresolved_names_keep_their_occurrences_scope_instead_of_a_global_leaf() {
    use crate::source_state::deferred_refusals::DeferredRequest;
    let refusal = |program: &crate::source_state::TypedTrees| {
        let caller = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "caller")
            .unwrap();
        program
            .deferred_refusal(caller.symbol)
            .map(|row| row.request)
    };
    for extra in [
        "",
        "machine unrelated(ghost: u32) {}",
        "data Other { ghost: u32; }",
    ] {
        let text = format!("machine caller() {{ ghost(); }} {extra}");
        assert_eq!(
            refusal(&typed(&[("client.omg", &text)])),
            Some(DeferredRequest::UndeclaredCallName),
            "{text}"
        );
        let text = format!("machine caller() -> u32 {{ ghost }} {extra}");
        assert_eq!(
            refusal(&typed(&[("client.omg", &text)])),
            Some(DeferredRequest::UndeclaredValueName),
            "{text}"
        );
    }
    let program = typed(&[
        ("client.omg", "machine caller() { ghost(); }"),
        ("elsewhere/ghost.omg", "public machine ghost() {}"),
    ]);
    assert_eq!(refusal(&program), Some(DeferredRequest::UndeclaredCallName));
    let program = typed(&[
        (
            "client.omg",
            "use elsewhere/ghost.omg as elsewhere; machine caller() { |elsewhere|::ghost(); }",
        ),
        ("elsewhere/ghost.omg", "public machine ghost() {}"),
    ]);
    assert_eq!(refusal(&program), None);
    let program = typed(&[(
        "client.omg",
        "machine caller() requires false { ghost(); } machine unrelated(ghost: u32) {}",
    )]);
    assert_eq!(refusal(&program), Some(DeferredRequest::UndeclaredCallName));
    let program = typed(&[(
        "client.omg",
        "machine caller() requires ghost() {} machine unrelated(ghost: u32) {}",
    )]);
    assert_eq!(refusal(&program), Some(DeferredRequest::UndeclaredCallName));
}

#[test]
fn qualified_unknown_names_keep_dependency_and_visibility_scope() {
    use crate::source_state::deferred_refusals::DeferredRequest;
    for spelling in ["ghost", "foreign::ghost"] {
        let text = format!("machine caller() {{ {spelling}(); }}");
        let program = packages(
            &[
                (31, "client.omg", &text),
                (41, "foreign/ghost.omg", "public machine ghost() {}"),
            ],
            &[],
        )
        .unwrap();
        let caller = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "caller")
            .unwrap();
        assert_eq!(
            program
                .deferred_refusal(caller.symbol)
                .map(|row| row.request),
            Some(DeferredRequest::UndeclaredCallName),
            "{spelling}"
        );
    }
}

/// modules.md, "Resolution": case members are not a bare-name resolution
/// step, so a bare case spelling is an ordinary unknown name of its own
/// holder. Whether some carrier anywhere in the forest, visible or not,
/// declares that case does not turn the deferred row into a resolver failure.
#[test]
fn a_bare_case_spelling_stays_an_unknown_name_of_its_holder() {
    use crate::source_state::deferred_refusals::DeferredRequest;
    let client = "machine main() {} machine unused() -> u64 { Missing }";
    let carrier = "public data Choice { case Missing; }";
    let same_source = format!("{client} {carrier}");
    for units in [
        vec![(31, "client.omg", client)],
        vec![
            (31, "client.omg", client),
            (
                41,
                "choice/cases.omg",
                "public data Choice { case Missing; }",
            ),
        ],
        vec![(31, "client.omg", same_source.as_str())],
    ] {
        let program = packages(&units, &[]).unwrap();
        let refusal = |name: &str| {
            let machine = program
                .machines()
                .iter()
                .find(|machine| machine.name.as_str() == name)
                .unwrap();
            program
                .deferred_refusal(machine.symbol)
                .map(|row| row.request)
        };
        assert_eq!(refusal("main"), None, "{units:?}");
        assert_eq!(
            refusal("unused"),
            Some(DeferredRequest::UndeclaredValueName),
            "{units:?}"
        );
    }
}

#[test]
fn selected_operator_is_an_ordinary_call_with_its_exact_source_choice() {
    use crate::declaration_selection::AuthoredDeclarationSelectionKind;
    use crate::declaration_selection::AuthoredDeclarationSelectionTarget;
    use crate::source_state::expression::ExpressionNode;
    let declaration = format!("use units/domains.omg as units; {OPERATOR}");
    let program = typed(&[
        ("units/domains.omg", DOMAIN),
        ("operator.omg", &declaration),
        (
            "client.omg",
            "use units/domains.omg as units; machine original(value: u32 in |units|::Distance) -> u32 in |units|::Distance { value } machine sum(left: u32 in |units|::Distance, right: u32 in |units|::Distance) -> u32 in |units|::Distance { original(left) + right }",
        ),
    ]);
    let target = program.machine_token_bindings()[0].symbol;
    let calls = program
        .expression_table
        .iter_expressions()
        .filter_map(|(_, expression)| match expression {
            ExpressionNode::Call(call) if call.target_symbol == target => Some(call),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [call] = calls.as_slice() else {
        panic!("one selected operator call: {calls:?}");
    };
    let selection = program
        .authored_declaration_selections()
        .get(call.authored_call_selection.unwrap())
        .unwrap();
    assert_eq!(selection.kind(), AuthoredDeclarationSelectionKind::Operator);
    assert!(
        matches!(selection.target(), AuthoredDeclarationSelectionTarget::Resolved(selected) if selected.selected_symbol() == target)
    );
    let [left, right] = program.expression_table.expression_handles(call.arguments) else {
        panic!("two ordered operands");
    };
    assert!(
        matches!(program.expression_table.expression(*left), ExpressionNode::Call(inner) if inner.target.as_str() == "original")
    );
    assert!(matches!(
        program.expression_table.expression(*right),
        ExpressionNode::Name(_)
    ));
}

#[test]
fn named_constants_select_operators_with_their_declared_type() {
    use crate::source_state::expression::ExpressionNode;
    let declaration = format!("use units/domains.omg as units; {OPERATOR}");
    let program = typed(&[
        ("units/domains.omg", DOMAIN),
        ("operator.omg", &declaration),
        (
            "readings/values.omg",
            r"use units/domains.omg as units;
              machine read() -> u32 in |units|::Distance { 4u32 as + |units|::Distance }
              public const SAMPLE: u32 in |units|::Distance = read();",
        ),
        (
            "client.omg",
            r"use units/domains.omg as units; use readings/values.omg as readings;
              machine summed(value: u32 in |units|::Distance) -> u32 in |units|::Distance { |readings|::SAMPLE + value }
              machine reversed(value: u32 in |units|::Distance) -> u32 in |units|::Distance { value + |readings|::SAMPLE }
              machine shadowed(SAMPLE: u32) -> u32 { SAMPLE + 4u32 }",
        ),
    ]);
    let target = program.machine_token_bindings()[0].symbol;
    let owners = crate::source_state::references::collect_program_operand_owners(&program);
    for (name, expected) in [("summed", 1), ("reversed", 1), ("shadowed", 0)] {
        let owner = program
            .machines()
            .iter()
            .find(|m| m.name.as_str() == name)
            .unwrap()
            .symbol;
        let selected = program
            .expression_table
            .iter_expressions()
            .filter(|(id, node)| {
                matches!(node, ExpressionNode::Call(call) if call.target_symbol == target)
                    && owners.expression_owners(*id).any(|found| found == owner)
            })
            .count();
        assert_eq!(selected, expected, "{name}");
    }
}

#[test]
fn imported_domain_operator_keeps_its_exact_home_and_lexical_module() {
    let program = typed(&[
        ("units/domains.omg", "public domain u32::Distance;"),
        (
            "main.omg",
            "use units/domains.omg as units; public machine + |units|::Distance::add(left: u32 in |units|::Distance, right: u32 in |units|::Distance) -> u32 in |units|::Distance { ((left as - |units|::Distance) +% (right as - |units|::Distance)) as + |units|::Distance }",
        ),
    ]);
    let domain = program.domain_definitions().first().unwrap();
    let binding = program.machine_token_bindings().first().unwrap();
    assert_eq!(binding.home_domain, domain.symbol);
    assert!(!program.symbols.symbol_module(binding.symbol).is_valid());
    assert!(domain.semantic_roles.is_empty());
}

#[test]
fn an_enclosing_domain_cast_reads_the_selected_operators_declared_return() {
    use crate::source_state::expression::ExpressionNode;
    let declaration = format!("use units/domains.omg as units; {OPERATOR}");
    let program = typed(&[
        ("units/domains.omg", DOMAIN),
        ("operator.omg", &declaration),
        (
            "client.omg",
            "use units/domains.omg as units; machine sum(left: u32 in |units|::Distance, right: u32 in |units|::Distance) -> u32 { (left + right) as - |units|::Distance }",
        ),
    ]);
    assert!(
        program.deferred_refusals.is_empty(),
        "{:?}",
        program.deferred_refusals
    );
    let target = program.machine_token_bindings()[0].symbol;
    assert!(program.expression_table.iter_expressions().any(|(_, node)| {
        matches!(node, ExpressionNode::Cast(cast) if cast.result_type.is_valid()
            && matches!(program.expression_table.expression(cast.value), ExpressionNode::Call(call) if call.target_symbol == target))
    }));
}

#[test]
fn operator_can_be_declared_beside_the_domain_or_in_another_owning_module() {
    for declaration in [
        format!("{DOMAIN} {LOCAL_OPERATOR}"),
        format!("use units/domains.omg as units; {OPERATOR}"),
    ] {
        let units = if declaration.starts_with(DOMAIN) {
            vec![("units/domains.omg", declaration.as_str())]
        } else {
            vec![
                ("units/domains.omg", DOMAIN),
                ("operations/operators.omg", declaration.as_str()),
            ]
        };
        let program = typed(&units);
        assert_eq!(
            program.machine_token_bindings()[0].home_domain,
            program.domain_definitions()[0].symbol
        );
    }
}

#[test]
fn unknown_and_mismatched_homes_reject_without_any_operator_use() {
    let unknown = format!(
        "use units/domains.omg as units; {}",
        OPERATOR.replace("Distance::add", "Missing::add")
    );
    let error = checked(&[("units/domains.omg", DOMAIN), ("main.omg", &unknown)])
        .err()
        .unwrap();
    assert!(error.contains("Missing"), "{error}");

    let ambiguous = format!(
        "use one/domain.omg as units; use two/domain.omg as two; {}",
        OPERATOR.replace("in |units|::Distance", "in |two|::Distance")
    );
    assert!(
        checked(&[
            ("one/domain.omg", "public domain u32::Distance;"),
            ("two/domain.omg", "public domain u32::Distance;"),
            ("main.omg", &ambiguous),
        ])
        .is_err()
    );
}

#[test]
fn foreign_package_cannot_declare_the_imported_domains_operator() {
    let declaration = format!("use {{dep}}/units/domains.omg as units; {OPERATOR}");
    let error = packages(
        &[
            (31, "units/domains.omg", DOMAIN),
            (32, "main.omg", &declaration),
        ],
        &[(32, "dep", 31)],
    )
    .err()
    .unwrap();
    assert!(error.contains("foreign home domain"), "{error}");
}

#[test]
fn duplicate_shapes_across_owning_modules_reject_without_a_use() {
    let first = format!("use units/domains.omg as units; {OPERATOR}");
    let second = format!(
        "use units/domains.omg as units; {}",
        OPERATOR.replace("Distance::add", "Distance::another")
    );
    let error = checked_diagnostic(&[
        ("units/domains.omg", DOMAIN),
        ("first/operator.omg", &first),
        ("second/operator.omg", &second),
    ])
    .err()
    .unwrap();
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::ResolutionRefusalKind::DuplicateOperatorBinding.into()),
        "{error:?}"
    );
}

#[test]
fn a_domain_home_must_participate_in_the_operand_tuple() {
    let declaration = "use units/domains.omg as units; machine + |units|::Distance::add(left: u32, right: u32) -> u32 { left +% right }";
    let error = checked_diagnostic(&[("units/domains.omg", DOMAIN), ("main.omg", declaration)])
        .err()
        .unwrap();
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::ResolutionRefusalKind::MissingOperatorDomainHome.into()),
        "{error:?}"
    );
}

#[test]
fn anonymous_arithmetic_does_not_choose_between_unrelated_domain_families() {
    use crate::source_state::expression::ExpressionNode;
    let declaration = format!(
        "use units/domains.omg as units; {OPERATOR} {}",
        OPERATOR.replace("Distance", "Span")
    );
    let program = typed(&[
        (
            "units/domains.omg",
            "public domain u32::Distance; public domain u32::Span;",
        ),
        ("operator.omg", &declaration),
        (
            "client.omg",
            "machine sum() -> u32 { 2 + 3 } machine difference() -> f64 { 0.0 - 1.57079632679489656 }",
        ),
    ]);
    assert!(program.expression_table.iter_expressions().any(|(_, expression)| {
        matches!(expression, ExpressionNode::Binary(binary) if matches!(program.expression_table.expression(binary.left), ExpressionNode::Integer(_)))
    }));
}

#[test]
fn body_imports_belong_to_the_declaring_file() {
    use crate::source_state::expression::ExpressionNode;
    let body = "machine + |units|::Distance::add(left: u32 in |units|::Distance, right: u32 in |units|::Distance) -> u32 in |units|::Distance { |helpers|::helper((left as - |units|::Distance) +% (right as - |units|::Distance)) as + |units|::Distance }";
    let own_import =
        format!("use units/domains.omg as units; use helpers/helper.omg as helpers; {body}");
    let borrowed_import = format!("use units/domains.omg as units; {body}");
    let domain = "use helpers/helper.omg as helpers; public domain u32::Distance;";
    let helpers = "public machine helper(value: u32) -> u32 { value }";
    let own = typed(&[
        ("units/domains.omg", domain),
        ("helpers/helper.omg", helpers),
        ("main.omg", &own_import),
    ]);
    let borrowed = typed(&[
        ("units/domains.omg", domain),
        ("helpers/helper.omg", helpers),
        ("main.omg", &borrowed_import),
    ]);
    let targets = |program: &crate::source_state::TypedTrees| {
        program
            .expression_table
            .iter_expressions()
            .filter_map(|(_, node)| match node {
                ExpressionNode::Call(call) if call.target.as_str().ends_with("helper") => {
                    Some(call.target_symbol)
                }
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let own_targets = targets(&own);
    assert!(!own_targets.is_empty());
    assert!(
        own_targets.iter().all(|target| target.is_valid()),
        "{own_targets:?}"
    );
    let borrowed_targets = targets(&borrowed);
    assert!(!borrowed_targets.is_empty());
    assert!(
        borrowed_targets.iter().all(|target| !target.is_valid()),
        "association borrowed another file's imports"
    );
}

#[test]
fn domain_family_discovery_preserves_visibility_without_importing_its_module() {
    use language_core::operator_spelling::OperatorSpelling;
    for (public, expected) in [(true, 1), (false, 0)] {
        let declaration = format!(
            "use units/domains.omg as units; {} {}",
            if public {
                OPERATOR.to_owned()
            } else {
                OPERATOR.replacen("public ", "", 1)
            },
            OPERATOR.replace("Distance", "Span"),
        );
        let program = packages(&[
            (31, "units/domains.omg", "public domain u32::Distance; public domain u32::Span;"),
            (31, "operations/operators.omg", &declaration),
            (32, "client.omg", "use {dep}/units/domains.omg as units; machine sum(left: u32 in |units|::Distance, right: u32 in |units|::Distance) -> u32 in |units|::Distance { left }"),
        ], &[(32, "dep", 31)]).unwrap();
        let binding = &program.machine_token_bindings()[0];
        let caller = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "sum")
            .unwrap();
        let entry = program.machine_states(caller).first().unwrap();
        let operands = program
            .state_parameters(entry)
            .iter()
            .map(|parameter| Some(parameter.type_reference))
            .collect::<Vec<_>>();
        let at = program
            .symbols
            .symbol_provenance_source_span(caller.symbol)
            .unwrap();
        let candidates = crate::source_state::operator::resolve_spelling_for_operands(
            &program,
            OperatorSpelling::Add,
            &operands,
            at,
        );
        assert_eq!(candidates.len(), expected, "public={public}");
        if let Some(selected) = candidates.first() {
            assert_eq!(selected.operator.symbol, binding.symbol);
            assert_eq!(selected.domain.unwrap().symbol, binding.home_domain);
        }
    }
}

#[test]
fn the_typed_generic_bound_decides_if_a_local_name_conflicts() {
    for body in [
        "machine pick<const current: u32>(sample: u32) -> u32 { match sample { current -> current, _ -> 0u32 } }",
        "machine pick<const current: u32>(sample: u32) -> u32 { let current: u32 = sample; current }",
        "machine pick<const current: u32>(current: u32) -> u32 { current }",
        "machine pick<const current: u32>(sample: u32) -> u32 { transition (sample, sample) { (current, _) -> current, _ -> 0u32 } }",
        "data Reading { value: u32; } machine pick<const current: u32>(reading: Reading) -> u32 { match reading { Reading { value as current } -> current } }",
    ] {
        let negative = format!(
            "data Bound = u32; {}",
            body.replace("const current: u32", "const current: Bound")
        );
        let error = checked_diagnostic(&[("main.omg", &negative)]).unwrap_err();
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Typing(
                diagnostics::TypingRefusalKind::StaticValueNameConflict,
            )),
            "{error:?}"
        );
        assert!(error.source_span.is_some());
    }
    checked(&[(
        "main.omg",
        "machine pick<current>(sample: u32) -> u32 { let current: u32 = sample; current }",
    )])
    .unwrap();
    for bound in ["|proof|::Type<0>", "Sort"] {
        let positive = format!(
            "use {{omega}}/language/core/proof/foundation.omg as proof; data Sort = |proof|::Type<0>; machine pick<const current: {bound}>(sample: u32) -> u32 {{ let current: u32 = sample; current }}"
        );
        packages(
            &[
                (
                    0,
                    "proof/foundation.omg",
                    include_str!(concat!(
                        env!("CARGO_MANIFEST_DIR"),
                        "/../../../../../../../source/library/core/proof/foundation.omg"
                    )),
                ),
                (31, "main.omg", &positive),
            ],
            &[],
        )
        .unwrap();
    }
}

#[test]
fn an_inherited_operator_keeps_its_supplied_operand_domain() {
    use crate::declaration_selection::AuthoredDeclarationSelectionKind;
    use crate::source_state::expression::ExpressionNode;

    let program = typed(&[(
        "main.omg",
        r#"
domain u32::Measure;
data Meter [copy] { raw: u32; }
trait Arithmetic<Left> { machine + sum(left: Left, right: Meter) -> Meter; }
trait Advanced<T>: Arithmetic<T> {}
machine qualified<const Record: Advanced<u32 in Measure>>(left: u32 in Measure, right: Meter) -> Meter { left + right }
machine plain<const Record: Advanced<u32 in Measure>>(left: u32, right: Meter) -> Meter { left + right }
"#,
    )]);
    let owners = program
        .expression_table
        .iter_backing_expressions()
        .filter_map(|(_, node)| {
            let ExpressionNode::Call(call) = node else {
                return None;
            };
            let selection = program
                .authored_declaration_selections()
                .get(call.authored_call_selection?)?;
            if selection.kind() != AuthoredDeclarationSelectionKind::Operator
                || call.target.as_str() != "sum"
            {
                return None;
            }
            let application = program
                .expression_table
                .static_machine_application(call.authored_machine_application);
            program
                .machine_by_own_or_state_symbol(application.lexical_owner)
                .map(|machine| machine.name.as_str())
        })
        .collect::<Vec<_>>();
    assert_eq!(owners, ["qualified"]);
}

#[test]
fn a_trait_token_keeps_the_application_of_the_equivalent_named_member() {
    use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
    use crate::source_state::expression::ExpressionNode;

    let source = r#"
data Meter [copy] { raw: u32; }
data Tick [copy] { raw: u32; }
data Operand<L, R> [copy] { left: L; right: R; }
data Pair<T> [copy] { first: T; second: T; }
trait Arithmetic<Out, Left> { machine + sum<Right>(left: Operand<Left, Right>, right: Right) -> Out; }
trait Advanced<T>: Arithmetic<Pair<T>, T> {}
machine use_pair<const Chosen: Arithmetic<Pair<Meter>, Meter>>(left: Operand<Meter, Tick>, right: Tick) -> Pair<Meter> {
    let named: Pair<Meter> = Chosen::sum::<Tick>(left, right);
    left + right
}
"#;
    for binder in [
        "const Chosen: Arithmetic<Pair<Meter>, Meter>",
        "const Chosen: Advanced<Meter>",
    ] {
        let input = source.replace("const Chosen: Arithmetic<Pair<Meter>, Meter>", binder);
        let program = typed(&[("main.omg", &input)]);
        let table = &program.expression_table;
        let find = |kind| {
            table
                .iter_backing_expressions()
                .find_map(|(handle, node)| {
                    let ExpressionNode::Call(call) = node else {
                        return None;
                    };
                    let selection = program
                        .authored_declaration_selections()
                        .get(call.authored_call_selection?)?;
                    (selection.kind() == kind && call.target.as_str() == "sum")
                        .then_some((handle, call))
                })
                .unwrap()
        };
        let (named_handle, named) = find(Kind::Call);
        let (operator_handle, operator) = find(Kind::Operator);
        assert_eq!(
            table.name_path_node(operator.receiver).unwrap().symbol,
            table.name_path_node(named.receiver).unwrap().symbol
        );
        assert_eq!(operator.target_symbol, named.target_symbol);
        assert_eq!(operator.authored_call_binding, named.authored_call_binding);
        assert_eq!(table.expression_handles(operator.arguments).len(), 2);
        assert_eq!(
            table.constructed_value_type_reference(operator_handle),
            table.constructed_value_type_reference(named_handle)
        );
        for call in [operator, named] {
            let [argument] = call.machine_arguments.as_ref() else {
                panic!("expected one inferred member argument")
            };
            assert_eq!(
                program.display_type_reference_with_constraints(argument.type_reference),
                "Tick"
            );
            let application = table.static_machine_application(call.authored_machine_application);
            assert_eq!(application.registration_operation, call.target_symbol);
            let caller = program
                .machine_by_own_or_state_symbol(application.lexical_owner)
                .unwrap();
            assert_eq!(caller.name.as_str(), "use_pair");
            let receiver = table.name_path_node(call.receiver).unwrap().symbol;
            let requirement = program
                .static_record_bound_requirement(
                    application.lexical_owner,
                    receiver,
                    call.target_symbol,
                )
                .unwrap()
                .or_else(|| {
                    program
                        .evidence_bound_requirement(
                            application.lexical_owner,
                            receiver,
                            call.target_symbol,
                        )
                        .unwrap()
                })
                .unwrap();
            let result = requirement
                .application
                .type_identity(&program, requirement.signature.return_type);
            let expected = program.machine_states(caller).first().unwrap().return_type;
            assert_eq!(result, program.normalized_type_identity(expected));
        }
    }
}

#[test]
fn two_applicable_static_binders_do_not_select_one_trait_token() {
    let source = r#"
data Meter [copy] { raw: u32; }
trait Arithmetic { machine + sum(left: Meter, right: Meter) -> u32; }
machine use_pair<const First: Arithmetic, const Second: Arithmetic>(left: Meter, right: Meter) -> u32 {
    left + right
}
"#;
    let error = checked_diagnostic(&[("main.omg", source)])
        .expect_err("two binders cannot supply one token");
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            diagnostics::TypingRefusalKind::OperatorAmbiguous
        )),
        "{error:?}"
    );
    let span = error.source_span.expect("operator span").span;
    assert_eq!(&source[span.start..span.end], "+");
}

#[test]
fn a_trait_index_borrows_the_collection_of_its_applicable_binder() {
    use crate::source_state::expression::ExpressionNode;
    let program = typed(&[(
        "main.omg",
        r#"
data Meter [copy] { raw: u32; }
data Other [copy] { raw: u32; }
trait Lookup<T> { machine [] at(collection: @T, index: u64) -> u32; }
machine select<const Chosen: Lookup<Meter>, const Wrong: Lookup<Other>>(collection: Meter, index: u64) -> u32 {
    collection[index]
}
"#,
    )]);
    let table = &program.expression_table;
    let call = table
        .iter_backing_expressions()
        .find_map(|(_, node)| {
            let ExpressionNode::Call(call) = node else {
                return None;
            };
            (call.target.as_str() == "at").then_some(call)
        })
        .unwrap();
    let receiver = table.name_path_node(call.receiver).unwrap();
    assert_eq!(program.symbols.name(receiver.symbol), "Chosen");
    let actuals = table.expression_handles(call.arguments);
    let ExpressionNode::Borrow(loan) = table.expression(actuals[0]) else {
        panic!("missing shared collection borrow")
    };
    assert_eq!(loan.access, language_core::ReferenceAccess::Shared);
    assert_eq!(
        program
            .symbols
            .name(table.name_path_node(loan.target).unwrap().symbol),
        "collection"
    );
}

#[test]
fn operator_independent_domain_composition_accepts_multiple_owners_and_requires_exact_match() {
    use crate::source_state::expression::ExpressionNode;
    let domains = r#"
        public domain u32::Meters requires self >= 0;
        public domain u32::Frame requires self >= 0;
        public machine + u32::Meters::add(left: u32 in Meters, right: u32 in Meters) -> u32 in Meters {
            ((left as -Meters) + (right as -Meters)) as +Meters
        }
        public machine * u32::Frame::scale(left: u32 in Frame, right: u32 in Frame) -> u32 in Frame {
            ((left as -Frame) * (right as -Frame)) as +Frame
        }
        public machine + u32::Frame::add_frame(left: u32 in Frame, right: u32 in Frame) -> u32 in Frame {
            ((left as -Frame) + (right as -Frame)) as +Frame
        }
    "#;
    let comparison = r#"
        public machine > u32::Frame::greater(left: u32 in Frame, right: u32) -> bool {
            (left as -Frame) > right
        }
    "#;
    let store_and_pass = r#"
        data Reading [copy] {
            value: u32 in Meters & Frame;
        }
        machine forward(input: u32 in Meters & Frame) -> u32 in Meters & Frame {
            let held: Reading = Reading { value: input };
            held.value
        }
    "#;

    // Storing and passing a value with two operator-owning qualifications works
    // before and after adding a comparison operator to one of them.
    for extra in ["", comparison] {
        let source = format!("{domains}\n{extra}\n{store_and_pass}");
        let program = typed(&[("units.omg", &source)]);
        assert!(
            program.deferred_refusals.is_empty(),
            "{:?}",
            program.deferred_refusals
        );
    }

    // Without an exact combined `+` declaration, adding `u32 in Meters & Frame`
    // rejects even though both `Meters` and `Frame` own `+`.
    let missing_combined = format!(
        "{domains}\n{comparison}\n\
         machine combine(left: u32 in Meters & Frame, right: u32 in Meters & Frame) -> u32 in Meters & Frame {{ left + right }}\n"
    );
    let error = checked_diagnostic(&[("units.omg", &missing_combined)])
        .expect_err("missing exact combined operator must reject");
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::TypingRefusalKind::OperatorQualifiedBuiltinOperand.into()),
        "{error:?}"
    );

    // Adding `>` on `Frame` does not apply to `u32 in Meters & Frame`.
    let missing_comparison = format!(
        "{domains}\n{comparison}\n\
         machine check_gt(left: u32 in Meters & Frame, right: u32) -> bool {{ left > right }}\n"
    );
    let error = checked_diagnostic(&[("units.omg", &missing_comparison)])
        .expect_err("single-domain comparison must not apply to combined qualification");
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::TypingRefusalKind::OperatorQualifiedBuiltinOperand.into()),
        "{error:?}"
    );

    // With an exact combined declaration, `left + right` selects that exact machine.
    let with_combined = format!(
        "{domains}\n{comparison}\n\
         public machine + u32::Meters::add_in_frame(left: u32 in Meters & Frame, right: u32 in Meters & Frame) -> u32 in Meters & Frame {{\n\
             ((left as -Meters -Frame) + (right as -Meters -Frame)) as +Meters +Frame\n\
         }}\n\
         machine combine(left: u32 in Meters & Frame, right: u32 in Meters & Frame) -> u32 in Meters & Frame {{ left + right }}\n"
    );
    let program = typed(&[("units.omg", &with_combined)]);
    assert!(
        program.deferred_refusals.is_empty(),
        "{:?}",
        program.deferred_refusals
    );
    let expected_target = program
        .machines()
        .iter()
        .find(|machine| machine.name.as_str().ends_with("add_in_frame"))
        .expect("combined operator machine")
        .symbol;
    let combine = program
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "combine")
        .unwrap()
        .symbol;
    let owners = crate::source_state::references::collect_program_operand_owners(&program);
    let selected_combined = program
        .expression_table
        .iter_expressions()
        .any(|(id, node)| {
            matches!(node, ExpressionNode::Call(call) if call.target_symbol == expected_target)
                && owners.expression_owners(id).any(|owner| owner == combine)
        });
    assert!(
        selected_combined,
        "combined qualification must select the exact combined operator"
    );
}

// A boundary trait's token-bearing requirement is the operator slot its
// Build-selected provider supplies: `a == b` selects that requirement as
// `Comparison::equal(a, b)` does, and two such slots for one operand tuple
// leave the token ambiguous.
#[test]
fn a_boundary_trait_token_selects_its_requirement() {
    use crate::source_state::expression::ExpressionNode;

    let source = r#"
domain i32::Compared;
boundary trait Comparison {
    machine == equal(left: i32 in Compared, right: i32 in Compared) -> bool reaches none;
}
machine same(left: i32 in Compared, right: i32 in Compared) -> bool { left == right }
"#;
    let program = typed(&[("main.omg", source)]);
    let targets = program
        .expression_table
        .iter_backing_expressions()
        .filter_map(|(_, node)| match node {
            ExpressionNode::Call(call) => Some(call.target.as_str().to_owned()),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(targets, ["equal"]);

    let twice = source.replace(
        "machine same",
        "boundary trait Other {\n    machine == other(left: i32 in Compared, right: i32 in Compared) -> bool reaches none;\n}\nmachine same",
    );
    let error = checked_diagnostic(&[("main.omg", &twice)])
        .expect_err("two boundary slots cannot supply one token");
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::RefusalKind::Typing(
            diagnostics::TypingRefusalKind::OperatorAmbiguous
        )),
        "{error:?}"
    );
}

#[test]
fn nonexistent_trait_and_block_calls_record_undeclared_call_name() {
    use crate::source_state::deferred_refusals::DeferredRequest;

    let refusal = |program: &crate::source_state::TypedTrees, name: &str| {
        let caller = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .unwrap();
        program
            .deferred_refusal(caller.symbol)
            .map(|row| row.request)
    };

    let boundary_module = r#"
public boundary trait ProcessExit {
    machine exit_process(return_code: i32) reaches ProcessExit;
}
"#;
    let client = r#"
use host/process_exit.omg as process_exit;

trait RegularService {
    machine ping(code: u8);
}

trait OverloadedService {
    machine send(value: u32);
    machine send(value: u64);
}

machine valid_transition(flag: bool) reaches |process_exit|::ProcessExit {
    transition flag {
        true -> {
            |process_exit|::ProcessExit::exit_process(0i32);
        },
        false -> {}
    }
}

machine missing_boundary_statement() {
    |process_exit|::ProcessExit::exit(0u8);
}

machine missing_boundary_transition(flag: bool) {
    transition flag {
        true -> {
            |process_exit|::ProcessExit::exit(0u8);
        },
        false -> {}
    }
}

machine missing_boundary_match(flag: bool) -> u8 {
    match flag {
        true -> {
            |process_exit|::ProcessExit::exit(0u8);
            1u8
        },
        false -> 0u8
    }
}

machine missing_trait_transition(flag: bool) {
    transition flag {
        true -> {
            RegularService::nonexistent(0u8);
        },
        false -> {}
    }
}

machine missing_bare_transition(flag: bool) {
    transition flag {
        true -> {
            no_such_machine();
        },
        false -> {}
    }
}

machine overloaded_trait_mismatch(flag: bool) {
    transition flag {
        true -> {
            OverloadedService::send(flag);
        },
        false -> {}
    }
}
"#;

    let program = typed(&[
        ("host/process_exit.omg", boundary_module),
        ("client.omg", client),
    ]);
    assert_eq!(refusal(&program, "valid_transition"), None);
    for missing_caller in [
        "missing_boundary_statement",
        "missing_boundary_transition",
        "missing_boundary_match",
        "missing_trait_transition",
        "missing_bare_transition",
    ] {
        assert_eq!(
            refusal(&program, missing_caller),
            Some(DeferredRequest::UndeclaredCallName),
            "{missing_caller}"
        );
    }
    assert_eq!(
        refusal(&program, "overloaded_trait_mismatch"),
        Some(DeferredRequest::UnresolvedCallTarget),
        "overloaded trait call with incompatible argument stays unresolved rather than undeclared"
    );
}
