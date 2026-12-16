use super::declarations::Declarations;
use super::questions::Questions;
use super::*;
use crate::source_state::references::StaticArgumentRole;
use application_identity::type_identity::encoding::callable_declaration_path;
use diagnostics::{CheckingRefusalKind, PublicationRefusalKind, RefusalKind};
use numerics::intrinsics::CoreIntegerOperatorSignature;
use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
use semantic_vocabulary::source_selections::{SelectionJoin, SelectionPurpose, SelectionReference};
use semantic_vocabulary::{CallableInvocationSite, ContractId, InvocationSite};
use symbols::SymbolKind;
use terminal_psi::OperationKind;

mod symbol_rows_tests {
    use super::*;

    #[test]
    fn fixed_kernel_references_keep_their_slots_without_authored_provenance() {
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{FixedCoreDeclaration, SymbolNameRef};
        let mut builder = SymbolTableBuilder::default();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            crate::source_symbols::builtin_type_symbols()
                .into_iter()
                .chain(crate::source_symbols::builtin_function_symbols())
                .chain(crate::source_symbols::fixed_core_declaration_symbols())
                .chain([(
                    SymbolKind::MathematicalDefinition,
                    SymbolNameRef::Static("core::Identity"),
                )]),
        );
        let counterfeit = children.handle_at(children.count() - 1);
        let symbols = builder.finish();
        let mut entries = vec![SourceFreeSymbolEntry {
            symbol: counterfeit,
            kind: SymbolKind::MathematicalDefinition,
            parent: root,
            generated_from: SymbolHandle::invalid(),
            name: "core::Identity".into(),
            display_path: "core::Identity".into(),
            span: None,
            file: None,
            custody: DeclarationCustody::UnownedUser,
            hermetic_identity: "core::Identity".into(),
        }];
        let mut builtin_intrinsics = Vec::new();
        for declaration in FixedCoreDeclaration::ALL {
            let symbol = symbols.fixed_core_declaration_symbol(declaration).unwrap();
            entries.push(SourceFreeSymbolEntry {
                symbol,
                kind: SymbolKind::MathematicalDefinition,
                parent: root,
                generated_from: SymbolHandle::invalid(),
                name: symbols.name(symbol).to_owned(),
                display_path: symbols.display_path(symbol, "::"),
                span: None,
                file: None,
                custody: DeclarationCustody::Toolchain,
                hermetic_identity: String::new(),
            });
            let ordinal = u8::try_from(declaration.ordinal()).unwrap();
            let identity =
                super::declarations::intrinsic_identity(&ordinal, "fixed-core-declaration-v1:")
                    .unwrap();
            builtin_intrinsics.push((symbol, identity));
        }
        let arena_len = entries
            .iter()
            .map(|entry| entry.symbol.arena_index() as usize + 1)
            .max()
            .unwrap_or(0);
        let context = SourceFreeSelectionContext {
            arena_len,
            symbols: entries,
            package_bindings: Vec::new(),
            package_witness_scopes: Vec::new(),
            builtin_intrinsics,
        };
        let mut declarations = Declarations::detached(&context);
        let mut output = SelectionQuestions::default();
        let mut identities = Vec::new();
        for declaration in FixedCoreDeclaration::ALL {
            let symbol = symbols.fixed_core_declaration_symbol(declaration).unwrap();
            let selected = declarations
                .symbol_reference(
                    &mut output,
                    root,
                    symbol,
                    StaticArgumentRole::ValueDependency,
                )
                .unwrap();
            let SelectionReference::Intrinsic { identity } = &selected else {
                panic!("fixed vocabulary became an authored declaration");
            };
            assert!(identity.starts_with("fixed-core-declaration-v1:"));
            assert!(!identities.contains(identity));
            identities.push(identity.clone());
            assert_eq!(
                declarations
                    .symbol_reference(
                        &mut output,
                        root,
                        symbol,
                        StaticArgumentRole::ValueDependency
                    )
                    .unwrap(),
                selected
            );
            let stale = SymbolHandle::from_parts(symbol.arena_index(), symbol.generation() + 1);
            assert!(
                declarations
                    .symbol_reference(
                        &mut output,
                        root,
                        stale,
                        StaticArgumentRole::ValueDependency
                    )
                    .is_err()
            );
        }
        let error = declarations
            .symbol_reference(
                &mut output,
                root,
                counterfeit,
                StaticArgumentRole::ValueDependency,
            )
            .unwrap_err();
        assert_eq!(
            error.refusal_kind,
            Some(RefusalKind::Publication(
                PublicationRefusalKind::DeclarationSelectionMissingProvenance
            )),
            "{error:?}"
        );
        assert!(declarations.sources.is_empty());
        assert!(output.declarations.is_empty());
    }

    #[test]
    fn source_declaration_rows_keep_symbol_generations_and_arena_bounds() {
        let original = SymbolHandle::from_parts(1, 1);
        let replacement = SymbolHandle::from_parts(1, 2);
        let mut rows = SymbolRows::new(2);
        rows.insert(original, "declared identity").unwrap();
        assert_eq!(rows.get(&original), Some(&"declared identity"));
        assert_eq!(rows.get(&replacement), None);
        assert!(rows.insert(replacement, "other identity").is_err());
        assert_eq!(rows.get(&original), Some(&"declared identity"));
        assert!(
            rows.insert(SymbolHandle::from_parts(3, 1), "outside")
                .is_err()
        );
        assert_eq!(rows.rows.len(), 1);
    }
}

mod invocation_tests {
    use super::*;
    use std::sync::Arc;

    /// Prepare the source's selection packet and require that it validates.
    fn validated(source: &AcceptedTerminalSource) -> PreparedSelections {
        let prepared = prepare(source, source.module(), None).unwrap();
        psi_authorization::selection_questions::validate_selection_questions(
            source.module(),
            &prepared.questions,
        )
        .unwrap();
        prepared
    }

    /// A declared call through a public requirement header: caller, operation,
    /// header and selected callee.
    type RequirementCall = (
        MachineId,
        semantic_vocabulary::OperationId,
        ContractId,
        TargetMachineCallable,
    );

    fn requirement_calls(module: &TerminalModule) -> Vec<RequirementCall> {
        module
            .machines
            .iter()
            .flat_map(|machine| {
                machine.operations().filter_map(move |operation| {
                    let call = operation.declared_invocation()?;
                    Some((
                        machine.id,
                        operation.id,
                        call.required_contract?,
                        call.callee,
                    ))
                })
            })
            .collect()
    }

    /// The call's typed origin and the selection the checker retained for it.
    fn retained_requirement(
        source: &AcceptedTerminalSource,
        (caller, operation, header, target): RequirementCall,
    ) -> (
        crate::source_state::SourceCallCorrespondence,
        &terminal_check_tables::program::Selected,
    ) {
        let TargetMachineCallable::Machine(body) = target else {
            panic!("the requirement call has a checked machine body");
        };
        let origin = Questions::new(source.selection_view(), source.module())
            .unwrap()
            .typed_origin(caller, InvocationSite::Operation(operation))
            .unwrap();
        let retained = source
            .closure()
            .elaboration()
            .selections
            .iter()
            .find(|selection| {
                (
                    selection.caller,
                    selection.required_contract,
                    selection.implementation,
                ) == (origin.source_member, Some(header), body)
            })
            .unwrap();
        (origin, retained)
    }

    /// Retain the call against `changed` in place of its checked selection.
    fn refuse_changed_requirement(
        source: &AcceptedTerminalSource,
        (caller, operation, header, target): RequirementCall,
        changed: &terminal_check_tables::program::Selected,
    ) -> Diagnostic {
        let mut questions = Questions::new(source.selection_view(), source.module()).unwrap();
        questions
            .requirements
            .insert((changed.caller, header, changed.implementation), changed);
        questions
            .retain_invocation(
                caller,
                InvocationSite::Operation(operation),
                semantic_vocabulary::source_selections::SelectionCallTarget::Declared(target),
                Some(header),
            )
            .unwrap_err()
    }

    fn named_calls() -> AcceptedTerminalSource {
        const TEXT: &str = r#"
trait FirstRequirement {
    machine pick(value: u64) -> u64 reaches none;
}
First satisfies FirstRequirement {
    machine pick(value: u64) -> u64 { value }
}
trait SecondRequirement {
    machine pick(value: u64) -> u64 reaches none;
}
Second satisfies SecondRequirement {
    machine pick(value: u64) -> u64 { value }
}
machine entry() -> u64 {
    let first: u64 = First::pick(7);
    let repeated: u64 = First::pick(first);
    Second::pick(repeated)
}
"#;
        accepted_source(TEXT, &[])
    }

    #[test]
    fn layout_arithmetic_proved_by_a_guard_needs_its_seal_on_receipt() {
        use terminal_codec::{
            CanonicalTerminalArtifact, CanonicalTerminalArtifactError, CodecError,
        };
        let program = accepted_source_with_publication(
            r#"
data Cell { value: u32; }
machine entry(bytes: u64) -> u64 {
    transition bytes <= size_of::<[Cell; 1]>() {
        true -> size_of::<[Cell; 1]>() - bytes,
        false -> 0u64
    }
}
"#,
            &[],
            terminal_codec::TerminalPublication::Portable,
        );
        let artifact = program
            .prepare_publication(None)
            .unwrap()
            .publish(&mut Default::default())
            .unwrap()
            .into_portable_publication()
            .unwrap();
        let bytes = artifact.to_bytes();
        let recovered = CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
        assert_eq!(recovered.to_bytes(), bytes);

        let stripped = CanonicalTerminalArtifact::from_closed_parts(
            recovered.closed_module().clone(),
            recovered.optimization().clone(),
            None,
        )
        .unwrap()
        .with_publication(recovered.publication_metadata().cloned().unwrap(), None)
        .unwrap();
        assert!(matches!(
            CanonicalTerminalArtifact::from_bytes(&stripped.to_bytes()),
            Err(CanonicalTerminalArtifactError::Semantic(
                CodecError::MalformedStructuralFoundation(
                    "arithmetic operation lost its exact pending target range"
                )
            ))
        ));
    }

    #[test]
    fn an_applied_record_keeps_its_value_for_both_binder_spellings() {
        let program = accepted_source_with_publication(
            r#"
trait Arithmetic<T> { machine id(x: T) -> T; }
trait Advanced<U>: Arithmetic<U> {}
Selected satisfies Advanced<u8> { machine id(x: u8) -> u8 { x } }
machine via<const C: Advanced<u8>>(x: u8) -> u8 { C::id(x) }
machine typed<const R: Advanced<u8>>(x: u8) -> u8 { R::id(x) }
machine entry() -> u8 { typed::<Selected>(via::<Selected>(7u8)) }
"#,
            &[],
            terminal_codec::TerminalPublication::Portable,
        );
        let artifact = program
            .prepare_publication(None)
            .unwrap()
            .publish(&mut Default::default())
            .unwrap()
            .into_portable_publication()
            .unwrap();
        let recovered =
            terminal_codec::CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes()).unwrap();
        let record_arguments = recovered
            .view()
            .module()
            .machines
            .iter()
            .filter_map(|machine| {
                let application = machine.closed_reach_application.as_ref()?;
                let [terminal_psi::ClosedReachParameter::Const { argument }] =
                    application.telescope.as_slice()
                else {
                    return None;
                };
                Some(argument)
            })
            .collect::<Vec<_>>();
        let [legacy, typed] = record_arguments.as_slice() else {
            panic!("expected the two closed record arguments");
        };
        assert_eq!(legacy, typed);
        assert!(matches!(
            typed.decode_encoding(),
            Some(application_identity::const_value::DecodedCanonicalConstValue::Record { .. })
        ));
    }

    fn accepted_source(text: &str, metadata_names: &[&str]) -> AcceptedTerminalSource {
        accepted_source_with_core(text, metadata_names, &[])
    }

    fn accepted_source_with_publication(
        text: &str,
        metadata_names: &[&str],
        publication: terminal_codec::TerminalPublication,
    ) -> AcceptedTerminalSource {
        accepted_source_with_inputs(text, metadata_names, &[], publication)
    }

    fn accepted_source_with_core(
        text: &str,
        metadata_names: &[&str],
        core: &[(&str, &str, &[u8])],
    ) -> AcceptedTerminalSource {
        accepted_source_with_inputs(
            text,
            metadata_names,
            core,
            terminal_codec::TerminalPublication::Invocation,
        )
    }

    fn accepted_source_with_inputs(
        text: &str,
        metadata_names: &[&str],
        core: &[(&str, &str, &[u8])],
        publication: terminal_codec::TerminalPublication,
    ) -> AcceptedTerminalSource {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../../../../../source/library/core");
        let paths = core
            .iter()
            .map(|(file, _, _)| root.join(file).to_str().unwrap().to_owned())
            .collect::<Vec<_>>();
        let root = root.to_str().unwrap();
        let files = std::iter::once(crate::FixtureFile {
            path: "selection/main.omg",
            text,
            root: "selection",
            package: Some(
                semantic_vocabulary::PackageKeyIdentity::from_digest([0xc3; 32]).unwrap(),
            ),
            origin: source_admission::SourceOrigin::User,
            scope: source_provenance::DependencyScope::Product,
        })
        .chain(
            core.iter()
                .zip(&paths)
                .map(|(&(_, _, bytes), path)| crate::FixtureFile {
                    path,
                    text: std::str::from_utf8(bytes).unwrap(),
                    root,
                    package: None,
                    origin: source_admission::SourceOrigin::Toolchain,
                    scope: source_provenance::DependencyScope::Product,
                }),
        )
        .collect::<Vec<_>>();
        let (typed, _) = crate::fixture_trees(&files, |_| Vec::new());
        let entry = typed
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "entry")
            .unwrap()
            .symbol;
        let metadata = metadata_names
            .iter()
            .map(|name| {
                typed
                    .traits()
                    .iter()
                    .find(|declaration| declaration.name.as_str() == *name)
                    .expect("the fixture names its actual declaration")
                    .symbol
            })
            .collect::<Vec<_>>();
        let mut selected = metadata.clone();
        for &symbol in &metadata {
            let owner = typed.trait_definition_by_symbol(symbol).unwrap();
            selected.extend(
                typed
                    .trait_machine_signatures(owner)
                    .iter()
                    .map(|signature| signature.symbol),
            );
        }
        let frozen = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        crate::judge_fixture(
            frozen,
            crate::lowering::Compilation {
                declaration_metadata: &metadata,
                entries: &[entry],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &selected,
                bindings: &[],
                calling: None,
                providers: None,
                supplies: &[],
            },
            publication,
        )
        .unwrap()
    }

    fn closed_requirement_formed_in_build(
        calls_build: bool,
    ) -> (
        prepared_source::PreparedTypedTrees,
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    ) {
        use crate::declaration_selection::ProductDeclarationOperand;
        use crate::declaration_selection::product_operands::{
            ProductStaticApplication, ProductStaticOperand, ProductStaticOperandGraph,
        };
        const BUILD: &str = "public machine build() { let four: u64 = 4; }";
        let product = format!(
            r#"
boundary trait Probe {{
    machine take<const Limit: u64>(value: u32) -> u32
    reaches none requires value <= Limit;
}}
machine entry() -> u32 {{
    {}
    let first: u32 = Probe::take::<4>(3);
    let second: u32 = Probe::take::<8>(7);
    first
}}
"#,
            if calls_build { "build();" } else { "" }
        );
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0xc4; 32]).unwrap();
        let files = [
            (
                "scope/build.omg",
                BUILD,
                source_provenance::DependencyScope::Build,
            ),
            (
                "scope/main.omg",
                product.as_str(),
                source_provenance::DependencyScope::Product,
            ),
        ]
        .map(|(path, text, scope)| crate::FixtureFile {
            path,
            text,
            root: "scope",
            package: Some(package),
            origin: source_admission::SourceOrigin::User,
            scope,
        });
        let (mut program, ids) = crate::fixture_trees(&files, |_| Vec::new());
        let build_source = Some(ids[0]);
        let author = program.realized_machine_named("build").unwrap().symbol;
        let (literal, span) = program
            .expression_table
            .iter_expressions()
            .find_map(|(expression, node)| {
                let crate::source_state::expression::ExpressionNode::Integer(value) = node else {
                    return None;
                };
                let span = program.expression_table.source_span(expression);
                (Some(span.source_id) == build_source && value.value_u64() == Some(4))
                    .then(|| (value.clone(), span))
            })
            .unwrap();
        let mut graph = ProductStaticOperandGraph::default();
        let value = graph.operands.insert(ProductStaticOperand {
            integer: Some(literal),
            ..Default::default()
        });
        let arguments = graph.static_arguments.insert_many([value]);
        let application = graph.applications.insert(ProductStaticApplication {
            arguments,
            ..Default::default()
        });
        graph.root = graph.operands.insert(ProductStaticOperand {
            application,
            ..Default::default()
        });
        let operand = ProductDeclarationOperand {
            path: "Probe::take".into(),
            source_span: span,
            application: Some(Arc::new(graph)),
        };
        let input = program.clone();
        let lookups = crate::source_state::product_operand::ProductSourceLookups::new(&input);
        let prepared =
            typed_trees::product_operand::formation::prepare_product_requirement_operand(
                &mut program,
                &lookups,
                &operand,
                author,
                None,
            )
            .unwrap();
        let application = program
            .closed_requirement_application(prepared.closed_requirement.unwrap())
            .unwrap()
            .application;
        assert_eq!(
            program
                .expression_table
                .static_machine_application(application)
                .lexical_owner,
            author
        );
        let program = crate::preparation::prepare_typed_trees(program, &[], &[]).unwrap();
        (program, application)
    }

    fn accept_formation_program(
        program: prepared_source::PreparedTypedTrees,
    ) -> Result<AcceptedTerminalSource, Vec<Diagnostic>> {
        let entry = program
            .trees()
            .realized_machine_named("entry")
            .unwrap()
            .symbol;
        let package = program.trees().symbols.symbol_package_identity(entry);
        crate::judge_entry(
            program,
            "entry",
            &[package],
            source_provenance::DependencyScope::Product,
            terminal_codec::TerminalPublication::Invocation,
        )
    }

    #[test]
    fn generic_forwarding_keeps_the_type_argument_in_its_callers_scope() {
        let source = accepted_source(
            r#"
data Supplied {}
data Written {}
boundary trait Sink {
    machine take<Argument>() -> u32 reaches none;
}
machine forward<Argument>() -> u32 reaches none {
    let written: Written = Written {};
    Sink::take::<Argument>()
}
machine direct<Argument>() -> u32 reaches none {
    let written: Supplied = Supplied {};
    Sink::take::<Argument>()
}
machine entry() -> u32 reaches none {
    _ = direct::<Supplied>();
    forward::<Supplied>()
}
"#,
            &[],
        );
        let publication = prepare(&source, source.module(), None).unwrap();
        let questions = &publication.questions;
        let owners = |name: &str| {
            let declaration = questions
                .declarations
                .iter()
                .find(|(_, d)| d.name == name)
                .unwrap()
                .0;
            questions
                .questions
                .iter()
                .filter(|(_, q)| q.selected == SelectionReference::Declaration(declaration))
                .map(|(_, q)| {
                    questions
                        .declarations
                        .get(q.occurrence.lexical_owner)
                        .unwrap()
                        .name
                        .as_str()
                })
                .collect::<Vec<_>>()
        };
        let supplied = owners("Supplied");
        assert!(supplied.contains(&"entry"), "{supplied:?}");
        assert!(
            !supplied
                .iter()
                .any(|name| name.starts_with("forward$specialized")),
            "{supplied:?}"
        );
        // The same caller input cannot authorize a reference the other
        // helper independently wrote to that very declaration.
        assert!(
            supplied
                .iter()
                .any(|name| name.starts_with("direct$specialized")),
            "{supplied:?}"
        );
        let written = owners("Written");
        assert!(
            written
                .iter()
                .any(|name| name.starts_with("forward$specialized")),
            "{written:?}"
        );
    }

    #[test]
    fn static_formation_scope_is_metadata_not_a_product_selection() {
        let (program, _) = closed_requirement_formed_in_build(false);
        let source = accept_formation_program(program).unwrap();
        let prepared = prepare(&source, source.module(), None).unwrap();
        psi_authorization::selection_questions::admit_selection_questions(
            source.module(),
            &prepared.questions,
            &psi_authorization::selection_questions::SelectionAuthorities {
                build: None,
                product: None,
            },
        )
        .unwrap();
        let (build, _) = prepared
            .questions
            .declarations
            .iter()
            .find(|(_, row)| row.name == "build" && row.purpose == SelectionPurpose::Build)
            .expect("formation source stays in the captured inventory");
        assert!(
            !prepared
                .questions
                .questions
                .iter()
                .any(
                    |(_, question)| question.purpose == SelectionPurpose::Product
                        && question.selected == SelectionReference::Declaration(build)
                )
        );

        // A written call still owes visibility before it reaches admission.
        let (program, _) = closed_requirement_formed_in_build(true);
        let sources = program.trees().symbols.source_map().unwrap();
        let errors = accept_formation_program(program).err().unwrap();
        assert_eq!(errors.len(), 1, "{errors:?}");
        let refused = &errors[0];
        assert_eq!(
            refused.refusal_kind,
            Some(RefusalKind::Checking(CheckingRefusalKind::RuleViolation)),
            "{refused:?}"
        );
        assert_eq!(sources.text_at(refused.source_span.unwrap()), "build");

        for owner in [
            SymbolHandle::invalid(),
            SymbolHandle::from_parts(u32::MAX, 1),
        ] {
            let (program, application) = closed_requirement_formed_in_build(false);
            let mut program = program.into_inner();
            program
                .expression_table
                .static_machine_application_mut(application)
                .lexical_owner = owner;
            let prepared = crate::preparation::prepare_typed_trees(program, &[], &[]).unwrap();
            let refusal = accept_formation_program(prepared).err().unwrap();
            assert!(
                format!("{refusal:?}")
                    .contains("closed requirement call lost its supplying declaration"),
                "{refusal:?}"
            );
        }
    }

    #[test]
    fn generated_cleanup_calls_keep_the_carriers_actual_selection() {
        let source = accepted_source(
            r#"
data First dropped by end_first { value: u64; }
data Second dropped by end_second { value: u64; }
machine end_first(owned: First) { let { value as _ } = move owned; }
machine end_second(owned: Second) { let { value as _ } = move owned; }
machine entry() {
    let first: First = First { value: 7u64 };
    let second: Second = Second { value: 7u64 };
}
"#,
            &[],
        );
        let module = source.module();
        let prepared = validated(&source);
        let calls = prepared
            .questions
            .joins
            .iter()
            .enumerate()
            .filter_map(|(position, join)| match join {
                SelectionJoin::Invocation {
                    question,
                    original_caller,
                    site: CallableInvocationSite::CleanupAction { .. },
                    target,
                    ..
                } => Some((position, *question, *original_caller, *target)),
                _ => None,
            })
            .collect::<Vec<_>>();
        let [first, second] = calls.as_slice() else {
            panic!("two exact cleanup calls: {calls:?}")
        };
        assert_ne!(first.1, second.1);
        assert_ne!(first.2, second.2);
        assert_ne!(first.3, second.3);

        let mut wrong_author = prepared.questions.clone();
        wrong_author
            .questions
            .get_mut(first.1)
            .unwrap()
            .occurrence
            .lexical_owner = second.2;
        let SelectionJoin::Invocation {
            original_caller, ..
        } = &mut wrong_author.joins[first.0]
        else {
            unreachable!()
        };
        *original_caller = second.2;

        let mut wrong_target = prepared.questions.clone();
        let SelectionJoin::Invocation { target, .. } = &mut wrong_target.joins[first.0] else {
            unreachable!()
        };
        *target = second.3;

        let mut wrong_application = prepared.questions.clone();
        let structures = wrong_application
            .joins
            .iter()
            .enumerate()
            .filter_map(|(position, join)| match join {
                SelectionJoin::Structure {
                    declaration,
                    storage_identity,
                    ..
                } if *declaration == first.2 || *declaration == second.2 => {
                    Some((position, *declaration, storage_identity.clone()))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(structures.len(), 2, "two carrier applications");
        let (first_structure, _, _) = structures
            .iter()
            .find(|(_, declaration, _)| *declaration == first.2)
            .unwrap();
        let (_, _, second_identity) = structures
            .iter()
            .find(|(_, declaration, _)| *declaration == second.2)
            .unwrap();
        let SelectionJoin::Structure {
            storage_identity, ..
        } = &mut wrong_application.joins[*first_structure]
        else {
            unreachable!()
        };
        *storage_identity = second_identity.clone();

        // Collect every verdict before asserting, so a failure reports all
        // mismatched ownership and target relationships in one test run.
        let cases = [
            (
                "carrier author",
                wrong_author,
                "cleanup selection differs from its exact carrier application or author",
            ),
            (
                "selected target",
                wrong_target,
                "invocation selection differs from its actual emitted target",
            ),
            (
                "carrier application",
                wrong_application,
                "source selection structure differs from its applied storage identity",
            ),
        ];
        let observations = cases
            .into_iter()
            .map(|(name, packet, expected)| {
                (
                    name,
                    expected,
                    psi_authorization::selection_questions::validate_selection_questions(
                        module, &packet,
                    ),
                )
            })
            .collect::<Vec<_>>();
        assert!(
            observations.iter().all(|(_, expected, result)| {
                result
                    .as_ref()
                    .is_err_and(|reason| reason.contains(expected))
            }),
            "{observations:?}"
        );
    }

    #[test]
    fn recursive_declarations_keep_both_entry_and_folded_head_origins() {
        let source = accepted_source(
            r#"
machine repeat(index: u64) terminates? {
    transition index < 3 {
        true -> repeat(index + 1),
        _ -> {}
    }
}
machine entry() terminates? { repeat(0); }
"#,
            &[],
        );
        let module = source.module();
        let prepared = prepare(&source, module, None).unwrap();
        let validate = |questions: &SelectionQuestions| {
            psi_authorization::selection_questions::validate_selection_questions(module, questions)
        };
        validate(&prepared.questions).unwrap();
        let (machine, declaration, head) = prepared
            .questions
            .joins
            .iter()
            .find_map(|join| match join {
                SelectionJoin::FoldedCall {
                    machine,
                    original_target,
                    head,
                    ..
                } => Some((*machine, *original_target, *head)),
                _ => None,
            })
            .expect("the real recursive call must retain its folded target");
        let entry = module.machine(machine).unwrap().entry;
        assert_ne!(entry, head);
        let is_origin = |join: &SelectionJoin, expected| {
            matches!(join, SelectionJoin::Machine {
                declaration: source, machine: body, head,
            } if *source == declaration && *body == machine && *head == expected)
        };
        assert!(
            prepared
                .questions
                .joins
                .iter()
                .any(|join| is_origin(join, entry))
        );
        let origin = prepared
            .questions
            .joins
            .iter()
            .find(|join| is_origin(join, head))
            .unwrap()
            .clone();
        let mut duplicate = prepared.questions.clone();
        duplicate.joins.push(origin);
        assert!(
            validate(&duplicate)
                .unwrap_err()
                .contains("repeats a machine origin")
        );
        let mut missing_head = prepared.questions.clone();
        missing_head.joins.retain(|join| !is_origin(join, head));
        assert!(
            validate(&missing_head)
                .unwrap_err()
                .contains("folded selection lost its original caller, target or actual head")
        );
    }

    #[test]
    fn specialized_callbacks_publish_the_written_declaration_with_its_applied_meaning() {
        let source = accepted_source(
            r#"
public data Observe = machine(value: u64) -> u64 reaches none;
machine prepare() reaches none {}
machine read(value: u64) -> u64 reaches none { value }
public data PrepareFn = machine();
public machine choose<const Prepare: PrepareFn>(operation: Observe, value: u64) -> u64
{ Prepare(); operation(value) }
machine entry() -> u64 { choose::<prepare>(read, 47u64) }
"#,
            &[],
        );
        let prepared = validated(&source);

        let typed = source.source();
        let mut reapplied = 0;
        for (handle, contract) in typed.runtime_callable_contracts.iter() {
            let symbol = contract.signature.symbol;
            let origin = typed.symbols.get(symbol).generated_from;
            if !origin.is_valid()
                || typed.symbols.get(origin).kind != SymbolKind::CallableContract
                || typed.symbols.get(origin).generated_from.is_valid()
            {
                continue;
            }
            let meaning = typed
                .runtime_callable_contract_identity(handle, &[])
                .unwrap();
            let original = typed.normalized_hermetic_symbol_identity(origin).unwrap();
            let applied = typed.normalized_hermetic_symbol_identity(symbol).unwrap();
            let written = callable_declaration_path(&original, &meaning);
            let generated = callable_declaration_path(&applied, &meaning);
            assert_ne!(
                written, generated,
                "the fixture must distinguish the fresh symbol"
            );
            let rows = &prepared.questions.declarations;
            if rows.iter().any(|(_, row)| row.identity == written) {
                assert!(
                    !rows.iter().any(|(_, row)| row.identity == generated),
                    "the compiler-created binder must not become a second authored declaration"
                );
                reapplied += 1;
            }
        }
        assert!(
            reapplied > 0,
            "the concrete invocation must retain an applied callable"
        );
    }

    #[test]
    fn anonymous_callable_occurrences_keep_distinct_source_identity() {
        const TEXT: &str = r#"
trait Pick {
    machine pick(value: u64) -> u64 reaches none
    requires value <= 100 ensures result <= value;
}
Identity satisfies Pick {
    machine pick(value: u64) -> u64 reaches none
    requires value <= 100 ensures result <= value { value }
}
data TransformValue = machine(value: u64) -> u64 reaches none
    requires value <= 100 ensures result <= value;
data TransformAmount = machine(amount: u64) -> u64 reaches none
    requires amount <= 100 ensures result <= amount;
machine apply(operation: TransformValue, input: u64) -> u64
reaches none requires input <= 100 ensures result <= input {
    operation(input)
}
machine entry() -> u64 reaches none {
    let selected: TransformAmount = Identity::pick;
    apply(selected, 7)
}
"#;
        // Each anonymous signature with one `value` or `amount` formal, by name.
        let occurrences = |source: &AcceptedTerminalSource| {
            let typed = source.source();
            let mut entries = typed
                .runtime_callable_contracts
                .iter()
                .filter_map(|(handle, contract)| {
                    let symbol = contract.signature.symbol;
                    if typed.symbols.get(symbol).kind != SymbolKind::CallableContract
                        || typed.symbols.get(contract.lexical_owner).kind == SymbolKind::TypeAlias
                    {
                        return None;
                    }
                    let parameters = typed.state_signature_parameters(&contract.signature);
                    let [formal] = parameters.as_array()?;
                    matches!(formal.name.as_str(), "value" | "amount").then(|| {
                        let identity = typed.normalized_hermetic_symbol_identity(symbol).unwrap();
                        let meaning = typed
                            .runtime_callable_contract_identity(handle, &[])
                            .unwrap();
                        let span = typed.symbols.symbol_provenance_source_span(symbol).unwrap();
                        let name = formal.name.as_str().to_owned();
                        (name, (symbol, formal.symbol, span, identity, meaning))
                    })
                })
                .collect::<Vec<_>>();
            entries.sort_by(|left, right| left.0.cmp(&right.0));
            entries
        };
        fn lookup<'a, T>(entries: &'a [(String, T)], name: &str) -> &'a T {
            let index = entries
                .binary_search_by(|(existing, _)| existing.as_str().cmp(name))
                .unwrap();
            &entries[index].1
        }
        let source = accepted_source(TEXT, &[]);
        let original = occurrences(&source);
        let [first, second] = [lookup(&original, "amount"), lookup(&original, "value")];
        assert_eq!(original.len(), 2);
        assert_ne!(first.0, second.0);
        assert_ne!(first.1, second.1);
        assert_ne!(first.2, second.2);
        assert_ne!(first.3, second.3);
        assert_eq!(first.4, second.4);
        let identities = [first.3.clone(), second.3.clone()];
        let meanings = [first.4.clone(), second.4.clone()];

        // Adding a comment after the types must leave their identities unchanged.
        let revised = accepted_source(
            &format!("{TEXT}\n// An unrelated trailing source comment.\n"),
            &[],
        );
        let revised = occurrences(&revised);
        assert_eq!(revised.len(), 2);
        for (name, (_, _, _, identity, meaning)) in &original {
            let (_, _, _, revised_identity, revised_meaning) = lookup(&revised, name);
            assert_eq!(identity, revised_identity);
            assert_eq!(meaning, revised_meaning);
        }

        let module = source.module();
        assert!(
            module
                .machines
                .iter()
                .flat_map(|machine| &machine.blocks)
                .flat_map(|block| &block.operations)
                .any(|operation| operation.kind.callable_invocation().is_some()),
            "the source must retain a runtime call through its callable parameter"
        );
        let prepared = validated(&source);
        let rows = [0, 1].map(|index| {
            let identity = callable_declaration_path(&identities[index], &meanings[index]);
            let rows = prepared
                .questions
                .declarations
                .iter()
                .filter(|(_, row)| row.identity.as_str() == identity.as_str())
                .collect::<Vec<_>>();
            assert_eq!(rows.len(), 1);
            rows[0]
        });
        assert_ne!(rows[0].0, rows[1].0);
        assert_eq!(rows[0].1.callable_identity.as_ref(), Some(&meanings[0]));
        assert_eq!(rows[1].1.callable_identity.as_ref(), Some(&meanings[1]));
        let mut duplicate = prepared.questions.clone();
        duplicate.declarations.get_mut(rows[1].0).unwrap().identity = rows[0].1.identity.clone();
        assert!(
            psi_authorization::selection_questions::validate_selection_questions(
                module, &duplicate,
            )
            .unwrap_err()
            .contains("source selection dictionary repeats a declaration in one purpose"),
            "equal callable meaning must not permit a duplicated source declaration"
        );
    }

    #[test]
    fn domain_declarations_keep_their_subjects_without_splitting_their_meaning() {
        let source = accepted_source_with_publication(
            r#"
domain [u8; 2]::Ready requires true;
domain [u8; 3]::Ready requires true;
machine entry() {
    let first: [u8; 2] in Ready = [1u8, 2u8] as +Ready;
    let second: [u8; 3] in Ready = [3u8, 4u8, 5u8] as +Ready;
}
"#,
            &[],
            terminal_codec::TerminalPublication::Portable,
        );
        let typed = source.source();
        let domains = typed
            .domain_definitions()
            .iter()
            .filter(|domain| domain.name.as_str().ends_with("::Ready"))
            .collect::<Vec<_>>();
        assert_eq!(
            domains.len(),
            2,
            "the fixture must retain both qualified Ready declarations: {:?}",
            typed
                .domain_definitions()
                .iter()
                .map(|domain| domain.name.as_str())
                .collect::<Vec<_>>()
        );
        assert_eq!(
            domains[0].semantic_id, domains[1].semantic_id,
            "the same normalized predicate keeps its meaning across capacities"
        );
        let identities = domains
            .iter()
            .map(|domain| {
                typed
                    .normalized_hermetic_symbol_identity(domain.symbol)
                    .unwrap()
            })
            .collect::<Vec<_>>();
        assert_ne!(identities[0], identities[1]);
        let exact_sources = source_admission::source_identity::toolchain_source_identities(
            typed.symbols.source_files(),
        )
        .unwrap();
        let nominal = domains
            .iter()
            .map(|domain| {
                typed
                    .exact_owner_nominal_identity(domain.symbol, &exact_sources)
                    .and_then(|identity| typed.type_identity_text(identity))
                    .unwrap()
            })
            .collect::<Vec<_>>();
        assert_ne!(nominal[0], nominal[1]);
        let module = source.module();
        let bytes = terminal_codec::encode_module(module).unwrap();
        let decoded = terminal_codec::decode_module(&bytes).unwrap();
        assert_eq!(
            module.types.structural_domains,
            decoded.types.structural_domains
        );
        assert_eq!(module.types.structural_domains.len(), 2);
        let mut collapsed = module.clone();
        collapsed.types.structural_domains[1].identity =
            collapsed.types.structural_domains[0].identity;
        let invalid = terminal_codec::encode_module(&collapsed).unwrap();
        assert!(matches!(
            terminal_codec::decode_module(&invalid),
            Err(terminal_codec::CodecError::MalformedStructuralFoundation(
                "structural domain identity"
            ))
        ));
        let prepared = validated(&source);
        let rows = prepared
            .questions
            .declarations
            .iter()
            .filter_map(|(id, row)| identities.contains(&row.identity).then_some(id))
            .collect::<Vec<_>>();
        assert_eq!(rows.len(), 2);
        let mut duplicate = prepared.questions.clone();
        duplicate.declarations.get_mut(rows[1]).unwrap().identity = prepared
            .questions
            .declarations
            .get(rows[0])
            .unwrap()
            .identity
            .clone();
        assert!(
            psi_authorization::selection_questions::validate_selection_questions(
                module, &duplicate
            )
            .is_err(),
            "different subjects must not bypass the duplicate declaration guard"
        );
    }

    #[test]
    fn requirement_overloads_keep_their_signatures_and_refuse_header_swaps() {
        // Publish both complete headers directly. A signature-free named call
        // would test overload selection before reaching this identity owner.
        let source = accepted_source(
            r#"
boundary trait Input {
    machine pick(value: u64) -> u64 reaches none;
    machine pick(value: bool) -> bool reaches none;
}
machine entry() reaches Input {}
"#,
            &["Input"],
        );
        let module = source.module();
        let prepared = validated(&source);
        let typed = source.source();
        let owner = typed
            .traits()
            .iter()
            .find(|owner| owner.name.as_str() == "Input")
            .unwrap();
        let identities = typed
            .trait_machine_signatures(owner)
            .iter()
            .map(|signature| {
                typed
                    .normalized_hermetic_symbol_identity(signature.symbol)
                    .unwrap()
            })
            .collect::<Vec<_>>();
        assert_eq!(identities.len(), 2);
        assert_ne!(identities[0], identities[1]);
        let headers = prepared
            .questions
            .joins
            .iter()
            .filter_map(|join| match join {
                SelectionJoin::Boundary {
                    declaration,
                    boundary,
                } => Some((*declaration, *boundary)),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(headers.len(), 2);
        assert_ne!(headers[0].0, headers[1].0);
        for (original, other) in [(headers[0], headers[1]), (headers[1], headers[0])] {
            let mut changed = prepared.questions.clone();
            let joined = changed
                .joins
                .iter_mut()
                .find_map(|join| match join {
                    SelectionJoin::Boundary {
                        declaration,
                        boundary,
                    } if *boundary == original.1 => Some(declaration),
                    _ => None,
                })
                .unwrap();
            *joined = other.0;
            let error = psi_authorization::selection_questions::validate_selection_questions(
                module, &changed,
            )
            .unwrap_err();
            assert!(
                error.contains("boundary differs from its checked semantic declaration"),
                "{error}"
            );
        }
    }

    #[test]
    fn describing_a_formal_does_not_make_its_argument_value_visible() {
        let source = named_calls();
        let published = source
            .produce(
                crate::TerminalProductionCustody::default(),
                &mut artifacts::compile_timings::CompileTimings::default(),
            )
            .unwrap();
        assert!(published.view().module().entry.is_some());
        let typed = source.source();
        let entry = typed
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "entry")
            .unwrap()
            .symbol;
        let callee = typed
            .machines()
            .iter()
            .find(|machine| typed.symbols.display_path(machine.symbol, "::") == "First::pick")
            .unwrap();
        let state = typed.machine_states(callee).first().unwrap();
        let formal = typed
            .tables
            .state_parameters
            .span_or_empty(state.parameters)
            .first()
            .unwrap()
            .symbol;
        let generated_accessors =
            crate::provider_supply::generated_accessor_boundaries(source.module());
        let mut declarations = Declarations::new(
            source.selection_view(),
            source.module(),
            &generated_accessors,
        )
        .unwrap();
        let mut questions = SelectionQuestions::default();
        let description = declarations
            .symbol_reference(
                &mut questions,
                entry,
                formal,
                StaticArgumentRole::DeclarationDescription,
            )
            .unwrap();
        assert!(matches!(description, SelectionReference::Declaration(_)));
        let error = declarations
            .symbol_reference(
                &mut questions,
                entry,
                formal,
                StaticArgumentRole::ValueDependency,
            )
            .unwrap_err();
        assert_eq!(
            error.refusal_kind,
            Some(RefusalKind::Publication(
                PublicationRefusalKind::DeclarationSelectionOutsideLexicalContext
            )),
            "{error:?}"
        );
    }

    #[test]
    fn callable_alias_capture_keeps_distinct_concrete_applications() {
        let source = accepted_source(
            "public data KeyHash<K> = machine(key: @K) -> u64 reaches none;
             machine read_small(value: @u32) -> u64 reaches none { 5u64 }
             machine read_large(value: @u64) -> u64 reaches none { $value }
             machine small(f: KeyHash<u32>, value: @u32) -> u64 reaches none { f(value) }
             machine large(f: KeyHash<u64>, value: @u64) -> u64 reaches none { f(value) }
             machine entry() -> u64 reaches none {
                 let a: u32 = 11u32;
                 let b: u64 = 47u64;
                 small(read_small, @a) | large(read_large, @b)
             }",
            &[],
        );
        let prepared = validated(&source);
        let mut meanings: Vec<_> = prepared
            .questions
            .declarations
            .iter()
            .filter_map(|(_, declaration)| {
                (declaration.name == "KeyHash")
                    .then_some(declaration.callable_identity.as_deref())
                    .flatten()
            })
            .collect();
        meanings.sort_unstable();
        meanings.dedup();
        assert!(
            meanings.len() >= 2,
            "the two selected callable applications must survive publication: {meanings:?}"
        );
    }

    #[test]
    fn implicit_and_named_package_witnesses_belong_to_their_actual_states() {
        let source = accepted_source(
            "data Pair<'a, some S> { value: @'a S; }
             machine implicit(p: @Pair) { p.value; }
             machine named(p: @Pair<some T>) { p.value; }
             machine entry() {}",
            &[],
        );
        let typed = source.source();
        let generated_accessors =
            crate::provider_supply::generated_accessor_boundaries(source.module());
        let mut declarations = Declarations::new(
            source.selection_view(),
            source.module(),
            &generated_accessors,
        )
        .unwrap();
        let mut questions = SelectionQuestions::default();
        let mut checked = Vec::new();
        for (_, opening) in typed.package_openings.iter() {
            let machine = typed.symbols.get(opening.state).parent;
            let sibling = typed
                .machines()
                .iter()
                .find(|other| {
                    other.symbol != machine && matches!(other.name.as_str(), "implicit" | "named")
                })
                .unwrap();
            let [(_, witness)] = opening.witnesses.as_slice() else {
                panic!("one hidden type in Pair");
            };
            let crate::source_state::types::TypeReferenceNode::Named { symbol, .. } =
                typed.type_reference_table.type_reference(*witness)
            else {
                panic!("each witness has its own type identity");
            };
            let owner = typed.symbols.get(*symbol).parent;
            declarations
                .local_binding(&mut questions, machine, *symbol, owner)
                .unwrap();
            let refusal = declarations
                .local_binding(&mut questions, sibling.symbol, *symbol, owner)
                .unwrap_err();
            assert_eq!(
                refusal.refusal_kind,
                Some(RefusalKind::Publication(
                    PublicationRefusalKind::DeclarationSelectionOutsideLexicalContext
                )),
                "{refusal:?}"
            );
            checked.push(typed.symbols.name(machine));
        }
        checked.sort_unstable();
        assert_eq!(checked, ["implicit", "named"]);
    }

    #[test]
    fn projected_and_repacked_callbacks_capture_only_their_selected_witness() {
        use crate::source_state::{expression::ExpressionNode, types::TypeReferenceNode};

        let source = accepted_source(
            "data Read<S> = machine(state: @S) -> u8 reaches none;
             data Reader<some S> { read: Read<S>; }
             machine copy(left: @Reader, right: @Reader) -> Reader {
                 let other: Reader = Reader { read: right.read };
                 Reader { read: left.read }
             }
             machine entry() {}",
            &[],
        );
        let typed = source.source();
        let signature = |field| {
            let TypeReferenceNode::Callable { contract } =
                typed.type_reference_table.type_reference(field)
            else {
                panic!("expected a callback field");
            };
            typed.runtime_callable_contract(*contract).signature.symbol
        };
        let mut projections = typed.package_projections.iter().map(|field| {
            let opening = typed.package_opening(field.opening);
            let [(_, ty)] = opening.witnesses.as_slice() else {
                panic!("expected one witness");
            };
            let TypeReferenceNode::Named { symbol, .. } =
                typed.type_reference_table.type_reference(*ty)
            else {
                panic!("expected an opened witness");
            };
            (signature(field.result_type), *symbol, opening.state)
        });
        let (right, right_witness, state) = projections.next().unwrap();
        let (left, left_witness, left_state) = projections.next().unwrap();
        assert!(projections.next().is_none());
        assert_eq!(left_state, state);
        assert_ne!(left_witness, right_witness);
        let mut received =
            typed
                .expression_table
                .expression_entries()
                .filter_map(|(_, expression)| {
                    let ExpressionNode::StructLiteral(literal) = expression else {
                        return None;
                    };
                    let package = literal.package.as_ref()?;
                    Some(signature(package.fields[0].ty))
                });
        let right_copy = received.next().unwrap();
        let left_copy = received.next().unwrap();
        assert!(received.next().is_none());
        assert_ne!(left_copy, left);
        assert_ne!(right_copy, right);
        let generated_accessors =
            crate::provider_supply::generated_accessor_boundaries(source.module());
        let mut declarations = Declarations::new(
            source.selection_view(),
            source.module(),
            &generated_accessors,
        )
        .unwrap();
        let mut questions = SelectionQuestions::default();
        for (owner, own, foreign) in [
            (left, left_witness, right_witness),
            (right, right_witness, left_witness),
            (left_copy, left_witness, right_witness),
            (right_copy, right_witness, left_witness),
        ] {
            declarations
                .local_binding(&mut questions, owner, own, state)
                .unwrap();
            let refusal = declarations
                .local_binding(&mut questions, owner, foreign, state)
                .unwrap_err();
            assert_eq!(
                refusal.refusal_kind,
                Some(RefusalKind::Publication(
                    PublicationRefusalKind::DeclarationSelectionOutsideLexicalContext
                )),
                "{refusal:?}"
            );
        }
    }

    #[test]
    fn callable_alias_capture_can_select_only_its_enclosing_type_binder() {
        let source = accepted_source(
            "public data KeyHash<K> = machine(key: @K) -> u64;
             public data Sibling<K> = machine(value: @K) -> bool;
             machine entry() {}",
            &[],
        );
        let typed = source.source();
        let alias = |name| {
            typed
                .type_aliases()
                .iter()
                .find(|row| row.name.as_str() == name)
                .unwrap()
        };
        let owner = alias("KeyHash");
        let sibling = alias("Sibling");
        let binder = |row: &crate::source_state::type_aliases::TypeAliasDefinition| {
            typed
                .data_type_parameters
                .span_or_empty(row.type_parameters)[0]
                .symbol
        };
        let crate::source_state::types::TypeReferenceNode::Callable { contract } =
            typed.type_reference_table.type_reference(owner.expansion)
        else {
            panic!("KeyHash must retain its source callable");
        };
        let scope = typed.runtime_callable_contract(*contract).signature.symbol;
        let generated_accessors =
            crate::provider_supply::generated_accessor_boundaries(source.module());
        let mut declarations = Declarations::new(
            source.selection_view(),
            source.module(),
            &generated_accessors,
        )
        .unwrap();
        let mut questions = SelectionQuestions::default();
        declarations
            .local_binding(&mut questions, scope, binder(owner), owner.symbol)
            .unwrap();
        let error = declarations
            .local_binding(&mut questions, scope, binder(sibling), sibling.symbol)
            .unwrap_err();
        assert_eq!(
            error.refusal_kind,
            Some(RefusalKind::Publication(
                PublicationRefusalKind::DeclarationSelectionOutsideLexicalContext
            )),
            "{error:?}"
        );
    }

    #[test]
    fn ordinary_and_theorem_applied_statements_retain_their_exact_source_calls() {
        use crate::source_state::{SourceNode, statement::StatementNode};
        use semantic_vocabulary::source_selections::SelectionCallTarget;

        let text = include_str!(
            "../../../../06_lowered-program-to-checked-program/tests/fixtures/proofs/positive/named_implication/main.omg"
        )
        .replace("    use_step::<", "    only_seven(7u8);\n    use_step::<");
        let source = accepted_source(&text, &[]);
        let module = source.module();
        let [citation] = module.proofs.theorem_citations.as_slice() else {
            panic!("the entry supplies one named theorem");
        };
        let caller = module.machine(citation.machine).unwrap();
        let calls: Vec<_> = caller.module_invocations().collect();
        assert_eq!(calls.len(), 2);
        assert_eq!(calls[1].site, citation.site);

        let trees = source.source();
        let entry = trees
            .machines()
            .iter()
            .find(|m| m.name.as_str() == "entry")
            .unwrap();
        let statements: Vec<_> = trees
            .machine_states(entry)
            .iter()
            .flat_map(|state| state.statement_nodes.handles())
            .filter(|&statement| {
                matches!(
                    trees.statement_table.statement(statement),
                    StatementNode::Call(_)
                )
            })
            .collect();
        assert_eq!(statements.len(), 2);
        let mut questions = Questions::new(source.selection_view(), module).unwrap();
        for (call, statement) in calls.iter().zip(statements) {
            assert!(matches!(call.site, InvocationSite::Operation(_)));
            let origin = questions.typed_origin(caller.id, call.site).unwrap();
            assert_eq!(origin.source_member, caller.id);
            assert_eq!(origin.owner, entry.symbol);
            assert_eq!(origin.source, SourceNode::Statement(statement));
            questions
                .invocation_reference(
                    origin.owner,
                    origin.source,
                    SelectionCallTarget::Declared(TargetMachineCallable::Machine(
                        call.inputs.callee,
                    )),
                )
                .expect("the emitted callee is selected by that exact statement");
        }
    }

    #[test]
    fn a_hosted_boundary_call_keeps_its_actual_machine_entry_selection() {
        use semantic_vocabulary::source_selections::SelectionCallTarget;

        let source = accepted_source_with_core(
            "use {omega}/language/core/process/process_exit.omg;\nuse {omega}/language/core/process/process_exit_native.omg;\nmachine entry() reaches |process_exit|::ProcessExit { |process_exit_native|::ProcessExitPrimitive(7); }",
            &[],
            &bundled_declarations::sealed_intrinsics::hosted_process_exit_sources(),
        );
        let module = source.module();
        let primitive = module
            .interfaces
            .boundary_machines
            .iter()
            .find(|boundary| {
                matches!(
                    boundary
                        .declaration
                        .as_ref()
                        .map(|declaration| declaration.execution),
                    Some(terminal_psi::CheckedBoundaryExecution::HostedPrimitive { .. })
                )
            })
            .expect("the real primitive is published as a boundary machine");
        let requirement = primitive.external_completion_requirement();
        assert_ne!(primitive.id, requirement);
        let (caller, site) = module
            .machines
            .iter()
            .find_map(|machine| {
                machine.blocks.iter().find_map(|block| {
                    let (site, call) = block.terminator.declared_invocation()?;
                    (call.callee == TargetMachineCallable::Boundary(primitive.id))
                        .then_some((machine.id, site))
                })
            })
            .expect("the actual terminal call retains its primitive boundary");
        let mut questions = Questions::new(source.selection_view(), module).unwrap();
        let origin = questions.typed_origin(caller, site).unwrap();
        let selected = questions
            .source_target(TargetMachineCallable::Boundary(primitive.id))
            .unwrap();
        let machine = source.source().machine_by_symbol(selected).unwrap();
        let entry = source
            .source()
            .machine_states(machine)
            .first()
            .unwrap()
            .symbol;
        assert_ne!(entry, selected);
        let crate::source_state::SourceNode::Statement(statement) = origin.source else {
            panic!("the primitive call is an authored statement");
        };
        let crate::source_state::statement::StatementNode::Call(call) =
            source.source().statement_table.statement(statement)
        else {
            panic!("the source occurrence remains a call");
        };
        assert_eq!(call.target_symbol, entry);
        questions
            .invocation_reference(
                origin.owner,
                origin.source,
                SelectionCallTarget::Declared(TargetMachineCallable::Boundary(primitive.id)),
            )
            .expect("the exact entry and emitted boundary select one declaration");
        let error = questions
            .invocation_reference(
                origin.owner,
                origin.source,
                SelectionCallTarget::Declared(TargetMachineCallable::Boundary(requirement)),
            )
            .unwrap_err();
        assert_eq!(
            error.refusal_kind,
            Some(RefusalKind::Publication(
                PublicationRefusalKind::DeclarationSelectionTargetMismatch
            )),
            "{error:?}"
        );

        validated(&source);
    }

    #[test]
    fn copied_record_calls_keep_the_exact_operand_supplier_and_schema() {
        let text = include_str!(
            "../../../../../../../../../../tests/fixtures/calls/run/record_callback_loop/main.omg"
        )
        .replace("machine main()", "machine entry()");
        let source = accepted_source(&text, &[]);
        validated(&source);
        let call = *requirement_calls(source.module())
            .first()
            .expect("the loop calls the selected operation through its public header");
        let (origin, retained) = retained_requirement(&source, call);
        assert!(
            retained
                .source_operand
                .as_ref()
                .unwrap()
                .static_record
                .is_some()
        );
        for changed_field in 0..4 {
            let mut changed = retained.clone();
            let operand = changed.source_operand.as_mut().unwrap();
            match changed_field {
                0 => operand.supplier = origin.owner,
                1 => operand.identity.push_str("changed operand"),
                2 => operand.static_record.as_mut().unwrap().parameter = SymbolHandle::invalid(),
                3 => operand
                    .static_record
                    .as_mut()
                    .unwrap()
                    .application
                    .push_str("changed schema"),
                _ => unreachable!(),
            }
            let error = refuse_changed_requirement(&source, call, &changed);
            let expected = if changed_field < 2 {
                PublicationRefusalKind::RequirementCallOperandChanged
            } else {
                PublicationRefusalKind::RequirementCallRecordSchemaChanged
            };
            assert_eq!(
                error.refusal_kind,
                Some(RefusalKind::Publication(expected)),
                "{changed_field}: {error:?}"
            );
        }
    }

    #[test]
    fn named_calls_keep_their_public_header_and_exact_body() {
        use semantic_vocabulary::source_selections::SelectionCallTarget;

        let source = named_calls();
        let module = source.module();
        let prepared = validated(&source);
        let calls = requirement_calls(module);
        assert_eq!(calls.len(), 3);
        let mut bodies = Vec::new();
        for &(machine, operation, _, target) in &calls {
            let question = prepared
                .questions
                .joins
                .iter()
                .find_map(|join| match join {
                    SelectionJoin::Invocation {
                        question,
                        machine: caller,
                        site: CallableInvocationSite::Invocation(InvocationSite::Operation(site)),
                        target: SelectionCallTarget::Declared(body),
                        ..
                    } if *caller == machine && *site == operation && *body == target => {
                        Some(*question)
                    }
                    _ => None,
                })
                .unwrap();
            let SelectionReference::Declaration(selected) =
                prepared.questions.questions.get(question).unwrap().selected
            else {
                panic!("a named call must retain its exact source body");
            };
            bodies.push(
                prepared
                    .questions
                    .declarations
                    .get(selected)
                    .unwrap()
                    .name
                    .as_str(),
            );
        }
        bodies.sort_unstable();
        assert_eq!(bodies, ["First::pick", "First::pick", "Second::pick"]);

        let (caller, operation, _, target) = calls[0];
        let TargetMachineCallable::Machine(body) = target else {
            panic!("the named call must have a machine body");
        };
        let (_, retained) = retained_requirement(&source, calls[0]);
        for change_supplier in [false, true] {
            let mut changed = retained.clone();
            let operand = changed.source_operand.as_mut().unwrap();
            if change_supplier {
                operand.supplier = *source.closure().elaboration().machines.get(body).unwrap();
            } else {
                operand.identity.push_str("different operand");
            }
            let error = refuse_changed_requirement(&source, calls[0], &changed);
            assert_eq!(
                error.refusal_kind,
                Some(RefusalKind::Publication(
                    PublicationRefusalKind::RequirementCallOperandChanged
                )),
                "{error:?}"
            );
        }

        let (_, _, other_header, other_target) = calls
            .iter()
            .copied()
            .find(|call| call.3 != calls[0].3)
            .unwrap();
        for change_body in [false, true] {
            let mut changed = module.clone();
            let operation = changed
                .machines
                .iter_mut()
                .find(|machine| machine.id == caller)
                .unwrap()
                .blocks
                .iter_mut()
                .flat_map(|block| &mut block.operations)
                .find(|candidate| candidate.id == operation)
                .unwrap();
            if change_body {
                let OperationKind::Call { callee, .. } = &mut operation.kind else {
                    panic!("the scalar fixture must retain a declared scalar call");
                };
                let TargetMachineCallable::Machine(other) = other_target else {
                    panic!("the other named call must have a machine body");
                };
                *callee = other;
            } else {
                operation.required_contract = Some(other_header);
            }
            let error = prepare(&source, &changed, None).err().unwrap();
            assert_eq!(
                error.refusal_kind,
                Some(RefusalKind::Publication(
                    PublicationRefusalKind::RequirementCallAssociationLost
                )),
                "{error:?}"
            );
        }
    }
}

mod core_catalog_tests {
    use super::*;
    use numerics::intrinsics::{CoreIntegerOperand, ScalarBinaryOperation};

    #[test]
    fn core_operator_declarations_keep_their_actual_applied_signatures() {
        let context = SourceFreeSelectionContext::default();
        let mut declarations = Declarations::detached(&context);
        let mut output = SelectionQuestions::default();
        let carrier = numerics::integer_carrier::FixedInteger::signed(64);
        let plain = CoreIntegerOperand {
            carrier,
            policy: numerics::arithmetic::ArithmeticDomain::Exact,
        };
        let qualified = CoreIntegerOperand {
            policy: numerics::arithmetic::ArithmeticDomain::Wrapping,
            ..plain
        };
        let selected = CoreIntegerOperatorSignature::select(
            ScalarBinaryOperation::GreaterOrEqual,
            [qualified, plain],
        )
        .unwrap();
        let reversed = CoreIntegerOperatorSignature::select(
            ScalarBinaryOperation::GreaterOrEqual,
            [plain, qualified],
        )
        .unwrap();
        let first = declarations
            .core_integer_operator(&mut output, selected)
            .unwrap();
        assert_eq!(
            declarations
                .core_integer_operator(&mut output, selected)
                .unwrap(),
            first
        );
        let second = declarations
            .core_integer_operator(&mut output, reversed)
            .unwrap();
        assert_ne!(first, second);
        let row = output.declarations.get(first).unwrap();
        assert_eq!(row.custody, DeclarationCustody::Toolchain);
        assert!(row.identity.starts_with("core-integer-policy-operator-v1:"));
        assert_eq!(row.callable_identity.as_ref(), Some(&row.identity));
        assert_ne!(
            row.identity,
            output.declarations.get(second).unwrap().identity
        );
    }
}
