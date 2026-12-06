#[cfg(test)]
mod closed_requirement_declaration_tests {
    use super::super::constraint_identity::atom;
    use super::super::coordinates::CoordinateTag;
    use super::super::package_policy_reading_tests::fixture::Fixture;
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_state::expression::StaticMachineArgument;
    use crate::source_state::name::Identifier;
    use crate::source_state::signature::StateSignature;
    use crate::source_state::static_applications::{
        StaticMachineBinding, StaticMachineBindingValue,
    };
    use crate::source_state::trait_definition::{AppliedTraitScope, TraitDefinition};
    use application_identity::type_identity::vocabulary::Label;
    use symbols::{SymbolHandle, SymbolKind};

    #[test]
    fn a_named_implementation_can_share_its_file_name_with_a_type_or_a_constant() {
        use crate::source_inputs::SourceMap;
        use crate::source_state::TypedTrees;
        use crate::source_symbols::SymbolTableBuilder;
        use semantic_vocabulary::PackageKeyIdentity;
        use source_admission::SourceOrigin;
        use source_text::{SourceSpan, Span};
        use symbols::SymbolNameRef;

        let mut sources = SourceMap::default();
        let source = sources
            .add_with_metadata(
                "roles/main.omg".into(),
                "Choice Choice".into(),
                "roles".into(),
                PackageKeyIdentity::from_digest([1; 32]),
                SourceOrigin::User,
            )
            .source_id;
        let sources = std::sync::Arc::new(sources);
        for other_kind in [SymbolKind::Data, SymbolKind::Const] {
            let mut symbols = SymbolTableBuilder::with_sources(Some(sources.clone()));
            let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            let declarations = symbols.insert_children(
                root,
                [
                    (
                        other_kind,
                        SymbolNameRef::Source(SourceSpan::new(source, Span::new(0, 6))),
                    ),
                    (
                        SymbolKind::Conformance,
                        SymbolNameRef::Source(SourceSpan::new(source, Span::new(7, 13))),
                    ),
                ],
            );
            let program = TypedTrees {
                symbols: symbols.finish(),
                ..TypedTrees::default()
            };
            let other = declarations.handle_at(0);
            let implementation = declarations.handle_at(1);
            assert_eq!(
                program.authored_declaration_path(other).unwrap(),
                program.authored_declaration_path(implementation).unwrap()
            );
            assert_ne!(
                program.normalized_hermetic_symbol_identity(other).unwrap(),
                program
                    .normalized_hermetic_symbol_identity(implementation)
                    .unwrap()
            );
        }
    }

    #[test]
    fn incomplete_machine_declarations_do_not_fall_back_to_a_source_path() {
        let mut fixture = Fixture::new();
        let symbol = fixture.symbol("size");
        assert!(
            fixture
                .program
                .normalized_hermetic_symbol_identity(symbol)
                .unwrap_err()
                .contains("no retained declaration")
        );
        fixture
            .program
            .push_machine(crate::source_state::machine::Machine {
                symbol,
                name: Identifier::generated("size"),
                ..Default::default()
            });
        assert!(
            fixture
                .program
                .normalized_hermetic_symbol_identity(symbol)
                .unwrap_err()
                .contains("no complete callable identity")
        );
    }

    #[test]
    fn closed_requirement_identities_retain_template_and_all_arguments() {
        let mut fixture = Fixture::new();
        let receiver = fixture.symbol("Hooks");
        let other_type = fixture.named("Payload");
        let seven = fixture.integer(7);
        let seven = fixture.index(seven);
        let eight = fixture.integer(8);
        let eight = fixture.index(eight);
        let scalar = fixture.u64_type;
        let program = &mut fixture.program;
        let template = program
            .symbols
            .insert_generated_children(receiver, [(SymbolKind::State, "send")])
            .start();
        let binders = program.symbols.insert_generated_children(
            template,
            [
                (SymbolKind::TypeParameter, "T"),
                (SymbolKind::TypeParameter, "N"),
                (SymbolKind::TypeParameter, "V"),
            ],
        );
        let kinds = [
            TypeParameterKind::Type,
            TypeParameterKind::Const {
                type_reference: scalar,
            },
            TypeParameterKind::Value {
                type_reference: scalar,
            },
        ];
        let parameters =
            program.data_type_parameters.insert_many(
                ["T", "N", "V"].into_iter().zip(kinds).enumerate().map(
                    |(ordinal, (name, kind))| TypeParameter {
                        symbol: binders.handle_at(u32::try_from(ordinal).unwrap()),
                        name: Identifier::generated(name),
                        kind,
                        ..Default::default()
                    },
                ),
            );
        let mut declaration = TraitDefinition {
            symbol: receiver,
            name: Identifier::generated("Hooks"),
            is_boundary: true,
            ..Default::default()
        };
        program.push_trait_machine_signature(
            &mut declaration,
            StateSignature {
                symbol: template,
                name: Identifier::generated("send"),
                type_parameters: parameters,
                return_type: scalar,
                ..Default::default()
            },
        );
        let environment = AppliedTraitScope::abstract_scope(&declaration).environment();
        program.push_trait_definition(declaration);
        let close = |program: &mut crate::source_state::TypedTrees,
                     values: [StaticMachineBindingValue; 3]| {
            let actuals = values.each_ref().map(|value| StaticMachineArgument {
                type_reference: match value {
                    StaticMachineBindingValue::Type(reference)
                    | StaticMachineBindingValue::Const(reference)
                    | StaticMachineBindingValue::RuntimeValue {
                        type_reference: reference,
                        ..
                    } => *reference,
                    _ => unreachable!("the fixture supplies only types and values"),
                },
                ..Default::default()
            });
            let application = program.expression_table.retain_static_machine_application(
                template,
                Identifier::generated("send"),
                &actuals,
            );
            let source = program
                .expression_table
                .static_machine_application_mut(application);
            source.binding_declaration = template;
            source.lexical_owner = receiver;
            let bindings = values
                .into_iter()
                .enumerate()
                .map(|(ordinal, value)| StaticMachineBinding {
                    parameter: binders.handle_at(u32::try_from(ordinal).unwrap()),
                    value,
                })
                .collect::<Vec<_>>();
            program
                .expression_table
                .set_static_machine_application_bindings(application, &bindings);
            program
                .expression_table
                .set_static_machine_application_lifetimes(application, template, &[]);
            let instance = program
                .instantiate_requirement_application(&environment, template, &[], application)
                .unwrap();
            (instance, application)
        };
        use StaticMachineBindingValue::{Const, RuntimeValue, Type};
        let (first, source) = close(program, [Type(scalar), Const(seven), Const(seven)]);
        assert_eq!(
            first,
            close(program, [Type(scalar), Const(seven), Const(seven)]).0
        );
        let second_type = close(program, [Type(other_type), Const(seven), Const(seven)]).0;
        let second_const = close(program, [Type(scalar), Const(eight), Const(seven)]).0;
        let runtime = close(
            program,
            [
                Type(scalar),
                Const(seven),
                RuntimeValue {
                    type_reference: scalar,
                    subject: SymbolHandle::invalid(),
                    expression: Default::default(),
                },
            ],
        )
        .0;
        let identities = [first, second_type, second_const, runtime].map(|symbol| {
            assert_eq!(
                program.symbols.symbol_provenance_source_span(symbol),
                program.symbols.symbol_provenance_source_span(template)
            );
            program.normalized_hermetic_symbol_identity(symbol).unwrap()
        });
        for (ordinal, identity) in identities.iter().enumerate() {
            assert!(
                identity.contains(&atom(
                    CoordinateTag::Template,
                    &program
                        .normalized_hermetic_symbol_identity(template)
                        .unwrap(),
                ))
            );
            assert!(
                identities[..ordinal]
                    .iter()
                    .all(|previous| previous != identity)
            );
        }
        for kind in ["type", "const"] {
            assert!(
                identities[0].contains(&atom(Label::Kind, kind)),
                "missing {kind} argument category in {:?}",
                identities[0],
            );
        }
        assert!(
            identities[3].contains("runtime-value-carrier"),
            "missing runtime argument category in {:?}",
            identities[3],
        );
        program
            .expression_table
            .static_machine_application_mut(source)
            .binding_declaration = receiver;
        assert!(program.normalized_hermetic_symbol_identity(first).is_err());
        program
            .expression_table
            .static_machine_application_mut(source)
            .binding_declaration = template;
        program
            .expression_table
            .set_static_machine_application_bindings(source, &[]);
        assert!(program.normalized_hermetic_symbol_identity(first).is_err());
        assert!(
            program
                .normalized_hermetic_symbol_identity(SymbolHandle::invalid())
                .is_err()
        );
        assert!(
            program
                .normalized_hermetic_symbol_identity(SymbolHandle::from_parts(u32::MAX, 1))
                .is_err()
        );
    }
}

#[cfg(test)]
mod nested_callback_region_tests {
    use crate::source_inputs::SourceMap;
    use crate::source_state::TypedTrees;
    use crate::source_state::callable_signature_shapes::CallableShapeMismatch;
    use crate::source_state::callable_values::RuntimeCallableContract;
    use crate::source_state::machine::Machine;
    use crate::source_state::name::Identifier;
    use crate::source_state::signature::{StateParameter, StateSignature};
    use crate::source_state::state::State;
    use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
    use crate::source_symbols::SymbolTableBuilder;
    use semantic_vocabulary::PackageKeyIdentity;
    use source_admission::SourceOrigin;
    use source_text::{SourceSpan, Span};
    use std::path::PathBuf;
    use std::sync::Arc;
    use symbols::{SymbolKind, SymbolNameRef};

    fn reference(
        program: &mut TypedTrees,
        unit: TypeReferenceHandle,
        lifetime: &str,
    ) -> TypeReferenceHandle {
        program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: unit,
                access: language_core::ReferenceAccess::Shared,
                lifetime: Some(Identifier::from(lifetime)),
            })
    }

    fn compare(swapped: bool) -> Vec<CallableShapeMismatch> {
        let mut sources = SourceMap::default();
        let source = sources
            .add_with_metadata(
                PathBuf::from("nested_callback_regions/nested_callback_regions.omg"),
                "environment".to_owned(),
                PathBuf::from("nested_callback_regions"),
                PackageKeyIdentity::from_digest([7; 32]),
                SourceOrigin::User,
            )
            .source_id;
        let mut symbols = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
        let environment = symbols.insert_root(
            SymbolKind::Machine,
            SymbolNameRef::Source(SourceSpan::new(source, Span::new(0, "environment".len()))),
        );
        let environment_entry = symbols
            .insert_children(
                environment,
                [(SymbolKind::State, SymbolNameRef::Static("entry"))],
            )
            .handle_at(0);
        let callback = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("callback"));
        let callback_entry = symbols
            .insert_children(
                callback,
                [(SymbolKind::State, SymbolNameRef::Static("entry"))],
            )
            .handle_at(0);
        let required_parameter = symbols.insert_root(
            SymbolKind::Parameter,
            SymbolNameRef::Static("required_value"),
        );
        let supplied_parameter = symbols.insert_root(
            SymbolKind::Parameter,
            SymbolNameRef::Static("supplied_value"),
        );
        let required_contract = symbols.insert_root(
            SymbolKind::CallableContract,
            SymbolNameRef::Static("required_contract"),
        );
        let supplied_contract = symbols.insert_root(
            SymbolKind::CallableContract,
            SymbolNameRef::Static("supplied_contract"),
        );
        let formals = [required_contract, supplied_contract].map(|owner| {
            let children = symbols.insert_children(
                owner,
                [
                    (SymbolKind::Parameter, SymbolNameRef::Static("first")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("second")),
                ],
            );
            [children.handle_at(0), children.handle_at(1)]
        });
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let states = program.machine_states.insert_many([State {
            symbol: environment_entry,
            return_type: unit,
            ..Default::default()
        }]);
        // The enclosing borrowed region has a real declaration owner, separate
        // from either callable type's universally quantified invocation binder.
        program.push_machine(Machine {
            symbol: environment,
            name: Identifier::from("environment"),
            lifetime_parameters: vec![Identifier::from("captured")],
            states,
            ..Default::default()
        });
        let mut contracts = Vec::new();
        for (position, (owner, lexical_owner, own_lifetime, parameters)) in [
            (
                required_contract,
                environment,
                "local",
                ["local", "captured"],
            ),
            (
                supplied_contract,
                callback,
                "renamed",
                if swapped {
                    ["chosen", "renamed"]
                } else {
                    ["renamed", "chosen"]
                },
            ),
        ]
        .into_iter()
        .enumerate()
        {
            let parameters = parameters
                .into_iter()
                .zip(formals[position])
                .map(|(lifetime, symbol)| {
                    let type_reference = reference(&mut program, unit, lifetime);
                    StateParameter {
                        symbol,
                        name: Identifier::generated(program.symbols.name(symbol)),
                        type_reference,
                        ..Default::default()
                    }
                })
                .collect::<Vec<_>>();
            let parameters = program.state_parameters.insert_many(parameters);
            let contract = program
                .runtime_callable_contracts
                .insert(RuntimeCallableContract {
                    signature: StateSignature {
                        symbol: owner,
                        lifetime_parameters: vec![Identifier::from(own_lifetime)],
                        parameters,
                        return_type: unit,
                        ..Default::default()
                    },
                    lexical_owner,
                    ..Default::default()
                });
            contracts.push(
                program
                    .type_reference_table
                    .insert(TypeReferenceNode::Callable { contract }),
            );
        }
        let required = StateSignature {
            symbol: environment,
            parameters: program.state_parameters.insert_many([StateParameter {
                symbol: required_parameter,
                type_reference: contracts[0],
                ..Default::default()
            }]),
            return_type: unit,
            ..Default::default()
        };
        let parameters = program.state_parameters.insert_many([StateParameter {
            symbol: supplied_parameter,
            type_reference: contracts[1],
            ..Default::default()
        }]);
        let states = program.machine_states.insert_many([State {
            symbol: callback_entry,
            parameters,
            return_type: unit,
            ..Default::default()
        }]);
        let callback = Machine {
            symbol: callback,
            name: Identifier::from("callback"),
            lifetime_parameters: vec![Identifier::from("chosen")],
            states,
            ..Default::default()
        };
        program.push_machine(callback.clone());
        program
            .compare_callback_signature_types(&required, &callback, &[], &[])
            .expect("the nested callable types have complete owned signatures")
    }

    #[test]
    fn callback_nested_binders_alpha_rename_and_outer_captures_still_instantiate() {
        assert!(compare(false).is_empty());
    }

    #[test]
    fn callback_nested_binders_cannot_exchange_own_and_captured_regions() {
        assert_eq!(
            compare(true),
            vec![CallableShapeMismatch::ParameterType { position: 0 }]
        );
    }
}

#[cfg(test)]
mod declared_array_extent_tests {
    use super::super::package_policy_reading_tests::fixture::Fixture;
    use super::super::{
        AppliedTypeIdentityScope, IndexIdentityArgument, LifetimeParameterIdentity,
        portable_applied_type_identity,
    };
    use crate::source_state::machine::Machine;
    use crate::source_state::name::Identifier;
    use crate::source_state::types::FixedArrayLength;
    use application_identity::type_identity::malformed_identity_offset;

    #[test]
    fn scoped_declared_array_extents_retain_parseable_index_recipes() {
        let mut fixture = Fixture::new();
        let owner = fixture.symbol("size");
        fixture.program.push_machine(Machine {
            symbol: owner,
            name: Identifier::generated("size"),
            lifetime_parameters: vec![Identifier::generated("region")],
            ..Default::default()
        });
        let lifetimes = [(
            LifetimeParameterIdentity {
                declaration: owner,
                ordinal: 0,
            },
            0,
        )];
        let n = fixture.symbol("N");
        let binders = [(n, "type-parameter:0".to_owned())];
        let literal = fixture.array(FixedArrayLength::Literal(12288));
        let other_literal = fixture.array(FixedArrayLength::Literal(12289));
        let parameter = fixture.array(FixedArrayLength::ConstParameter {
            symbol: n,
            name: Identifier::generated("N"),
        });
        let width = fixture.symbol("WIDTH");
        let declared = fixture.array(FixedArrayLength::ConstParameter {
            symbol: width,
            name: Identifier::generated("WIDTH"),
        });
        let integer = fixture.integer(12288);
        let expression = fixture.index(integer);
        let expression = fixture.array(FixedArrayLength::Expression(expression));
        let replacement = fixture.spelled("12288");
        let substitutions = [(n, replacement)];
        let plain_literal = fixture.render(literal, &binders, &[]);
        assert_eq!(
            fixture.render(parameter, &binders, &substitutions),
            plain_literal
        );
        assert_eq!(fixture.render(expression, &binders, &[]), plain_literal);
        for scope in [&[][..], &lifetimes[..]] {
            let render = |reference, replacements: &[_]| {
                fixture
                    .render_in_lifetime_scope(reference, owner, scope, &binders, replacements)
                    .expect("a complete array declaration has an exact identity")
            };
            let literal_identity = render(literal, &[]);
            assert_eq!(
                malformed_identity_offset(&literal_identity),
                None,
                "the actual scoped formatter must emit a canonical array extent: {literal_identity}"
            );
            assert_eq!(
                literal_identity, plain_literal,
                "tracking a region scope cannot change this array"
            );
            let substituted = render(parameter, &substitutions);
            let expression_identity = render(expression, &[]);
            assert_eq!(
                literal_identity, substituted,
                "substitution preserves the literal index"
            );
            assert_eq!(
                literal_identity, expression_identity,
                "literal recipes normalize alike"
            );
            assert_ne!(
                literal_identity,
                render(other_literal, &[]),
                "the extent remains part of identity"
            );
            for identity in [
                literal_identity,
                render(parameter, &[]),
                render(declared, &[]),
                expression_identity,
            ] {
                assert_eq!(malformed_identity_offset(&identity), None, "{identity}");
            }
        }
        // Unscoped declarations retain their existing literal/const forms, and
        // the canonical reader must continue to accept those too.
        for reference in [literal, parameter, declared, expression] {
            let identity = fixture.render(reference, &binders, &[]);
            assert_eq!(malformed_identity_offset(&identity), None, "{identity}");
        }
    }

    #[test]
    fn applied_array_extents_use_the_same_selected_constant_value() {
        use crate::source_state::expression::StaticMachineArgument;
        use numeric_literals::IntegerLiteral;

        let mut fixture = Fixture::new();
        let n = fixture.symbol("N");
        let parameter = fixture.array(FixedArrayLength::ConstParameter {
            symbol: n,
            name: Identifier::generated("N"),
        });
        let literal = fixture.array(FixedArrayLength::Literal(12288));
        let expected = fixture.render(literal, &[], &[]);
        let expression = fixture.integer(12288);
        let reference = fixture.index(expression);
        let selected = StaticMachineArgument {
            const_literal: Some(IntegerLiteral::from_value(12288)),
            ..Default::default()
        };
        let typed_selected = StaticMachineArgument {
            type_reference: reference,
            ..Default::default()
        };
        for argument in [
            IndexIdentityArgument::Expression(expression),
            IndexIdentityArgument::TypeReference(reference),
            IndexIdentityArgument::StaticArgument(&selected),
            IndexIdentityArgument::StaticArgument(&typed_selected),
        ] {
            let arguments = [(n, argument)];
            let scopes = [AppliedTypeIdentityScope {
                declaration: fixture.symbol("Container"),
                argument_owner: fixture.symbol("size"),
                arguments: &arguments,
                lifetimes: &[],
            }];
            let identity = portable_applied_type_identity(
                &fixture.program,
                parameter,
                fixture.symbol("size"),
                &scopes,
            )
            .expect("a selected constant keeps its exact array identity");
            let identity = fixture.program.type_identity_text(identity).unwrap();
            assert_eq!(identity, expected);
            assert_eq!(malformed_identity_offset(&identity), None);
        }
    }

    #[test]
    fn array_extent_applications_refuse_type_only_operands() {
        use crate::source_state::types::TypeReferenceNode;
        let mut fixture = Fixture::new();
        let n = fixture.symbol("N");
        let parameter = fixture.array(FixedArrayLength::ConstParameter {
            symbol: n,
            name: Identifier::generated("N"),
        });
        assert!(
            fixture
                .render_in_lifetime_scope(
                    parameter,
                    fixture.symbol("size"),
                    &[],
                    &[(n, "type-parameter:0".to_owned())],
                    &[]
                )
                .is_some(),
            "the matching const binder is a valid extent"
        );
        let value = fixture.integer(4);
        let value = fixture.index(value);
        let data = fixture.named("Payload");
        let unit = fixture.type_node(TypeReferenceNode::Unit);
        let reference = fixture.type_node(TypeReferenceNode::Reference {
            referee: fixture.u64_type,
            access: language_core::ReferenceAccess::Shared,
            lifetime: None,
        });
        for argument in [
            IndexIdentityArgument::TypeArgument(value),
            IndexIdentityArgument::TypeReference(fixture.u64_type),
            IndexIdentityArgument::TypeReference(data),
            IndexIdentityArgument::TypeReference(unit),
            IndexIdentityArgument::TypeReference(reference),
        ] {
            let arguments = [(n, argument)];
            let scopes = [AppliedTypeIdentityScope {
                declaration: fixture.symbol("Container"),
                argument_owner: fixture.symbol("size"),
                arguments: &arguments,
                lifetimes: &[],
            }];
            assert!(
                portable_applied_type_identity(
                    &fixture.program,
                    parameter,
                    fixture.symbol("size"),
                    &scopes,
                )
                .is_none(),
                "a type operand cannot become an extent value"
            );
        }
        let t = fixture.symbol("T");
        let type_parameter = fixture.array(FixedArrayLength::ConstParameter {
            symbol: t,
            name: Identifier::generated("T"),
        });
        assert!(
            fixture
                .render_in_lifetime_scope(
                    type_parameter,
                    fixture.symbol("size"),
                    &[],
                    &[(t, "type-parameter:0".to_owned())],
                    &[]
                )
                .is_none()
        );
    }

    #[test]
    fn array_extent_folding_preserves_carriers_and_refuses_unrepresented_policies() {
        use crate::source_state::expression::{
            BinaryOperator, ExpressionNode, TableBinaryExpression,
        };
        use numeric_literals::{IntegerLanding, IntegerLiteral, LandedIntegerType};
        use numerics::arithmetic::ArithmeticDomain;
        let mut fixture = Fixture::new();
        let typed = |value, carrier| {
            IntegerLiteral::from_value(value).with_landing(IntegerLanding {
                landed_type: LandedIntegerType::from_name(carrier).unwrap(),
                domain: ArithmeticDomain::Exact,
            })
        };
        let impossible = fixture.array(FixedArrayLength::Literal(256));
        let expected256 = fixture.render(impossible, &[], &[]);
        for carrier in ["u8", "u16"] {
            let left = fixture.expression(ExpressionNode::Integer(typed(255, carrier)));
            let right = fixture.expression(ExpressionNode::Integer(typed(1, carrier)));
            for policy in [ArithmeticDomain::Wrapping, ArithmeticDomain::Saturating] {
                let expression =
                    fixture.expression(ExpressionNode::Binary(TableBinaryExpression {
                        left,
                        right,
                        operator: BinaryOperator::Add,
                        policy,
                        policy_operands: None,
                        negation: false,
                    }));
                let expression = fixture.index(expression);
                let array = fixture.array(FixedArrayLength::Expression(expression));
                assert!(
                    fixture
                        .render_in_lifetime_scope(array, fixture.symbol("size"), &[], &[], &[])
                        .is_none(),
                    "raw policy syntax has no complete carrier-aware canonical identity"
                );
            }
        }
        let left = fixture.expression(ExpressionNode::Integer(typed(255, "u8")));
        let right = fixture.expression(ExpressionNode::Integer(typed(1, "u8")));
        let overflow = fixture.expression(ExpressionNode::Binary(TableBinaryExpression {
            left,
            right,
            operator: BinaryOperator::Add,
            policy: ArithmeticDomain::Exact,
            policy_operands: None,
            negation: false,
        }));
        let overflow = fixture.index(overflow);
        let overflow = fixture.array(FixedArrayLength::Expression(overflow));
        assert_ne!(
            fixture.render(overflow, &[], &[]),
            expected256,
            "typed overflow cannot be folded as anonymous arithmetic"
        );
        let left = fixture.expression(ExpressionNode::Integer(IntegerLiteral::from_value(255)));
        let right = fixture.expression(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
        let sum = fixture.binary(left, BinaryOperator::Add, right);
        let sum = fixture.index(sum);
        let sum = fixture.array(FixedArrayLength::Expression(sum));
        assert_eq!(fixture.render(sum, &[], &[]), expected256);
        let seven = fixture.expression(ExpressionNode::Integer(IntegerLiteral::from_value(7)));
        let two = fixture.expression(ExpressionNode::Integer(IntegerLiteral::from_value(2)));
        let division = fixture.binary(seven, BinaryOperator::Divide, two);
        let division = fixture.index(division);
        let division = fixture.array(FixedArrayLength::Expression(division));
        let three = fixture.array(FixedArrayLength::Literal(3));
        assert_ne!(
            fixture.render(division, &[], &[]),
            fixture.render(three, &[], &[]),
            "anonymous rational division is not truncating integer division"
        );
    }

    #[test]
    fn scoped_array_extents_keep_invalid_application_and_region_refusals() {
        let mut fixture = Fixture::new();
        let owner = fixture.symbol("size");
        fixture.program.push_machine(Machine {
            symbol: owner,
            name: Identifier::generated("size"),
            lifetime_parameters: vec![Identifier::generated("region")],
            ..Default::default()
        });
        let n = fixture.symbol("N");
        let binders = [(n, "type-parameter:0".to_owned())];
        let parameter = fixture.array(FixedArrayLength::ConstParameter {
            symbol: n,
            name: Identifier::generated("N"),
        });
        let negative = fixture.integer(-1);
        let negative = fixture.index(negative);
        assert!(
            fixture
                .render_in_lifetime_scope(parameter, owner, &[], &binders, &[(n, negative)])
                .is_none(),
            "normalizing an index recipe cannot admit a negative array extent"
        );
        let self_reference = fixture.named("N");
        assert!(
            fixture
                .render_in_lifetime_scope(parameter, owner, &[], &binders, &[(n, self_reference)])
                .is_none(),
            "a cyclic substitution cannot produce a partial exact identity"
        );
        let unknown_region = [(
            LifetimeParameterIdentity {
                declaration: owner,
                ordinal: 1,
            },
            0,
        )];
        assert!(
            fixture
                .render_in_lifetime_scope(parameter, owner, &unknown_region, &binders, &[])
                .is_none(),
            "the new extent framing cannot admit a foreign region"
        );
    }

    #[test]
    fn represented_policy_index_identities_preserve_carriers_policies_and_refuse_malformed_shapes()
    {
        use crate::source_state::expression::{
            BinaryOperator, ExpressionNode, TableBinaryExpression,
        };
        use application_identity::type_identity::{
            TypeIdentityPackageOwnerVisitor, TypeIdentityVisitError,
            visit_type_identity_package_owners,
        };
        use numeric_literals::{IntegerLanding, IntegerLiteral, LandedIntegerType};
        use numerics::arithmetic::ArithmeticDomain;
        use numerics::integer_carrier::FixedInteger;

        struct NoOwners;
        impl TypeIdentityPackageOwnerVisitor for NoOwners {
            fn enter(&mut self) -> Result<(), TypeIdentityVisitError> {
                Ok(())
            }
            fn leave(&mut self) {}
            fn reserve(&mut self, _: usize) -> Result<(), TypeIdentityVisitError> {
                Ok(())
            }
            fn package_owner(&mut self, _: [u8; 32]) -> Result<(), TypeIdentityVisitError> {
                Ok(())
            }
            fn embedded_name(&mut self, _: &str) -> Result<(), TypeIdentityVisitError> {
                Ok(())
            }
        }

        let u8_carrier = FixedInteger::U8;
        let u16_carrier = FixedInteger::unsigned(16);
        let u32_carrier = FixedInteger::unsigned(32);

        let mut fixture = Fixture::new();
        let owner = fixture.symbol("size");
        let typed = |value, carrier| {
            IntegerLiteral::from_value(value).with_landing(IntegerLanding {
                landed_type: LandedIntegerType::Fixed(carrier),
                domain: ArithmeticDomain::Exact,
            })
        };
        let render_binary = |fixture: &mut Fixture,
                             left_val,
                             left_carrier,
                             right_val,
                             right_carrier,
                             operator,
                             policy,
                             policy_operands| {
            let left = fixture.expression(ExpressionNode::Integer(typed(left_val, left_carrier)));
            let right =
                fixture.expression(ExpressionNode::Integer(typed(right_val, right_carrier)));
            let expr = fixture.expression(ExpressionNode::Binary(TableBinaryExpression {
                left,
                right,
                operator,
                policy,
                policy_operands,
                negation: false,
            }));
            let idx = fixture.index(expr);
            let arr = fixture.array(FixedArrayLength::Expression(idx));
            (
                expr,
                fixture.render_in_lifetime_scope(arr, owner, &[], &[], &[]),
            )
        };

        let (wrap_u8_expr, wrap_u8) = render_binary(
            &mut fixture,
            255,
            u8_carrier,
            1,
            u8_carrier,
            BinaryOperator::Add,
            ArithmeticDomain::Wrapping,
            Some([u8_carrier, u8_carrier]),
        );
        let wrap_u8 = wrap_u8.expect("represented Wrapping u8 addition publishes an identity");
        assert!(
            visit_type_identity_package_owners(&wrap_u8, &mut NoOwners).is_ok(),
            "canonical reader must accept {wrap_u8}"
        );

        let (wrap_u16_expr, wrap_u16) = render_binary(
            &mut fixture,
            255,
            u16_carrier,
            1,
            u16_carrier,
            BinaryOperator::Add,
            ArithmeticDomain::Wrapping,
            Some([u16_carrier, u16_carrier]),
        );
        let wrap_u16 = wrap_u16.expect("represented Wrapping u16 addition publishes an identity");
        assert!(
            visit_type_identity_package_owners(&wrap_u16, &mut NoOwners).is_ok(),
            "canonical reader must accept {wrap_u16}"
        );
        assert_ne!(
            wrap_u8, wrap_u16,
            "carrier width must remain distinct in canonical policy identities"
        );
        assert!(
            !fixture
                .program
                .expression_table
                .expressions_structurally_equal(wrap_u8_expr, wrap_u16_expr),
            "structural equality must distinguish policy_operands"
        );

        let (_, sat_u8) = render_binary(
            &mut fixture,
            255,
            u8_carrier,
            1,
            u8_carrier,
            BinaryOperator::Add,
            ArithmeticDomain::Saturating,
            Some([u8_carrier, u8_carrier]),
        );
        let sat_u8 = sat_u8.expect("represented Saturating u8 addition publishes an identity");
        let (_, trap_u8) = render_binary(
            &mut fixture,
            255,
            u8_carrier,
            1,
            u8_carrier,
            BinaryOperator::Add,
            ArithmeticDomain::Trapping,
            Some([u8_carrier, u8_carrier]),
        );
        let trap_u8 = trap_u8.expect("represented Trapping u8 addition publishes an identity");
        assert_ne!(wrap_u8, sat_u8);
        assert_ne!(wrap_u8, trap_u8);
        assert_ne!(sat_u8, trap_u8);

        let (_, shift_u8_count) = render_binary(
            &mut fixture,
            1,
            u32_carrier,
            5,
            u8_carrier,
            BinaryOperator::ShiftLeft,
            ArithmeticDomain::Wrapping,
            Some([u32_carrier, u8_carrier]),
        );
        let shift_u8_count =
            shift_u8_count.expect("shift with distinct value and count carriers publishes");
        assert!(visit_type_identity_package_owners(&shift_u8_count, &mut NoOwners).is_ok());
        let (_, shift_u16_count) = render_binary(
            &mut fixture,
            1,
            u32_carrier,
            5,
            u16_carrier,
            BinaryOperator::ShiftLeft,
            ArithmeticDomain::Wrapping,
            Some([u32_carrier, u16_carrier]),
        );
        let shift_u16_count = shift_u16_count.expect("shift with u16 count publishes");
        assert!(visit_type_identity_package_owners(&shift_u16_count, &mut NoOwners).is_ok());
        assert_ne!(
            shift_u8_count, shift_u16_count,
            "shift count carrier must remain distinct in canonical policy identities"
        );

        let (_, mismatched_non_shift) = render_binary(
            &mut fixture,
            1,
            u8_carrier,
            1,
            u16_carrier,
            BinaryOperator::Add,
            ArithmeticDomain::Wrapping,
            Some([u8_carrier, u16_carrier]),
        );
        assert!(
            mismatched_non_shift.is_none(),
            "non-shift policy operations with mismatched carriers must be refused"
        );

        let (_, unsupported_policy_op) = render_binary(
            &mut fixture,
            1,
            u8_carrier,
            1,
            u8_carrier,
            BinaryOperator::BitwiseAnd,
            ArithmeticDomain::Wrapping,
            Some([u8_carrier, u8_carrier]),
        );
        assert!(
            unsupported_policy_op.is_none(),
            "bitwise operations do not admit suffixed policy identities"
        );
    }
}

#[cfg(test)]
mod fixed_canonical_index_identity_tests {
    use super::super::package_policy_reading_tests::fixture::Fixture;
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_state::expression::{
        BinaryOperator, ExpressionHandle, ExpressionNode, NamePath, TableBinaryExpression,
        TableCallExpression, TableUnaryExpression, UnaryOperator,
    };
    use crate::source_state::name::Identifier;
    use crate::source_state::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
    use application_identity::type_identity::{
        TypeIdentityPackageOwnerVisitor, TypeIdentityVisitError, visit_type_identity_package_owners,
    };
    use numeric_literals::{IntegerLanding, IntegerLiteral, LandedIntegerType};
    use numerics::arithmetic::ArithmeticDomain;
    use numerics::integer_carrier::FixedInteger;
    use symbols::SymbolHandle;

    struct NoOwners;
    impl TypeIdentityPackageOwnerVisitor for NoOwners {
        fn enter(&mut self) -> Result<(), TypeIdentityVisitError> {
            Ok(())
        }
        fn leave(&mut self) {}
        fn reserve(&mut self, _: usize) -> Result<(), TypeIdentityVisitError> {
            Ok(())
        }
        fn package_owner(&mut self, _: [u8; 32]) -> Result<(), TypeIdentityVisitError> {
            Ok(())
        }
        fn embedded_name(&mut self, _: &str) -> Result<(), TypeIdentityVisitError> {
            Ok(())
        }
    }

    fn bind_const_param(
        fixture: &mut Fixture,
        symbol: SymbolHandle,
        name: &str,
        type_reference: TypeReferenceHandle,
    ) {
        fixture.program.data_type_parameters.insert(TypeParameter {
            symbol,
            name: Identifier::generated(name),
            kind: TypeParameterKind::Const { type_reference },
            ..Default::default()
        });
    }

    fn builtin_type(
        fixture: &mut Fixture,
        atom: symbols::BuiltinTypeAtom,
        name: &str,
    ) -> TypeReferenceHandle {
        let root = fixture.program.symbols.root();
        let symbol = fixture
            .program
            .symbols
            .get(root)
            .children
            .handle_at(atom.ordinal() as u32);
        assert_eq!(
            fixture.program.symbols.builtin_type_atom(symbol),
            Some(atom)
        );
        fixture.type_node(TypeReferenceNode::Named {
            symbol,
            name: Identifier::generated(name),
        })
    }

    fn name_expr(fixture: &mut Fixture, symbol: SymbolHandle, name: &str) -> ExpressionHandle {
        fixture
            .program
            .expression_table
            .insert_name_path(&NamePath::resolved(
                vec![Identifier::generated(name)],
                symbol,
                symbol,
            ))
    }

    fn int_expr(
        fixture: &mut Fixture,
        value: i64,
        carrier: Option<FixedInteger>,
    ) -> ExpressionHandle {
        let literal = match carrier {
            Some(fixed) => IntegerLiteral::from_value(value).with_landing(IntegerLanding {
                landed_type: LandedIntegerType::Fixed(fixed),
                domain: ArithmeticDomain::Exact,
            }),
            None => IntegerLiteral::from_value(value),
        };
        fixture.expression(ExpressionNode::Integer(literal))
    }

    fn bin(
        fixture: &mut Fixture,
        left: ExpressionHandle,
        operator: BinaryOperator,
        right: ExpressionHandle,
    ) -> ExpressionHandle {
        fixture.expression(ExpressionNode::Binary(TableBinaryExpression {
            left,
            right,
            operator,
            policy: ArithmeticDomain::Exact,
            policy_operands: None,
            negation: false,
        }))
    }

    fn policy_bin(
        fixture: &mut Fixture,
        left: ExpressionHandle,
        operator: BinaryOperator,
        policy: ArithmeticDomain,
        carrier: FixedInteger,
        right: ExpressionHandle,
    ) -> ExpressionHandle {
        fixture.expression(ExpressionNode::Binary(TableBinaryExpression {
            left,
            right,
            operator,
            policy,
            policy_operands: Some([carrier, carrier]),
            negation: false,
        }))
    }

    fn render_index(
        fixture: &mut Fixture,
        owner: SymbolHandle,
        binders: &[(SymbolHandle, String)],
        substitutions: &[(SymbolHandle, TypeReferenceHandle)],
        expression: ExpressionHandle,
    ) -> String {
        let index_ref = fixture.index(expression);
        let rendered = fixture
            .render_in_lifetime_scope(index_ref, owner, &[], binders, substitutions)
            .expect("well-formed index expression publishes an identity");
        assert_eq!(
            visit_type_identity_package_owners(&rendered, &mut NoOwners),
            Ok(()),
            "canonical identity reader must accept {rendered}"
        );
        rendered
    }

    #[test]
    fn exact_core_integer_operations_canonicalize_ac_units_without_distributing_or_annihilating() {
        let mut fixture = Fixture::new();
        let owner = fixture.symbol("size");
        let u64_ty = fixture.u64_type;
        let a_sym = fixture.symbol("N");
        let b_sym = fixture.symbol("V");
        let c_sym = fixture.symbol("LIMIT");
        let x_sym = fixture.symbol("WIDTH");
        let y_sym = fixture.symbol("left");
        for (sym, name) in [
            (a_sym, "N"),
            (b_sym, "V"),
            (c_sym, "LIMIT"),
            (x_sym, "WIDTH"),
            (y_sym, "left"),
        ] {
            bind_const_param(&mut fixture, sym, name, u64_ty);
        }
        let binders = [
            (a_sym, "const:0".to_owned()),
            (b_sym, "const:1".to_owned()),
            (c_sym, "const:2".to_owned()),
        ];

        let a = name_expr(&mut fixture, a_sym, "N");
        let b = name_expr(&mut fixture, b_sym, "V");
        let c = name_expr(&mut fixture, c_sym, "LIMIT");
        let zero = int_expr(&mut fixture, 0, Some(FixedInteger::U64));
        let one = int_expr(&mut fixture, 1, Some(FixedInteger::U64));
        let two = int_expr(&mut fixture, 2, Some(FixedInteger::U64));
        let three = int_expr(&mut fixture, 3, Some(FixedInteger::U64));
        let five = int_expr(&mut fixture, 5, Some(FixedInteger::U64));

        // Commutativity and associativity for Exact + and *.
        let ab = bin(&mut fixture, a, BinaryOperator::Add, b);
        let ba = bin(&mut fixture, b, BinaryOperator::Add, a);
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], ab),
            render_index(&mut fixture, owner, &binders, &[], ba)
        );

        let ab_c = bin(&mut fixture, ab, BinaryOperator::Add, c);
        let bc = bin(&mut fixture, b, BinaryOperator::Add, c);
        let a_bc = bin(&mut fixture, a, BinaryOperator::Add, bc);
        let ca = bin(&mut fixture, c, BinaryOperator::Add, a);
        let ca_b = bin(&mut fixture, ca, BinaryOperator::Add, b);
        let k_ab_c = render_index(&mut fixture, owner, &binders, &[], ab_c);
        assert_eq!(
            k_ab_c,
            render_index(&mut fixture, owner, &binders, &[], a_bc)
        );
        assert_eq!(
            k_ab_c,
            render_index(&mut fixture, owner, &binders, &[], ca_b)
        );

        // Neutral removal for +, *, -, |, ^.
        let a_plus_0 = bin(&mut fixture, a, BinaryOperator::Add, zero);
        let zero_plus_a = bin(&mut fixture, zero, BinaryOperator::Add, a);
        let a_mul_1 = bin(&mut fixture, a, BinaryOperator::Multiply, one);
        let a_sub_0 = bin(&mut fixture, a, BinaryOperator::Subtract, zero);
        let zero_sub_a = bin(&mut fixture, zero, BinaryOperator::Subtract, a);
        let a_or_0 = bin(&mut fixture, a, BinaryOperator::BitwiseOr, zero);
        let a_xor_0 = bin(&mut fixture, a, BinaryOperator::BitwiseXor, zero);
        let k_a = render_index(&mut fixture, owner, &binders, &[], a);
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], a_plus_0),
            k_a
        );
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], zero_plus_a),
            k_a
        );
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], a_mul_1),
            k_a
        );
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], a_sub_0),
            k_a
        );
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], a_or_0),
            k_a
        );
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], a_xor_0),
            k_a
        );
        assert_ne!(
            render_index(&mut fixture, owner, &binders, &[], zero_sub_a),
            k_a,
            "left zero is not a subtraction neutral"
        );

        // No annihilation: A * 0 stays distinct from 0.
        let a_mul_0 = bin(&mut fixture, a, BinaryOperator::Multiply, zero);
        assert_ne!(
            render_index(&mut fixture, owner, &binders, &[], a_mul_0),
            render_index(&mut fixture, owner, &binders, &[], zero)
        );

        // No distributive expansion: A * (B + C) stays distinct from A * B + A * C.
        let a_mul_bc = bin(&mut fixture, a, BinaryOperator::Multiply, bc);
        let a_mul_b = bin(&mut fixture, a, BinaryOperator::Multiply, b);
        let a_mul_c = bin(&mut fixture, a, BinaryOperator::Multiply, c);
        let ab_plus_ac = bin(&mut fixture, a_mul_b, BinaryOperator::Add, a_mul_c);
        assert_ne!(
            render_index(&mut fixture, owner, &binders, &[], a_mul_bc),
            render_index(&mut fixture, owner, &binders, &[], ab_plus_ac)
        );

        // Closed subexpression folding inside an open expression.
        let two_plus_three = bin(&mut fixture, two, BinaryOperator::Add, three);
        let a_plus_2_3 = bin(&mut fixture, a, BinaryOperator::Add, two_plus_three);
        let a_plus_5 = bin(&mut fixture, a, BinaryOperator::Add, five);
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], a_plus_2_3),
            render_index(&mut fixture, owner, &binders, &[], a_plus_5)
        );

        // Transparent substitution commutes with canonicalization:
        // substituting (X = A + B, Y = C) into X + Y matches (X = A, Y = B + C).
        let x = name_expr(&mut fixture, x_sym, "WIDTH");
        let y = name_expr(&mut fixture, y_sym, "left");
        let xy = bin(&mut fixture, x, BinaryOperator::Add, y);
        let ab_ref = fixture.index(ab);
        let bc_ref = fixture.index(bc);
        let a_ref = fixture.index(a);
        let c_ref = fixture.index(c);
        assert_eq!(
            render_index(
                &mut fixture,
                owner,
                &binders,
                &[(x_sym, ab_ref), (y_sym, c_ref)],
                xy
            ),
            render_index(
                &mut fixture,
                owner,
                &binders,
                &[(x_sym, a_ref), (y_sym, bc_ref)],
                xy
            )
        );

        // Exact overflow does not fold.
        let u8_255 = int_expr(&mut fixture, 255, Some(FixedInteger::U8));
        let u8_1 = int_expr(&mut fixture, 1, Some(FixedInteger::U8));
        let u8_0 = int_expr(&mut fixture, 0, Some(FixedInteger::U8));
        let exact_overflow = bin(&mut fixture, u8_255, BinaryOperator::Add, u8_1);
        let k_overflow = render_index(&mut fixture, owner, &binders, &[], exact_overflow);
        assert_ne!(
            k_overflow,
            render_index(&mut fixture, owner, &binders, &[], u8_0)
        );
        assert!(k_overflow.contains("add("));
    }

    #[test]
    fn policy_profiles_keep_signed_saturating_non_associative_and_trapping_untouched() {
        let mut fixture = Fixture::new();
        let owner = fixture.symbol("size");
        let i8_carrier = FixedInteger::signed(8);
        let u8_carrier = FixedInteger::U8;
        let i8_ty = builtin_type(
            &mut fixture,
            symbols::BuiltinTypeAtom::Integer(i8_carrier),
            "i8",
        );
        let u8_ty = builtin_type(
            &mut fixture,
            symbols::BuiltinTypeAtom::Integer(u8_carrier),
            "u8",
        );

        let a_i8 = fixture.symbol("N");
        let b_i8 = fixture.symbol("V");
        let c_i8 = fixture.symbol("LIMIT");
        let a_u8 = fixture.symbol("WIDTH");
        let b_u8 = fixture.symbol("left");
        let c_u8 = fixture.symbol("right");
        for (sym, name, ty) in [
            (a_i8, "N", i8_ty),
            (b_i8, "V", i8_ty),
            (c_i8, "LIMIT", i8_ty),
            (a_u8, "WIDTH", u8_ty),
            (b_u8, "left", u8_ty),
            (c_u8, "right", u8_ty),
        ] {
            bind_const_param(&mut fixture, sym, name, ty);
        }
        let binders = [
            (a_i8, "const:0".to_owned()),
            (b_i8, "const:1".to_owned()),
            (c_i8, "const:2".to_owned()),
            (a_u8, "const:3".to_owned()),
            (b_u8, "const:4".to_owned()),
            (c_u8, "const:5".to_owned()),
        ];

        let ai = name_expr(&mut fixture, a_i8, "N");
        let bi = name_expr(&mut fixture, b_i8, "V");
        let ci = name_expr(&mut fixture, c_i8, "LIMIT");
        let au = name_expr(&mut fixture, a_u8, "WIDTH");
        let bu = name_expr(&mut fixture, b_u8, "left");
        let cu = name_expr(&mut fixture, c_u8, "right");
        let i8_0 = int_expr(&mut fixture, 0, Some(i8_carrier));
        let u8_0 = int_expr(&mut fixture, 0, Some(u8_carrier));
        let u8_255 = int_expr(&mut fixture, 255, Some(u8_carrier));
        let u8_1 = int_expr(&mut fixture, 1, Some(u8_carrier));

        // Signed Saturating +| is commutative with neutral 0, NOT associative.
        let s_ab = policy_bin(
            &mut fixture,
            ai,
            BinaryOperator::Add,
            ArithmeticDomain::Saturating,
            i8_carrier,
            bi,
        );
        let s_ba = policy_bin(
            &mut fixture,
            bi,
            BinaryOperator::Add,
            ArithmeticDomain::Saturating,
            i8_carrier,
            ai,
        );
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], s_ab),
            render_index(&mut fixture, owner, &binders, &[], s_ba)
        );
        let s_ab_c = policy_bin(
            &mut fixture,
            s_ab,
            BinaryOperator::Add,
            ArithmeticDomain::Saturating,
            i8_carrier,
            ci,
        );
        let s_bc = policy_bin(
            &mut fixture,
            bi,
            BinaryOperator::Add,
            ArithmeticDomain::Saturating,
            i8_carrier,
            ci,
        );
        let s_a_bc = policy_bin(
            &mut fixture,
            ai,
            BinaryOperator::Add,
            ArithmeticDomain::Saturating,
            i8_carrier,
            s_bc,
        );
        assert_ne!(
            render_index(&mut fixture, owner, &binders, &[], s_ab_c),
            render_index(&mut fixture, owner, &binders, &[], s_a_bc),
            "signed saturating addition is not associative"
        );
        let s_a_0 = policy_bin(
            &mut fixture,
            ai,
            BinaryOperator::Add,
            ArithmeticDomain::Saturating,
            i8_carrier,
            i8_0,
        );
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], s_a_0),
            render_index(&mut fixture, owner, &binders, &[], ai)
        );

        // Unsigned Saturating +| IS associative and commutative.
        let us_ab = policy_bin(
            &mut fixture,
            au,
            BinaryOperator::Add,
            ArithmeticDomain::Saturating,
            u8_carrier,
            bu,
        );
        let us_ab_c = policy_bin(
            &mut fixture,
            us_ab,
            BinaryOperator::Add,
            ArithmeticDomain::Saturating,
            u8_carrier,
            cu,
        );
        let us_bc = policy_bin(
            &mut fixture,
            bu,
            BinaryOperator::Add,
            ArithmeticDomain::Saturating,
            u8_carrier,
            cu,
        );
        let us_a_bc = policy_bin(
            &mut fixture,
            au,
            BinaryOperator::Add,
            ArithmeticDomain::Saturating,
            u8_carrier,
            us_bc,
        );
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], us_ab_c),
            render_index(&mut fixture, owner, &binders, &[], us_a_bc)
        );

        // Wrapping +% is associative, commutative, and folds mod 2^w so AU +% (255u8 +% 1u8) == AU.
        let w_ab = policy_bin(
            &mut fixture,
            au,
            BinaryOperator::Add,
            ArithmeticDomain::Wrapping,
            u8_carrier,
            bu,
        );
        let w_ab_c = policy_bin(
            &mut fixture,
            w_ab,
            BinaryOperator::Add,
            ArithmeticDomain::Wrapping,
            u8_carrier,
            cu,
        );
        let w_bc = policy_bin(
            &mut fixture,
            bu,
            BinaryOperator::Add,
            ArithmeticDomain::Wrapping,
            u8_carrier,
            cu,
        );
        let w_a_bc = policy_bin(
            &mut fixture,
            au,
            BinaryOperator::Add,
            ArithmeticDomain::Wrapping,
            u8_carrier,
            w_bc,
        );
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], w_ab_c),
            render_index(&mut fixture, owner, &binders, &[], w_a_bc)
        );
        let wrap_zero = policy_bin(
            &mut fixture,
            u8_255,
            BinaryOperator::Add,
            ArithmeticDomain::Wrapping,
            u8_carrier,
            u8_1,
        );
        let au_plus_wrap_zero = policy_bin(
            &mut fixture,
            au,
            BinaryOperator::Add,
            ArithmeticDomain::Wrapping,
            u8_carrier,
            wrap_zero,
        );
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], au_plus_wrap_zero),
            render_index(&mut fixture, owner, &binders, &[], au)
        );

        // Trapping +! never reorders, reassociates, removes 0, or folds.
        let t_ab = policy_bin(
            &mut fixture,
            au,
            BinaryOperator::Add,
            ArithmeticDomain::Trapping,
            u8_carrier,
            bu,
        );
        let t_ba = policy_bin(
            &mut fixture,
            bu,
            BinaryOperator::Add,
            ArithmeticDomain::Trapping,
            u8_carrier,
            au,
        );
        assert_ne!(
            render_index(&mut fixture, owner, &binders, &[], t_ab),
            render_index(&mut fixture, owner, &binders, &[], t_ba)
        );
        let t_a_0 = policy_bin(
            &mut fixture,
            au,
            BinaryOperator::Add,
            ArithmeticDomain::Trapping,
            u8_carrier,
            u8_0,
        );
        assert_ne!(
            render_index(&mut fixture, owner, &binders, &[], t_a_0),
            render_index(&mut fixture, owner, &binders, &[], au)
        );

        // Cross-policy operations never flatten or collide.
        assert_ne!(
            render_index(&mut fixture, owner, &binders, &[], w_ab),
            render_index(&mut fixture, owner, &binders, &[], us_ab)
        );
    }

    #[test]
    fn non_core_calls_floats_and_unknown_carriers_never_simplify() {
        let mut fixture = Fixture::new();
        let owner = fixture.symbol("size");
        let f64_ty = builtin_type(&mut fixture, symbols::BuiltinTypeAtom::F64, "f64");
        let bool_ty = builtin_type(&mut fixture, symbols::BuiltinTypeAtom::Bool, "bool");
        let generic_t = fixture.symbol("T");
        let t_ty = fixture
            .program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: generic_t,
                name: Identifier::generated("T"),
            });

        let fx = fixture.symbol("N");
        let fy = fixture.symbol("V");
        let bp = fixture.symbol("LIMIT");
        let bq = fixture.symbol("WIDTH");
        let tx = fixture.symbol("left");
        let ty = fixture.symbol("right");
        let add_fn = fixture.symbol("Selected");
        for (sym, name, ty) in [
            (fx, "N", f64_ty),
            (fy, "V", f64_ty),
            (bp, "LIMIT", bool_ty),
            (bq, "WIDTH", bool_ty),
            (tx, "left", t_ty),
            (ty, "right", t_ty),
        ] {
            bind_const_param(&mut fixture, sym, name, ty);
        }
        let binders = [
            (fx, "const:0".to_owned()),
            (fy, "const:1".to_owned()),
            (bp, "const:2".to_owned()),
            (bq, "const:3".to_owned()),
            (tx, "const:4".to_owned()),
            (ty, "const:5".to_owned()),
        ];

        // Floats never commute.
        let fx_e = name_expr(&mut fixture, fx, "N");
        let fy_e = name_expr(&mut fixture, fy, "V");
        let f_xy = bin(&mut fixture, fx_e, BinaryOperator::Add, fy_e);
        let f_yx = bin(&mut fixture, fy_e, BinaryOperator::Add, fx_e);
        assert_ne!(
            render_index(&mut fixture, owner, &binders, &[], f_xy),
            render_index(&mut fixture, owner, &binders, &[], f_yx)
        );

        // Unknown/generic carrier T never commutes or removes 0.
        let tx_e = name_expr(&mut fixture, tx, "left");
        let ty_e = name_expr(&mut fixture, ty, "right");
        let t_xy = bin(&mut fixture, tx_e, BinaryOperator::Add, ty_e);
        let t_yx = bin(&mut fixture, ty_e, BinaryOperator::Add, tx_e);
        assert_ne!(
            render_index(&mut fixture, owner, &binders, &[], t_xy),
            render_index(&mut fixture, owner, &binders, &[], t_yx)
        );

        // User-defined calls never commute.
        let args_xy = fixture
            .program
            .expression_table
            .insert_expression_handles([tx_e, ty_e]);
        let args_yx = fixture
            .program
            .expression_table
            .insert_expression_handles([ty_e, tx_e]);
        let call_xy = fixture.expression(ExpressionNode::Call(Box::new(TableCallExpression {
            target_symbol: add_fn,
            target: Identifier::generated("Selected"),
            arguments: args_xy,
            ..Default::default()
        })));
        let call_yx = fixture.expression(ExpressionNode::Call(Box::new(TableCallExpression {
            target_symbol: add_fn,
            target: Identifier::generated("Selected"),
            arguments: args_yx,
            ..Default::default()
        })));
        assert_ne!(
            render_index(&mut fixture, owner, &binders, &[], call_xy),
            render_index(&mut fixture, owner, &binders, &[], call_yx)
        );

        // Booleans canonicalize &&/|| with neutrals true/false and !true == false, without annihilation.
        let bp_e = name_expr(&mut fixture, bp, "LIMIT");
        let bq_e = name_expr(&mut fixture, bq, "WIDTH");
        let b_true = fixture.expression(ExpressionNode::Boolean(true));
        let b_false = fixture.expression(ExpressionNode::Boolean(false));
        let not_true = fixture.expression(ExpressionNode::Unary(TableUnaryExpression {
            operator: UnaryOperator::LogicalNot,
            operand: b_true,
        }));
        let p_and_q = bin(&mut fixture, bp_e, BinaryOperator::And, bq_e);
        let q_and_p = bin(&mut fixture, bq_e, BinaryOperator::And, bp_e);
        let p_and_true = bin(&mut fixture, bp_e, BinaryOperator::And, b_true);
        let p_and_false = bin(&mut fixture, bp_e, BinaryOperator::And, b_false);
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], p_and_q),
            render_index(&mut fixture, owner, &binders, &[], q_and_p)
        );
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], p_and_true),
            render_index(&mut fixture, owner, &binders, &[], bp_e)
        );
        assert_eq!(
            render_index(&mut fixture, owner, &binders, &[], not_true),
            render_index(&mut fixture, owner, &binders, &[], b_false)
        );
        assert_ne!(
            render_index(&mut fixture, owner, &binders, &[], p_and_false),
            render_index(&mut fixture, owner, &binders, &[], b_false),
            "boolean conjunction does not annihilate open operands"
        );

        // Substituted array length folding produces canonical literal(5).
        let u64_ty = fixture.u64_type;
        let n_sym = fixture.symbol("spare");
        bind_const_param(&mut fixture, n_sym, "spare", u64_ty);
        let n_e = name_expr(&mut fixture, n_sym, "spare");
        let two = int_expr(&mut fixture, 2, Some(FixedInteger::U64));
        let three = int_expr(&mut fixture, 3, Some(FixedInteger::U64));
        let n_plus_2 = bin(&mut fixture, n_e, BinaryOperator::Add, two);
        let n_idx = fixture.index(n_plus_2);
        let arr_expr = fixture.array(FixedArrayLength::Expression(n_idx));
        let arr_lit = fixture.array(FixedArrayLength::Literal(5));
        let three_ref = fixture.index(three);
        assert_eq!(
            fixture.render_in_lifetime_scope(arr_expr, owner, &[], &[], &[(n_sym, three_ref)]),
            fixture.render_in_lifetime_scope(arr_lit, owner, &[], &[], &[])
        );
    }
}
