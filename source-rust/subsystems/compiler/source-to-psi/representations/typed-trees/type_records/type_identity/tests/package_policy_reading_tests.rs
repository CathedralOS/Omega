pub(crate) mod fixture {
    use crate::source_inputs::SourceMap;
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{DataDefinition, TypeParameter, TypeParameterKind};
    use crate::source_state::expression::{
        BinaryOperator, ExpressionHandle, ExpressionNode, NamePath, StaticMachineArgument,
        TableBinaryExpression, TableCallExpression,
    };
    use crate::source_state::name::Identifier;
    use crate::source_state::type_identity::ExactOwnerTypeIdentityRequest;
    use crate::source_state::types::{
        FixedArrayLength, TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode,
    };
    use crate::source_state::{AccessFieldPlan, AccessViewPlan, AccessorTarget};
    use crate::source_symbols::SymbolTableBuilder;
    use access_admission::AccessFields;
    use access_admission::validate_placement;
    use access_vocabulary::BoundaryReach;
    use access_vocabulary::FieldAccess;
    use layout_plans::{LayoutFieldEntryReport, LayoutPlacementReport, LayoutPlanReport};
    use numeric_literals::{IntegerLanding, IntegerLiteral, LandedIntegerType};
    use numerics::arithmetic::ArithmeticDomain;
    use semantic_vocabulary::PackageKeyIdentity;
    use source_admission::SourceOrigin;
    use source_text::{SourceId, SourceSpan, Span};
    use std::path::PathBuf;
    use std::sync::Arc;
    use symbols::{BuiltinTypeAtom, SymbolHandle, SymbolKind, SymbolNameRef};

    const DECLARATIONS: &[(u8, SymbolKind, &str)] = &[
        (1, SymbolKind::Data, "Payload"),
        (1, SymbolKind::CallableContract, "Callback"),
        (1, SymbolKind::Data, "Container"),
        (2, SymbolKind::Data, "Record"),
        (2, SymbolKind::Data, "Count"),
        (2, SymbolKind::Const, "LIMIT"),
        (2, SymbolKind::Field, "left"),
        (3, SymbolKind::Trait, "Hooks"),
        (3, SymbolKind::Machine, "size"),
        (3, SymbolKind::Const, "WIDTH"),
        (3, SymbolKind::Field, "right"),
        (4, SymbolKind::Machine, "Selected"),
        (4, SymbolKind::Domain, "Aligned"),
        (4, SymbolKind::Field, "spare"),
        (0, SymbolKind::Data, "Source"),
        (1, SymbolKind::Data, "Window"),
        (2, SymbolKind::Data, "Policy"),
        (3, SymbolKind::Data, "Schema"),
        (1, SymbolKind::Data, "Placed"),
        (1, SymbolKind::Data, "Accessor"),
        (1, SymbolKind::Data, "Cursor"),
        (3, SymbolKind::Machine, "read_machine"),
        (3, SymbolKind::State, "read_state"),
    ];

    const PARAMETERS: [&str; 3] = ["T", "N", "V"];
    const CALLABLE_NAMES: [&str; 3] = ["subject", "amount", "entry"];

    const TOOLCHAIN_DIGEST: [u8; 32] = [9; 32];

    pub(crate) struct Fixture {
        pub(crate) program: TypedTrees,
        toolchain: [(SourceId, [u8; 32]); 1],
        symbols: Vec<(&'static str, SymbolHandle)>,
        pub(crate) u64_type: TypeReferenceHandle,
        callable_type: Option<TypeReferenceHandle>,
        machine_selection: Option<crate::source_state::callable_values::MachineValue>,
    }

    impl Fixture {
        pub(crate) fn new() -> Self {
            let names = DECLARATIONS
                .iter()
                .map(|(_, _, name)| *name)
                .chain(PARAMETERS)
                .chain(CALLABLE_NAMES)
                .collect::<Vec<_>>();
            let mut text = String::new();
            let mut spans = Vec::new();
            for name in &names {
                let start = text.len();
                text.push_str(name);
                spans.push((*name, Span::new(start, text.len())));
                text.push(' ');
            }
            let mut sources = SourceMap::default();
            let package_sources = [1u8, 2, 3, 4].map(|package| {
                let file = sources.add_with_metadata(
                    PathBuf::from(format!("package/package{package}.omg")),
                    text.clone(),
                    PathBuf::from("package"),
                    PackageKeyIdentity::from_digest([package; 32]),
                    SourceOrigin::User,
                );
                (package, file.source_id)
            });
            let toolchain_source = sources
                .add_with_metadata(
                    PathBuf::from("toolchain").join("toolchain.omg"),
                    text.clone(),
                    PathBuf::from("toolchain"),
                    None,
                    SourceOrigin::Toolchain,
                )
                .source_id;
            let span_of = |name: &str, package: u8| {
                let source = if package == 0 {
                    toolchain_source
                } else {
                    package_sources
                        .iter()
                        .find(|(candidate, _)| *candidate == package)
                        .expect("a declared package has a source")
                        .1
                };
                let span = spans
                    .iter()
                    .find(|(candidate, _)| *candidate == name)
                    .expect("every name is in the source text")
                    .1;
                SymbolNameRef::Source(SourceSpan::new(source, span))
            };

            let mut builder = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
            let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            let mut children = SymbolTableBuilder::child_handles(
                builder.insert_children(
                    root,
                    crate::source_symbols::builtin_type_symbols()
                        .into_iter()
                        .chain(
                            DECLARATIONS
                                .iter()
                                .map(|(package, kind, name)| (*kind, span_of(name, *package))),
                        ),
                ),
            )
            .collect::<Vec<_>>();
            let declared = children.split_off(BuiltinTypeAtom::ALL.len());
            let u64_symbol = children[BuiltinTypeAtom::U64.ordinal()];
            let mut symbols = DECLARATIONS
                .iter()
                .map(|(_, _, name)| *name)
                .zip(declared)
                .collect::<Vec<_>>();
            let container = symbols
                .iter()
                .find(|(name, _)| *name == "Container")
                .expect("Container is declared")
                .1;
            let parameters = SymbolTableBuilder::child_handles(
                builder.insert_children(
                    container,
                    PARAMETERS
                        .iter()
                        .map(|name| (SymbolKind::TypeParameter, span_of(name, 1))),
                ),
            )
            .collect::<Vec<_>>();
            symbols.extend(PARAMETERS.iter().copied().zip(parameters));
            let callback = symbols
                .iter()
                .find(|(name, _)| *name == "Callback")
                .unwrap()
                .1;
            let selected = symbols
                .iter()
                .find(|(name, _)| *name == "Selected")
                .unwrap()
                .1;
            let callback_parameters = builder.insert_children(
                callback,
                [
                    (SymbolKind::Parameter, span_of("subject", 1)),
                    (SymbolKind::Parameter, span_of("amount", 1)),
                ],
            );
            symbols.extend([
                ("callback_subject", callback_parameters.handle_at(0)),
                ("callback_amount", callback_parameters.handle_at(1)),
            ]);
            let selected_entry = builder
                .insert_children(selected, [(SymbolKind::State, span_of("entry", 4))])
                .handle_at(0);
            symbols.push(("selected_entry", selected_entry));
            let selected_parameters = builder.insert_children(
                selected_entry,
                [
                    (SymbolKind::Parameter, span_of("subject", 4)),
                    (SymbolKind::Parameter, span_of("amount", 4)),
                ],
            );
            symbols.extend([
                ("selected_subject", selected_parameters.handle_at(0)),
                ("selected_amount", selected_parameters.handle_at(1)),
            ]);

            let mut program = TypedTrees {
                symbols: builder.finish(),
                ..TypedTrees::default()
            };
            let u64_type = program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: u64_symbol,
                    name: Identifier::generated("u64"),
                });
            let kinds = [
                TypeParameterKind::Type,
                TypeParameterKind::Const {
                    type_reference: u64_type,
                },
                TypeParameterKind::Value {
                    type_reference: u64_type,
                },
            ];
            let type_parameters =
                program
                    .data_type_parameters
                    .insert_many(PARAMETERS.iter().zip(&kinds).map(|(name, kind)| {
                        TypeParameter {
                            symbol: symbols
                                .iter()
                                .find(|(candidate, _)| candidate == name)
                                .expect("a parameter is declared")
                                .1,
                            name: Identifier::generated(*name),
                            kind: kind.clone(),
                            ..TypeParameter::default()
                        }
                    }));
            program.push_data_definition(DataDefinition {
                symbol: container,
                name: Identifier::generated("Container"),
                type_parameters,
                ..DataDefinition::default()
            });
            let toolchain = [(toolchain_source, TOOLCHAIN_DIGEST)];
            let mut fixture = Self {
                program,
                toolchain,
                symbols,
                u64_type,
                callable_type: None,
                machine_selection: None,
            };
            fixture.install_placed_view();
            fixture.install_callable();
            fixture
        }

        fn install_callable(&mut self) {
            use crate::source_state::callable_values::{MachineValue, RuntimeCallableContract};
            use crate::source_state::domain::ProofFact;
            use crate::source_state::machine::{Machine, MachineBodyStatus};
            use crate::source_state::signature::{
                SignatureContract, SignatureContractKind, StateParameter, StateSignature,
            };
            use crate::source_state::state::State;
            use crate::source_state::statement::{
                StatementNode, TableTransition, TransitionTargetNode,
            };

            // Allocate the closed reaches-none row before signatures
            // retain its actual handle.
            let service_reach_row = self.program.service_reach_rows.intern(Vec::new());
            let payload = self.named("Payload");
            let subject_type = self.type_node(TypeReferenceNode::Reference {
                referee: payload,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });
            let parameters = |fixture: &mut Self, subject, amount| {
                fixture.program.state_parameters.insert_many([
                    StateParameter {
                        symbol: subject,
                        name: Identifier::generated("subject"),
                        type_reference: subject_type,
                        ..Default::default()
                    },
                    StateParameter {
                        symbol: amount,
                        name: Identifier::generated("amount"),
                        type_reference: fixture.u64_type,
                        ..Default::default()
                    },
                ])
            };
            let contracts = |fixture: &mut Self, owner, amount| {
                let amount =
                    fixture
                        .program
                        .expression_table
                        .insert_name_path(&NamePath::resolved(
                            vec![Identifier::generated("amount")],
                            amount,
                            amount,
                        ));
                let result = fixture.program.expression_table.insert_name_path(
                    &NamePath::unresolved(vec![Identifier::generated("result")])
                        .denoting_reserved_result_of(owner),
                );
                let low = fixture.integer(3);
                let high = fixture.integer(100);
                let low = fixture.binary(amount, BinaryOperator::GreaterOrEqual, low);
                let high = fixture.binary(amount, BinaryOperator::LessOrEqual, high);
                let requires = fixture.binary(low, BinaryOperator::And, high);
                let ensures = fixture.binary(result, BinaryOperator::LessOrEqual, amount);
                let requires = fixture
                    .program
                    .proof_facts
                    .insert_many([ProofFact::Expression(requires)]);
                let ensures = fixture
                    .program
                    .proof_facts
                    .insert_many([ProofFact::Expression(ensures)]);
                fixture.program.signature_contracts.insert_many([
                    SignatureContract {
                        kind: SignatureContractKind::Requires,
                        facts: requires,
                        ..Default::default()
                    },
                    SignatureContract {
                        kind: SignatureContractKind::Ensures,
                        facts: ensures,
                        ..Default::default()
                    },
                ])
            };
            let callback = self.symbol("Callback");
            let lexical_owner = self.program.symbols.get(callback).parent;
            let callback_subject = self.symbol("callback_subject");
            let callback_amount = self.symbol("callback_amount");
            let callback_parameters = parameters(self, callback_subject, callback_amount);
            let callback_contracts = contracts(self, callback, callback_amount);
            let contract =
                self.program
                    .runtime_callable_contracts
                    .insert(RuntimeCallableContract {
                        signature: StateSignature {
                            symbol: callback,
                            name: Identifier::generated("Callback"),
                            parameters: callback_parameters,
                            return_type: self.u64_type,
                            contracts: callback_contracts,
                            service_reach_row,
                            contract_axes: language_core::CallableContractAxes::CLOSED_NONE,
                            ..Default::default()
                        },
                        lexical_owner,
                        resolved_source: None,
                    });
            let callable_type = self.type_node(TypeReferenceNode::Callable { contract });
            let selected = self.symbol("Selected");
            let entry = self.symbol("selected_entry");
            let selected_subject = self.symbol("selected_subject");
            let selected_amount = self.symbol("selected_amount");
            let selected_parameters = parameters(self, selected_subject, selected_amount);
            let selected_contracts = contracts(self, selected, selected_amount);
            let amount = self
                .program
                .expression_table
                .insert_name_path(&NamePath::resolved(
                    vec![Identifier::generated("amount")],
                    selected_amount,
                    selected_amount,
                ));
            let target = self
                .program
                .statement_table
                .insert_transition_target(TransitionTargetNode::Value(amount));
            let body = self
                .program
                .statement_table
                .insert_statements([StatementNode::Transition(TableTransition {
                    target,
                    ..Default::default()
                })]);
            let states = self.program.machine_states.insert_many([State {
                symbol: entry,
                name: Identifier::generated("entry"),
                parameters: selected_parameters,
                return_type: self.u64_type,
                statement_nodes: body,
                ..Default::default()
            }]);
            self.program.push_machine(Machine {
                symbol: selected,
                name: Identifier::generated("Selected"),
                states,
                contracts: selected_contracts,
                body_is_present: true,
                body_status: MachineBodyStatus::Complete,
                service_reach_row,
                declares_no_crash_route: true,
                ..Default::default()
            });
            let application = self
                .program
                .expression_table
                .retain_static_machine_application(entry, Identifier::generated("Selected"), &[]);
            let source = self
                .program
                .expression_table
                .static_machine_application_mut(application);
            source.binding_declaration = selected;
            source.lexical_owner = lexical_owner;
            self.callable_type = Some(callable_type);
            self.machine_selection = Some(MachineValue {
                type_reference: callable_type,
                selected: StaticMachineArgument {
                    symbol: selected,
                    path: Box::new([Identifier::generated("Selected")]),
                    ..Default::default()
                },
                application,
                conformance: SymbolHandle::invalid(),
                requirement: SymbolHandle::invalid(),
                requirement_binding: None,
            });
        }

        pub(crate) fn callable(&self) -> TypeReferenceHandle {
            self.callable_type
                .expect("fixture publishes its complete callable header")
        }

        pub(crate) fn machine_value(&mut self) -> ExpressionHandle {
            let value = self
                .machine_selection
                .clone()
                .expect("fixture publishes its exact selected machine application");
            self.expression(ExpressionNode::MachineValue(Box::new(value)))
        }

        fn install_placed_view(&mut self) {
            let (policy, schema) = (self.named("Policy"), self.named("Schema"));
            let origin = self.generic("Window", vec![policy, schema]);
            let entry = |field: &str, offset| LayoutFieldEntryReport {
                field: field.into(),
                member_identity: None,
                placement: LayoutPlacementReport::At { offset },
            };
            let layout = LayoutPlanReport {
                schema_report_fingerprint: 1,
                entries: vec![entry("words", 0), entry("flags", 8)],
                offsets: None,
                size: Some(16),
                align: 8,
            };
            let access = AccessFields::inaccessible(&layout).expect("schema slots");
            let keys = [
                access.key_at(0).expect("first field"),
                access.key_at(1).expect("second field"),
            ];
            let placement = validate_placement(layout, access, BoundaryReach::default())
                .expect("an inaccessible placement validates");
            let field =
                |key, name: &str, member_identity, accessor: &str, targets| AccessFieldPlan {
                    access_key: key,
                    view_field_symbol: SymbolHandle::invalid(),
                    field_name: name.to_owned(),
                    member_identity,
                    field_symbol: SymbolHandle::invalid(),
                    accessor_name: accessor.to_owned(),
                    accessor_type: self.u64_type,
                    accessor_data_symbol: self.symbol(accessor),
                    accessor_targets: targets,
                    value_type: self.u64_type,
                    access: FieldAccess::Inaccessible,
                    atomic_resident: None,
                };
            let read = AccessorTarget {
                operation: "read".to_owned(),
                machine_symbol: self.symbol("read_machine"),
                state_symbol: self.symbol("read_state"),
            };
            let fields = vec![
                field(keys[0], "words", Some(7), "Accessor", vec![read]),
                field(keys[1], "flags", None, "Cursor", Vec::new()),
            ];
            self.program.access_view_plans.push(AccessViewPlan {
                template_symbol: self.symbol("Window"),
                data_name: "Placed".to_owned(),
                data_symbol: self.symbol("Placed"),
                policy_name: "Policy".to_owned(),
                policy_symbol: self.symbol("Policy"),
                policy_plan_machine_symbol: SymbolHandle::invalid(),
                schema_name: "Schema".to_owned(),
                schema_symbol: self.symbol("Schema"),
                placement,
                fields,
            });
            self.program.push_data_definition(DataDefinition {
                symbol: self.symbol("Placed"),
                name: Identifier::generated("Placed"),
                generic_instance: Some(origin),
                ..DataDefinition::default()
            });
        }

        pub(crate) fn symbol(&self, name: &str) -> SymbolHandle {
            self.symbols
                .iter()
                .find(|(candidate, _)| *candidate == name)
                .unwrap_or_else(|| panic!("`{name}` is not declared"))
                .1
        }

        pub(crate) fn type_node(&mut self, node: TypeReferenceNode) -> TypeReferenceHandle {
            self.program.type_reference_table.insert(node)
        }

        pub(crate) fn named(&mut self, name: &str) -> TypeReferenceHandle {
            let symbol = self.symbol(name);
            self.type_node(TypeReferenceNode::Named {
                symbol,
                name: Identifier::generated(name),
            })
        }

        pub(crate) fn spelled(&mut self, spelling: &str) -> TypeReferenceHandle {
            self.type_node(TypeReferenceNode::Named {
                symbol: SymbolHandle::invalid(),
                name: Identifier::generated(spelling),
            })
        }

        pub(crate) fn generic(
            &mut self,
            base: &str,
            arguments: Vec<TypeReferenceHandle>,
        ) -> TypeReferenceHandle {
            let base_symbol = self.symbol(base);
            let arguments = self
                .program
                .type_reference_table
                .insert_type_reference_handles(arguments);
            self.type_node(TypeReferenceNode::Generic {
                base_symbol,
                base_name: Identifier::generated(base),
                lifetime_arguments: Vec::new(),
                arguments,
            })
        }

        pub(crate) fn constrained(
            &mut self,
            constraints: Vec<TypeConstraintNode>,
        ) -> TypeReferenceHandle {
            let constraints = self
                .program
                .type_reference_table
                .insert_constraints(constraints);
            self.type_node(TypeReferenceNode::Constrained {
                base_type: self.u64_type,
                constraints,
            })
        }

        pub(crate) fn array(&mut self, length: FixedArrayLength) -> TypeReferenceHandle {
            self.type_node(TypeReferenceNode::FixedArray {
                element_type: self.u64_type,
                length,
            })
        }

        pub(crate) fn index(&mut self, expression: ExpressionHandle) -> TypeReferenceHandle {
            self.type_node(TypeReferenceNode::ConstExpression(expression))
        }

        pub(crate) fn expression(&mut self, node: ExpressionNode) -> ExpressionHandle {
            self.program.expression_table.insert(node)
        }

        pub(crate) fn integer(&mut self, value: i64) -> ExpressionHandle {
            self.expression(ExpressionNode::Integer(
                IntegerLiteral::from_value(value).with_landing(IntegerLanding {
                    landed_type: LandedIntegerType::U64,
                    domain: ArithmeticDomain::Exact,
                }),
            ))
        }

        pub(crate) fn name(&mut self, name: &str) -> ExpressionHandle {
            let symbol = self.symbol(name);
            self.program
                .expression_table
                .insert_name_path(&NamePath::resolved(
                    vec![Identifier::generated(name)],
                    symbol,
                    symbol,
                ))
        }

        pub(crate) fn binary(
            &mut self,
            left: ExpressionHandle,
            operator: BinaryOperator,
            right: ExpressionHandle,
        ) -> ExpressionHandle {
            self.expression(ExpressionNode::Binary(TableBinaryExpression {
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
                left,
                operator,
                right,
            }))
        }

        pub(crate) fn call(
            &mut self,
            receiver: ExpressionHandle,
            arguments: Vec<ExpressionHandle>,
            machine_arguments: Vec<StaticMachineArgument>,
        ) -> ExpressionHandle {
            self.call_to("size", receiver, arguments, machine_arguments)
        }

        pub(crate) fn call_to(
            &mut self,
            target: &str,
            receiver: ExpressionHandle,
            arguments: Vec<ExpressionHandle>,
            machine_arguments: Vec<StaticMachineArgument>,
        ) -> ExpressionHandle {
            let arguments = self
                .program
                .expression_table
                .insert_expression_handles(arguments);
            self.expression(ExpressionNode::Call(Box::new(TableCallExpression {
                authored_operator: None,
                runtime_call: None,
                authored_call_selection: None,
                authored_call_binding: None,
                build_selection: Default::default(),
                authored_machine_application: Default::default(),
                exact_coercion_target: Default::default(),
                requirement_application: Default::default(),
                receiver,
                target_symbol: self.symbol(target),
                static_machine_parameter: Default::default(),
                callback_result_relation: Default::default(),
                target: Identifier::generated(target),
                static_requirement_dispatch: None,
                machine_arguments: machine_arguments.into_boxed_slice(),
                quotient_operation: None,
                private_layout_operation: None,
                installed_interrupt_operation: None,
                layout_query: None,
                native_code_layout: None,
                arguments,
                evidence_arguments: Box::new([]),
                operational_acknowledgement: Default::default(),
            })))
        }

        pub(crate) fn render_in_lifetime_scope(
            &self,
            reference: TypeReferenceHandle,
            owner: SymbolHandle,
            lifetimes: &[(super::super::LifetimeParameterIdentity, usize)],
            binders: &[(SymbolHandle, String)],
            substitutions: &[(SymbolHandle, TypeReferenceHandle)],
        ) -> Option<String> {
            let identity =
                self.program
                    .exact_owner_type_identity(ExactOwnerTypeIdentityRequest {
                        type_reference: reference,
                        lifetime_scope: Some((owner, lifetimes)),
                        binders,
                        substitutions,
                        exact_toolchain_sources: &self.toolchain,
                    })?;
            self.program.type_identity_text(identity)
        }

        pub(crate) fn render(
            &self,
            reference: TypeReferenceHandle,
            binders: &[(SymbolHandle, String)],
            substitutions: &[(SymbolHandle, TypeReferenceHandle)],
        ) -> String {
            let identity = self
                .program
                .exact_owner_type_identity(ExactOwnerTypeIdentityRequest {
                    type_reference: reference,
                    lifetime_scope: None,
                    binders,
                    substitutions,
                    exact_toolchain_sources: &self.toolchain,
                })
                .expect("every nominal of a witness has an exact owner");
            self.program
                .type_identity_text(identity)
                .expect("an interned identity has text")
        }
    }
}
pub(crate) mod kinds {
    use crate::source_state::expression::{
        BinaryOperator, ExpressionNode, MatchFieldAction, MatchPattern,
    };
    use crate::source_state::types::{
        DomainConstraintSubject, FixedArrayLength, TypeConstraintNode, TypeReferenceNode,
    };

    macro_rules! node_kinds {
($kinds:ident, $kind_of:ident for $node:ty { $($kind:ident => $pattern:pat,)+ }) => {
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub(crate) enum $kinds {
        $($kind,)+
    }

    impl $kinds {
        pub(crate) const ALL: &'static [Self] = &[$(Self::$kind,)+];
    }

    pub(crate) fn $kind_of(node: &$node) -> $kinds {
        match node {
            $($pattern => $kinds::$kind,)+
        }
    }
};
}

    node_kinds!(TypeKind, type_kind for TypeReferenceNode {
        Reference => TypeReferenceNode::Reference { .. },
        Constrained => TypeReferenceNode::Constrained { .. },
        FixedArray => TypeReferenceNode::FixedArray { .. },
        Slice => TypeReferenceNode::Slice { .. },
        Generic => TypeReferenceNode::Generic { .. },
        ConstExpression => TypeReferenceNode::ConstExpression(_),
        Callable => TypeReferenceNode::Callable { .. },
        Named => TypeReferenceNode::Named { .. },
        Unit => TypeReferenceNode::Unit,
    });

    node_kinds!(ConstraintKind, constraint_kind for TypeConstraintNode {
        Named => TypeConstraintNode::Named(_),
        ArithmeticDomain => TypeConstraintNode::ArithmeticDomain(_),
        Domain => TypeConstraintNode::Domain(_),
    });

    node_kinds!(DomainKind, domain_kind for DomainConstraintSubject {
        Declared => DomainConstraintSubject::Declared,
        Value => DomainConstraintSubject::Value(_),
        OmegaLayout => DomainConstraintSubject::OmegaLayout { .. },
    });

    node_kinds!(LengthKind, length_kind for FixedArrayLength {
        Literal => FixedArrayLength::Literal(_),
        Expression => FixedArrayLength::Expression(_),
        ConstParameter => FixedArrayLength::ConstParameter { .. },
        ConstCall => FixedArrayLength::ConstCall { .. },
    });

    node_kinds!(ExpressionKind, expression_kind for ExpressionNode {
        MachineValue => ExpressionNode::MachineValue(_),
        TypeExpression => ExpressionNode::TypeExpression(_),
        Match => ExpressionNode::Match(_),
        Block => ExpressionNode::Block(_),
        SavedSubject => ExpressionNode::SavedSubject(_),
        ArrayLiteral => ExpressionNode::ArrayLiteral(_),
        Atomic => ExpressionNode::Atomic(_),
        Binary => ExpressionNode::Binary(_),
        Boolean => ExpressionNode::Boolean(_),
        Cast => ExpressionNode::Cast(_),
        Call => ExpressionNode::Call(_),
        Float => ExpressionNode::Float(_),
        UndeterminedNan => ExpressionNode::UndeterminedNaN(_),
        Indexed => ExpressionNode::Indexed(_),
        Integer => ExpressionNode::Integer(_),
        Member => ExpressionNode::Member(_),
        Borrow => ExpressionNode::Borrow(_),
        Name => ExpressionNode::Name(_),
        Range => ExpressionNode::Range(_),
        StructLiteral => ExpressionNode::StructLiteral(_),
        String => ExpressionNode::String(_),
        Unary => ExpressionNode::Unary(_),
        ZeroValue => ExpressionNode::ZeroValue(_),
    });

    node_kinds!(OperatorKind, operator_kind for BinaryOperator {
        Add => BinaryOperator::Add,
        And => BinaryOperator::And,
        BitwiseAnd => BinaryOperator::BitwiseAnd,
        BitwiseOr => BinaryOperator::BitwiseOr,
        BitwiseXor => BinaryOperator::BitwiseXor,
        Divide => BinaryOperator::Divide,
        Equal => BinaryOperator::Equal,
        Greater => BinaryOperator::Greater,
        GreaterOrEqual => BinaryOperator::GreaterOrEqual,
        Less => BinaryOperator::Less,
        LessOrEqual => BinaryOperator::LessOrEqual,
        Modulo => BinaryOperator::Modulo,
        Multiply => BinaryOperator::Multiply,
        NotEqual => BinaryOperator::NotEqual,
        Or => BinaryOperator::Or,
        ShiftLeft => BinaryOperator::ShiftLeft,
        ShiftRight => BinaryOperator::ShiftRight,
        Subtract => BinaryOperator::Subtract,
        CaseMembership => BinaryOperator::CaseMembership,
    });

    node_kinds!(PatternKind, pattern_kind for MatchPattern {
        Value => MatchPattern::Value(_),
        Destructure => MatchPattern::Destructure(_),
        Wildcard => MatchPattern::Wildcard,
    });

    node_kinds!(ActionKind, action_kind for MatchFieldAction {
        Bind => MatchFieldAction::Bind(_),
        Equal => MatchFieldAction::Equal(_),
        Waive => MatchFieldAction::Waive,
    });
}
pub(crate) mod witnesses {

    use super::fixture::Fixture;
    use crate::source_state::expression::{
        BinaryOperator, ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern, NamePath,
        StaticMachineArgument, StaticSymbolApplication, TableAtomicExpression,
        TableBorrowExpression, TableDestructurePattern, TableIndexedExpression, TableMatchArm,
        TableMatchExpression, TableMatchField, TableMemberExpression, TableRangeExpression,
        TableSavedSubject, TableStructLiteral, TableStructLiteralField, TableUnaryExpression,
        UnaryOperator,
    };
    use crate::source_state::name::Identifier;
    use crate::source_state::statement::OutcomeProofSelector;
    use crate::source_state::types::ValueDomain;
    use crate::source_state::types::{
        DomainConstraint, DomainConstraintSubject, FixedArrayLength, OmegaLayoutGrammar,
        TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode,
    };
    use application_identity::const_value::CanonicalConstValue;
    use language_core::atomic::{
        AtomicExpressionResultCustody, AtomicOrderingPlan, MemoryOrdering,
    };
    use numeric_literals::{FloatFormat, FloatLiteral, IntegerLiteral};
    use numerics::arithmetic::ArithmeticDomain;
    use source_text::SourceSpan;
    use symbols::SymbolHandle;

    pub(crate) struct Witness {
        pub(crate) form: &'static str,
        pub(crate) reference: TypeReferenceHandle,
        pub(crate) binders: Vec<(SymbolHandle, String)>,
        pub(crate) substitutions: Vec<(SymbolHandle, TypeReferenceHandle)>,
        pub(crate) owners: &'static [u8],
    }

    pub(crate) fn witness(
        form: &'static str,
        reference: TypeReferenceHandle,
        owners: &'static [u8],
    ) -> Witness {
        Witness {
            form,
            reference,
            binders: Vec::new(),
            substitutions: Vec::new(),
            owners,
        }
    }

    pub(crate) fn type_witnesses(fixture: &mut Fixture) -> Vec<Witness> {
        let n = fixture.symbol("N");
        let mut witnesses = Vec::new();

        witnesses.push(witness(
            "unit",
            fixture.type_node(TypeReferenceNode::Unit),
            &[],
        ));
        witnesses.push(witness("builtin", fixture.u64_type, &[]));
        witnesses.push(witness(
            "complete callable contract",
            fixture.callable(),
            &[1],
        ));
        let payload = fixture.named("Payload");
        witnesses.push(witness("nominal", payload, &[1]));
        let source = fixture.named("Source");
        witnesses.push(witness("toolchain nominal", source, &[]));
        for access in [
            language_core::ReferenceAccess::Shared,
            language_core::ReferenceAccess::Mutable,
            language_core::ReferenceAccess::WriteOnly,
        ] {
            let reference = fixture.type_node(TypeReferenceNode::Reference {
                referee: payload,
                access,
                lifetime: None,
            });
            witnesses.push(witness("reference", reference, &[1]));
        }
        let record = fixture.named("Record");
        let slice = fixture.type_node(TypeReferenceNode::Slice {
            element_type: record,
        });
        witnesses.push(witness("slice", slice, &[2]));

        witnesses.push(witness(
            "array of a literal extent",
            fixture.array(FixedArrayLength::Literal(4)),
            &[],
        ));
        let bound = fixture.array(FixedArrayLength::ConstParameter {
            symbol: n,
            name: Identifier::generated("N"),
        });
        witnesses.push(Witness {
            binders: vec![(n, "type-parameter:1".to_owned())],
            ..witness("array of a bound extent", bound, &[])
        });
        let five = fixture.spelled("5");
        witnesses.push(Witness {
            substitutions: vec![(n, five)],
            ..witness("array of a substituted extent", bound, &[])
        });
        let width = fixture.symbol("WIDTH");
        witnesses.push(witness(
            "array of a declared extent",
            fixture.array(FixedArrayLength::ConstParameter {
                symbol: width,
                name: Identifier::generated("WIDTH"),
            }),
            &[3],
        ));
        let sum = {
            let width = fixture.name("WIDTH");
            let one = fixture.integer(1);
            fixture.binary(width, BinaryOperator::Add, one)
        };
        let extent = fixture.index(sum);
        witnesses.push(witness(
            "array of an expression extent",
            fixture.array(FixedArrayLength::Expression(extent)),
            &[3],
        ));
        witnesses.push(witness(
            "array of a call extent",
            fixture.array(FixedArrayLength::ConstCall {
                machine: fixture.symbol("size"),
                name: Identifier::generated("size"),
                source_span: SourceSpan::default(),
            }),
            &[3],
        ));

        let limit = fixture.named("LIMIT");
        let applied = fixture.generic("Container", vec![record, five, limit]);
        witnesses.push(witness(
            "generic with type and const operands",
            applied,
            &[1, 2],
        ));
        let open = {
            let width = fixture.name("WIDTH");
            let one = fixture.integer(1);
            let sum = fixture.binary(width, BinaryOperator::Add, one);
            fixture.index(sum)
        };
        let two = {
            let two = fixture.integer(2);
            fixture.index(two)
        };
        let computed = fixture.generic("Container", vec![payload, open, two]);
        witnesses.push(witness("generic with computed operands", computed, &[1, 3]));
        let canonical = fixture.spelled(&CanonicalConstValue::boolean(true).atom());
        let constant = fixture.generic("Container", vec![payload, canonical, five]);
        witnesses.push(witness("generic with a canonical constant", constant, &[1]));
        let lifetime_only = fixture.generic("Container", Vec::new());
        witnesses.push(witness("generic without operands", lifetime_only, &[1]));

        witnesses.push(witness("integer constant", five, &[]));
        witnesses.push(witness("canonical constant", canonical, &[]));

        witnesses
    }

    pub(crate) fn constraint_witnesses(fixture: &mut Fixture) -> Vec<Witness> {
        let payload = fixture.named("Payload");
        let eight = fixture.spelled("8");
        let domain = |subject, symbol: SymbolHandle, name: &str, arguments| DomainConstraint {
            name: Identifier::generated(name),
            arguments,
            subject,
            symbol,
            ..DomainConstraint::default()
        };
        let aligned = fixture.symbol("Aligned");
        let mut witnesses = Vec::new();
        fn add(
            witnesses: &mut Vec<Witness>,
            fixture: &mut Fixture,
            form: &'static str,
            constraints: Vec<TypeConstraintNode>,
            owners: &'static [u8],
        ) {
            let reference = fixture.constrained(constraints);
            witnesses.push(witness(form, reference, owners));
        }

        add(
            &mut witnesses,
            fixture,
            "named constraint",
            vec![TypeConstraintNode::Named(Identifier::generated("Even"))],
            &[],
        );
        add(
            &mut witnesses,
            fixture,
            "arithmetic domain",
            vec![TypeConstraintNode::ArithmeticDomain(
                ArithmeticDomain::Wrapping,
            )],
            &[],
        );
        add(
            &mut witnesses,
            fixture,
            "declared domain",
            vec![TypeConstraintNode::Domain(domain(
                DomainConstraintSubject::Declared,
                aligned,
                "Aligned",
                Vec::new(),
            ))],
            &[4],
        );
        add(
            &mut witnesses,
            fixture,
            "declared domain with operands",
            vec![TypeConstraintNode::Domain(domain(
                DomainConstraintSubject::Declared,
                aligned,
                "Aligned",
                vec![payload, eight],
            ))],
            &[1, 4],
        );
        add(
            &mut witnesses,
            fixture,
            "value domain",
            vec![TypeConstraintNode::Domain(domain(
                DomainConstraintSubject::Value(ValueDomain::Finite),
                SymbolHandle::invalid(),
                "finite",
                Vec::new(),
            ))],
            &[],
        );
        add(
            &mut witnesses,
            fixture,
            "layout domain",
            vec![TypeConstraintNode::Domain(domain(
                DomainConstraintSubject::OmegaLayout {
                    grammar: OmegaLayoutGrammar::Derived,
                },
                SymbolHandle::invalid(),
                "layout",
                vec![payload],
            ))],
            &[1],
        );
        add(
            &mut witnesses,
            fixture,
            "every kind of constraint at once",
            vec![
                TypeConstraintNode::Named(Identifier::generated("Even")),
                TypeConstraintNode::ArithmeticDomain(ArithmeticDomain::Saturating),
                TypeConstraintNode::Domain(domain(
                    DomainConstraintSubject::Declared,
                    aligned,
                    "Aligned",
                    vec![payload],
                )),
            ],
            &[1, 4],
        );
        witnesses
    }

    pub(crate) fn expression_witnesses(fixture: &mut Fixture) -> Vec<Witness> {
        let mut witnesses = Vec::new();
        let mut add = |fixture: &mut Fixture,
                       form: &'static str,
                       expression: ExpressionHandle,
                       owners: &'static [u8]| {
            let reference = fixture.index(expression);
            witnesses.push(witness(form, reference, owners));
        };

        let machine_value = fixture.machine_value();
        add(fixture, "exact machine selection", machine_value, &[1, 4]);
        let name = fixture.name("LIMIT");
        add(fixture, "declared name", name, &[2]);
        let value = fixture.integer(7);
        add(fixture, "integer", value, &[]);
        let spelled = fixture
            .program
            .expression_table
            .insert_name_path(&NamePath::unresolved(vec![Identifier::generated("true")]));
        add(fixture, "spelled Boolean name", spelled, &[]);
        let boolean = fixture.expression(ExpressionNode::Boolean(true));
        add(fixture, "Boolean", boolean, &[]);
        let float = fixture.expression(ExpressionNode::Float(FloatLiteral::new(1.5)));
        add(fixture, "float", float, &[]);
        let nan = fixture.expression(ExpressionNode::UndeterminedNaN(FloatFormat::F64));
        add(fixture, "undetermined NaN", nan, &[]);
        let string = fixture.expression(ExpressionNode::String(source_text::SourceBytes::from(
            &b"bytes"[..],
        )));
        add(fixture, "string", string, &[]);
        for operator in [
            UnaryOperator::BitwiseNot,
            UnaryOperator::LogicalNot,
            UnaryOperator::Dereference,
        ] {
            let operand = fixture.name("WIDTH");
            let unary = fixture.expression(ExpressionNode::Unary(TableUnaryExpression {
                operator,
                operand,
            }));
            add(fixture, "unary", unary, &[3]);
        }
        for operator in [
            BinaryOperator::Add,
            BinaryOperator::And,
            BinaryOperator::BitwiseAnd,
            BinaryOperator::BitwiseOr,
            BinaryOperator::BitwiseXor,
            BinaryOperator::Divide,
            BinaryOperator::Equal,
            BinaryOperator::Greater,
            BinaryOperator::GreaterOrEqual,
            BinaryOperator::Less,
            BinaryOperator::LessOrEqual,
            BinaryOperator::Modulo,
            BinaryOperator::Multiply,
            BinaryOperator::NotEqual,
            BinaryOperator::Or,
            BinaryOperator::ShiftLeft,
            BinaryOperator::ShiftRight,
            BinaryOperator::Subtract,
            BinaryOperator::CaseMembership,
        ] {
            let (left, right) = (fixture.integer(1), fixture.name("LIMIT"));
            let binary = fixture.binary(left, operator, right);
            add(fixture, "binary", binary, &[2]);
        }

        let target = fixture.named("Count");
        let cast = {
            let value = fixture.integer(3);
            fixture.expression(ExpressionNode::Cast(
                crate::source_state::expression::TableCastExpression {
                    value,
                    target_type: target,
                    operand_type: Default::default(),
                    recast_storage_type: Default::default(),
                    result_type: crate::source_state::types::TypeReferenceHandle::invalid(),
                    target_label: arena::HandleSpan::empty(),
                    domain: ArithmeticDomain::Wrapping,
                    semantic_domain: arena::HandleSpan::empty(),
                    semantic_domain_arguments: arena::HandleSpan::empty(),
                    semantic_domain_symbol: SymbolHandle::invalid(),
                    semantic_domain_id: semantic_vocabulary::SemanticDomainId::NULL,
                    form: language_core::cast_form::CastForm::Value,
                },
            ))
        };
        add(fixture, "cast", cast, &[2]);

        let (receiver, argument) = (fixture.name("LIMIT"), fixture.integer(3));
        let plain = fixture.call(receiver, vec![argument], Vec::new());
        add(fixture, "call", plain, &[2, 3]);
        let selected = StaticMachineArgument {
            symbol: fixture.symbol("Selected"),
            application: Some(Box::new(StaticSymbolApplication {
                member: arena::Handle::invalid(),
                lifetime_arguments: Box::new([Identifier::generated("a")]),
                arguments: Box::new([StaticMachineArgument {
                    const_literal: Some(IntegerLiteral::from_value(7)),
                    ..StaticMachineArgument::default()
                }]),
            })),
            ..StaticMachineArgument::default()
        };
        let operand = fixture.named("Payload");
        let applied = fixture.call(
            ExpressionHandle::invalid(),
            Vec::new(),
            vec![
                selected,
                StaticMachineArgument {
                    type_reference: operand,
                    ..StaticMachineArgument::default()
                },
            ],
        );
        add(fixture, "call with static operands", applied, &[1, 3, 4]);

        let (collection, index) = (fixture.name("LIMIT"), fixture.integer(0));
        let indexed = fixture.expression(ExpressionNode::Indexed(TableIndexedExpression {
            collection,
            index,
        }));
        add(fixture, "indexed", indexed, &[2]);
        let receiver = fixture.name("LIMIT");
        let member = fixture.expression(ExpressionNode::Member(TableMemberExpression {
            receiver,
            selection: crate::source_state::expression::MemberSelection::Unresolved,
            member: Identifier::generated("tag"),
            case_variant: Some(Identifier::generated("On")),
        }));
        add(fixture, "member", member, &[2]);
        for access in [
            language_core::ReferenceAccess::Shared,
            language_core::ReferenceAccess::Mutable,
            language_core::ReferenceAccess::WriteOnly,
        ] {
            let target = fixture.name("LIMIT");
            let borrow = fixture.expression(ExpressionNode::Borrow(TableBorrowExpression {
                target,
                access,
            }));
            add(fixture, "borrow", borrow, &[2]);
        }
        for end_inclusive in [true, false] {
            let (start, end) = (fixture.integer(0), fixture.name("WIDTH"));
            let range = fixture.expression(ExpressionNode::Range(TableRangeExpression {
                start,
                end,
                end_inclusive,
            }));
            add(fixture, "range", range, &[3]);
        }
        let (first, second) = (fixture.integer(1), fixture.name("LIMIT"));
        let elements = fixture
            .program
            .expression_table
            .insert_expression_handles([first, second]);
        let array = fixture.expression(ExpressionNode::ArrayLiteral(elements));
        add(fixture, "array literal", array, &[2]);
        let empty = fixture
            .program
            .expression_table
            .insert_expression_handles([]);
        let empty = fixture.expression(ExpressionNode::ArrayLiteral(empty));
        add(fixture, "empty array literal", empty, &[]);
        let value = fixture.name("WIDTH");
        let fields =
            fixture
                .program
                .expression_table
                .insert_struct_fields([TableStructLiteralField {
                    name: Identifier::generated("width"),
                    field_symbol: SymbolHandle::invalid(),
                    value,
                }]);
        let literal = fixture.expression(ExpressionNode::StructLiteral(TableStructLiteral {
            package: None,
            zero_omitted_fields: false,
            application_type: Default::default(),
            type_name: Identifier::generated("Record"),
            type_symbol: fixture.symbol("Record"),
            case_name: Some(Identifier::generated("On")),
            case_symbol: None,
            fields,
        }));
        add(fixture, "struct literal", literal, &[2, 3]);
        let operand = fixture.named("Payload");
        let type_expression = fixture.expression(ExpressionNode::TypeExpression(operand));
        add(fixture, "type expression", type_expression, &[1]);
        let zero = fixture.expression(ExpressionNode::ZeroValue(operand));
        add(fixture, "zero value", zero, &[1]);
        let (value, result) = (fixture.name("LIMIT"), fixture.name("WIDTH"));
        let atomic = fixture.expression(ExpressionNode::Atomic(TableAtomicExpression {
            value,
            exchange_operands: None,
            result,
            ordering: AtomicOrderingPlan::Load(MemoryOrdering::Receive),
            result_custody: AtomicExpressionResultCustody::Scalar,
        }));
        add(fixture, "atomic", atomic, &[2, 3]);

        for (form, name) in [
            ("derived view", "Placed"),
            ("derived accessor by member identity", "Accessor"),
            ("derived accessor by field name", "Cursor"),
            ("derived operation state", "read_state"),
        ] {
            let derived = fixture.name(name);
            add(fixture, form, derived, &[1, 2, 3]);
        }
        let receiver = fixture.name("LIMIT");
        let operation = fixture.call_to("read_machine", receiver, Vec::new(), Vec::new());
        add(fixture, "derived operation machine", operation, &[1, 2, 3]);

        let (subject, wanted, chosen, otherwise) = (
            fixture.name("LIMIT"),
            fixture.integer(0),
            fixture.name("WIDTH"),
            fixture.integer(1),
        );
        let table = &mut fixture.program.expression_table;
        let capture = table.insert_match_subject(subject);
        let subjects = table.insert_match_captures([capture]);
        let patterns = table.insert_match_patterns([MatchPattern::Value(wanted)]);
        let arms = table.insert_match_arms([
            TableMatchArm {
                patterns,
                value: chosen,
                ..Default::default()
            },
            TableMatchArm {
                value: otherwise,
                ..Default::default()
            },
        ]);
        let dispatch = fixture.expression(ExpressionNode::Match(TableMatchExpression {
            subjects,
            arms,
        }));
        add(fixture, "match on values", dispatch, &[2, 3]);
        let table = &mut fixture.program.expression_table;
        let captures = [subject, chosen].map(|value| table.insert_match_subject(value));
        let subjects = table.insert_match_captures(captures);
        let patterns =
            table.insert_match_patterns([MatchPattern::Value(wanted), MatchPattern::Wildcard]);
        let arms = table.insert_match_arms([TableMatchArm {
            patterns,
            guard: subject,
            value: chosen,
            ..Default::default()
        }]);
        let dispatch = fixture.expression(ExpressionNode::Match(TableMatchExpression {
            subjects,
            arms,
        }));
        add(fixture, "guarded match on two values", dispatch, &[2, 3]);

        let subject = fixture.name("LIMIT");
        let capture = fixture
            .program
            .expression_table
            .insert_match_subject(subject);
        let head = fixture.name("Record");
        let saved = fixture.expression(ExpressionNode::SavedSubject(TableSavedSubject {
            component: Default::default(),
            capture,
            pattern_head: head,
        }));
        let wanted = fixture.name("WIDTH");
        let guard = fixture.name("Count");
        let (left, right, spare) = (
            fixture.symbol("left"),
            fixture.symbol("right"),
            fixture.symbol("spare"),
        );
        let fields = fixture.program.expression_table.insert_match_fields([
            TableMatchField {
                component: Default::default(),
                member: Identifier::generated("left"),
                field_symbol: left,
                action: MatchFieldAction::Bind(Identifier::generated("bound")),
            },
            TableMatchField {
                component: Default::default(),
                member: Identifier::generated("right"),
                field_symbol: right,
                action: MatchFieldAction::Equal(wanted),
            },
            TableMatchField {
                component: Default::default(),
                member: Identifier::generated("spare"),
                field_symbol: spare,
                action: MatchFieldAction::Waive,
            },
        ]);
        let selectors = fixture
            .program
            .expression_table
            .insert_match_proof_selectors([OutcomeProofSelector {
                output_field: Identifier::generated("left"),
                binding: Identifier::generated("bound"),
            }]);
        let table = &mut fixture.program.expression_table;
        let subjects = table.insert_match_captures([capture]);
        let guarded =
            table.insert_match_patterns([MatchPattern::Destructure(TableDestructurePattern {
                head,
                fields,
                has_rest: true,
                proof_selectors: selectors,
                ..Default::default()
            })]);
        let bare =
            table.insert_match_patterns([MatchPattern::Destructure(TableDestructurePattern {
                head,
                ..Default::default()
            })]);
        let arms = table.insert_match_arms([
            TableMatchArm {
                patterns: guarded,
                guard,
                value: saved,
                ..Default::default()
            },
            TableMatchArm {
                patterns: bare,
                value: head,
                ..Default::default()
            },
        ]);
        let destructuring = fixture.expression(ExpressionNode::Match(TableMatchExpression {
            subjects,
            arms,
        }));
        add(
            fixture,
            "match that destructures",
            destructuring,
            &[2, 3, 4],
        );
        witnesses
    }
}

use self::fixture::Fixture;
use self::kinds::{
    ActionKind, ConstraintKind, DomainKind, ExpressionKind, LengthKind, OperatorKind, PatternKind,
    TypeKind, action_kind, constraint_kind, domain_kind, expression_kind, length_kind,
    operator_kind, pattern_kind, type_kind,
};
use self::witnesses::{Witness, constraint_witnesses, expression_witnesses, type_witnesses};
use crate::source_state::expression::{ExpressionNode, MatchPattern};
use crate::source_state::types::{FixedArrayLength, TypeConstraintNode, TypeReferenceNode};
use application_identity::type_identity::TypeIdentityPackageOwnerVisitor;
use application_identity::type_identity::TypeIdentityVisitError;
use application_identity::type_identity::visit_type_identity_package_owners;

fn insert_sorted<T: Ord>(set: &mut Vec<T>, value: T) {
    if let Err(slot) = set.binary_search(&value) {
        set.insert(slot, value);
    }
}

#[derive(Default)]
struct Owners {
    seen: Vec<[u8; 32]>,
    embedded: Vec<String>,
    depth: usize,
}

impl TypeIdentityPackageOwnerVisitor for Owners {
    fn enter(&mut self) -> Result<(), TypeIdentityVisitError> {
        self.depth += 1;
        Ok(())
    }
    fn leave(&mut self) {
        self.depth -= 1;
    }
    fn reserve(&mut self, _: usize) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }
    fn package_owner(&mut self, digest: [u8; 32]) -> Result<(), TypeIdentityVisitError> {
        insert_sorted(&mut self.seen, digest);
        Ok(())
    }
    fn embedded_name(&mut self, name: &str) -> Result<(), TypeIdentityVisitError> {
        self.embedded.push(name.to_owned());
        Ok(())
    }
}

fn read(identity: &str) -> (Result<(), TypeIdentityVisitError>, Owners) {
    let mut owners = Owners::default();
    let result = visit_type_identity_package_owners(identity, &mut owners);
    assert_eq!(owners.depth, 0, "every entered node is left: {identity}");
    (result, owners)
}

fn check(fixture: &Fixture, witnesses: &[Witness]) {
    let mut failures = Vec::new();
    for witness in witnesses {
        let text = fixture.render(witness.reference, &witness.binders, &witness.substitutions);
        let (result, owners) = read(&text);
        let mut expected = witness
            .owners
            .iter()
            .map(|package| [*package; 32])
            .collect::<Vec<_>>();
        expected.sort_unstable();
        expected.dedup();
        if result != Ok(()) || owners.seen != expected {
            failures.push(format!(
                "{}: {result:?}, {} of {} package owners visited\n    {text}",
                witness.form,
                owners.seen.len(),
                expected.len(),
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "{} of {} forms do not read back:\n{}",
        failures.len(),
        witnesses.len(),
        failures.join("\n"),
    );
}

#[test]
fn an_exact_toolchain_owner_is_the_declaring_files_digest_when_none_is_supplied() {
    // A bundled declaration has no package; its exact owner is its source
    // file's digest. A caller that requires an exact owner without passing
    // the digests (as a Build layout policy's selection did) gets the same
    // identity a complete list gives, and a supplied list still decides.
    let fixture = Fixture::new();
    let toolchain_data = fixture.symbol("Source");
    let complete = source_admission::source_identity::toolchain_source_identities(
        fixture.program.symbols.source_files(),
    )
    .expect("fixture sources remain inside their toolchain root");
    let absent = fixture
        .program
        .exact_owner_nominal_identity(toolchain_data, &[])
        .expect("the declaring file supplies the exact toolchain owner");
    assert_eq!(
        Some(absent),
        fixture
            .program
            .exact_owner_nominal_identity(toolchain_data, &complete)
    );
    let [(source_id, _)] = complete.as_slice() else {
        panic!("the fixture has one toolchain source");
    };
    assert_ne!(
        Some(absent),
        fixture
            .program
            .exact_owner_nominal_identity(toolchain_data, &[(*source_id, [9; 32])]),
        "a supplied digest is used as given"
    );
}

#[test]
fn a_repeated_identity_request_spells_no_new_text() {
    // Asking again for identities the table already holds must reach the
    // same identities through its composite index, minting no text and no
    // structure: retained storage follows distinct types, not requests.
    let mut fixture = Fixture::new();
    let mut witnesses = type_witnesses(&mut fixture);
    witnesses.extend(constraint_witnesses(&mut fixture));
    witnesses.extend(expression_witnesses(&mut fixture));
    let element = fixture.named("Payload");
    let mut deep = element;
    for _ in 0..12 {
        deep = fixture.type_node(TypeReferenceNode::Slice { element_type: deep });
    }
    let ask = |fixture: &Fixture| {
        let mut identities = witnesses
            .iter()
            .map(|witness| {
                fixture.render(witness.reference, &witness.binders, &witness.substitutions)
            })
            .collect::<Vec<_>>();
        for reference in [element, deep] {
            let identity = fixture.program.normalized_type_identity(reference);
            identities.push(fixture.program.type_identity_text(identity).unwrap());
        }
        identities
    };
    let first = ask(&fixture);
    let table = &fixture.program.type_identities;
    let (texts, composites) = (table.text_count(), table.composite_count());
    assert!(composites > 0, "compound types are found by structure");
    assert_eq!(ask(&fixture), first);
    assert_eq!(table.text_count(), texts, "a repeated request minted text");
    assert_eq!(
        table.composite_count(),
        composites,
        "a repeated request minted a structure"
    );
    let [.., element, deep] = first.as_slice() else {
        unreachable!("the element and the deep slice are asked last")
    };
    assert_eq!(
        deep,
        &(0..12).fold(element.clone(), |inner, _| format!("slice({inner})")),
    );
}

#[test]
fn every_type_form_the_renderer_writes_reads_back() {
    let mut fixture = Fixture::new();
    let witnesses = type_witnesses(&mut fixture);
    check(&fixture, &witnesses);
}

#[test]
fn every_constraint_form_the_renderer_writes_reads_back() {
    let mut fixture = Fixture::new();
    let witnesses = constraint_witnesses(&mut fixture);
    check(&fixture, &witnesses);
}

#[test]
fn every_index_form_the_renderer_writes_reads_back() {
    let mut fixture = Fixture::new();
    let witnesses = expression_witnesses(&mut fixture);
    check(&fixture, &witnesses);
}

#[test]
fn callable_selection_keeps_its_contract_and_exact_declaration_names() {
    use super::constraint_identity::atom;
    use super::identity_context::{TypeIdentityContext, TypeIdentityQualification};
    use application_identity::type_identity::vocabulary::Label;

    let mut fixture = Fixture::new();
    let callable = fixture.render(fixture.callable(), &[], &[]);
    let selection = fixture.machine_value();
    let selection = fixture.index(selection);
    let selection = fixture.render(selection, &[], &[]);
    let context = TypeIdentityContext {
        qualification: TypeIdentityQualification::PackageQualified,
        ..Default::default()
    };
    let declaration_name = |name| context.name(&fixture.program, fixture.symbol(name), "");
    assert!(callable.contains(&atom(Label::Name, &declaration_name("Payload"))));
    for clause in ["requires", "ensures"] {
        assert!(callable.contains(&atom(Label::Kind, clause)), "{callable}");
    }
    for declaration in ["Selected", "selected_entry"] {
        assert!(
            selection.contains(&atom(Label::Symbol, &declaration_name(declaration))),
            "selection lost {declaration}: {selection}",
        );
    }
    assert_eq!(read(&callable).0, Ok(()), "{callable}");
    assert_eq!(read(&selection).0, Ok(()), "{selection}");

    let callback = fixture.symbol("Callback");
    let callable_type = fixture.callable();
    let result = fixture
        .program
        .expression_table
        .expression_entries()
        .find_map(|(expression, node)| match node {
            crate::source_state::expression::ExpressionNode::Name(path)
                if path.reserved_result_of == callback =>
            {
                Some(expression)
            }
            _ => None,
        })
        .expect("the callback retains its exact result occurrence");
    let foreign_owner = fixture.symbol("Selected");
    for owner in [foreign_owner, symbols::SymbolHandle::invalid()] {
        let crate::source_state::expression::ExpressionNode::Name(path) =
            fixture.program.expression_table.expression_mut(result)
        else {
            panic!("the result occurrence changed kind");
        };
        path.reserved_result_of = owner;
        assert!(
            fixture
                .program
                .runtime_callable_type_identity(super::TypeIdentityRequest::package_qualified(
                    callable_type
                ))
                .is_err(),
            "a valid foreign declaration or missing owner must not bind result"
        );
    }
    let crate::source_state::expression::ExpressionNode::Name(path) =
        fixture.program.expression_table.expression_mut(result)
    else {
        panic!("the result occurrence changed kind");
    };
    path.reserved_result_of = callback;
    path.head_symbol = callback;
    assert!(
        fixture
            .program
            .runtime_callable_type_identity(super::TypeIdentityRequest::package_qualified(
                callable_type
            ))
            .is_err(),
        "an owner marker cannot turn an ordinary resolved name into result"
    );
    let crate::source_state::expression::ExpressionNode::Name(path) =
        fixture.program.expression_table.expression_mut(result)
    else {
        panic!("the result occurrence changed kind");
    };
    path.head_symbol = symbols::SymbolHandle::invalid();
    assert_eq!(fixture.render(callable_type, &[], &[]), callable);
}

#[test]
fn witnesses_reach_every_node_kind() {
    let mut fixture = Fixture::new();
    let mut witnesses = type_witnesses(&mut fixture);
    witnesses.extend(constraint_witnesses(&mut fixture));
    witnesses.extend(expression_witnesses(&mut fixture));
    check(&fixture, &witnesses);

    let table = &fixture.program.type_reference_table;
    let mut types = Vec::new();
    let mut constraints = Vec::new();
    let mut domains = Vec::new();
    let mut lengths = Vec::new();
    for (_, node) in table.type_reference_rows() {
        insert_sorted(&mut types, type_kind(node));
        match node {
            TypeReferenceNode::Constrained {
                constraints: span, ..
            } => {
                for constraint in table.constraints(*span) {
                    insert_sorted(&mut constraints, constraint_kind(constraint));
                    if let TypeConstraintNode::Domain(domain) = constraint {
                        insert_sorted(&mut domains, domain_kind(&domain.subject));
                    }
                }
            }
            TypeReferenceNode::FixedArray { length, .. } => {
                insert_sorted(&mut lengths, length_kind(length));
            }
            _ => {}
        }
    }
    assert_eq!(types, TypeKind::ALL);
    assert_eq!(constraints, ConstraintKind::ALL);
    assert_eq!(domains, DomainKind::ALL);
    assert_eq!(lengths, LengthKind::ALL);

    let table = &fixture.program.expression_table;
    let mut expressions = Vec::new();
    let mut operators = Vec::new();
    let mut patterns = Vec::new();
    let mut actions = Vec::new();
    for (_, node) in table.iter_expressions() {
        insert_sorted(&mut expressions, expression_kind(node));
        match node {
            ExpressionNode::Binary(binary) => {
                insert_sorted(&mut operators, operator_kind(&binary.operator));
            }
            ExpressionNode::Match(dispatch) => {
                for arm in table.match_arms(dispatch.arms) {
                    if table.match_patterns(arm.patterns).is_empty() {
                        insert_sorted(&mut patterns, pattern_kind(&MatchPattern::Wildcard));
                    }
                    for component in table.match_patterns(arm.patterns) {
                        insert_sorted(&mut patterns, pattern_kind(component));
                        if let MatchPattern::Destructure(pattern) = component {
                            for field in table.match_fields(pattern.fields) {
                                insert_sorted(&mut actions, action_kind(&field.action));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    // A block value is an arm of an executable body and never an index
    // term: normalization refuses it, so no witness names one.
    assert_eq!(
        expressions,
        ExpressionKind::ALL
            .iter()
            .copied()
            .filter(|kind| *kind != ExpressionKind::Block)
            .collect::<Vec<_>>()
    );
    assert_eq!(operators, OperatorKind::ALL);
    assert_eq!(patterns, PatternKind::ALL);
    assert_eq!(actions, ActionKind::ALL);
}

#[test]
fn an_unflagged_marker_is_refused_with_its_reason() {
    let mut fixture = Fixture::new();
    let not_a_recipe = fixture.named("Payload");
    let array = fixture.array(FixedArrayLength::Expression(not_a_recipe));
    let text = fixture.render(array, &[], &[]);
    assert_eq!(
        read(&text).0,
        Err(TypeIdentityVisitError::Unadmitted(
            application_identity::type_identity::vocabulary::Unadmitted::InvalidIdentity
        )),
        "{text}"
    );
}
