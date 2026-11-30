/*
Authored contract invocations, `requires` proof facts, and parameter domain
membership (`contracts`) alongside shared parameter, type-parameter, evidence,
and callable-signature lowering (`signatures`).
*/

pub(crate) mod contracts {
    pub(crate) mod invocations {
        use crate::source_resolved as resolved;
        use crate::source_state as typed;
        use diagnostics::Diagnostic;
        use symbols::SymbolKind;

        pub(crate) fn lower_authored_invocations(
            program: &resolved::SymbolResolvedTrees,
            declarations: &[resolved::signature::InvocationReference],
            parameters: &[resolved::signature::StateParameter],
            owner: &str,
        ) -> Result<Vec<typed::signature::AuthoredInvocation>, Diagnostic> {
            let mut lowered = Vec::with_capacity(declarations.len());
            for written in declarations {
                let declaration = written.name();
                use typed::signature::AuthoredInvocationTarget as Target;
                let target = match written {
                    resolved::signature::InvocationReference::Service { service, .. } => {
                        let row =
                            program
                                .service_reaches
                                .definition(*service)
                                .ok_or_else(|| {
                                    Diagnostic::error("an invocation has no resolved service")
                                })?;
                        match &row.application {
                            Some(_) => Target::AppliedService(*service),
                            None => Target::Service(row.symbol),
                        }
                    }
                    resolved::signature::InvocationReference::Name(_) => {
                        match parameters.iter().enumerate().find(|(_, parameter)| {
                            parameter.name.as_str() == declaration.as_str()
                        }) {
                            Some((ordinal, parameter)) => Target::Parameter {
                                ordinal: u32::try_from(ordinal).map_err(|_| {
                                    Diagnostic::error(format!(
                                        "callable `{owner}` has too many invocation parameters for portable identity"
                                    ))
                                })?,
                                symbol: parameter.symbol,
                            },
                            None => invocation_target(program, declaration),
                        }
                    }
                };
                lowered.push(typed::signature::AuthoredInvocation {
                    name: crate::lowerer::name::lower_name(declaration),
                    source_span: declaration.source_span(),
                    target,
                });
            }
            Ok(lowered)
        }

        /// The requirement an `invokes` row that names no parameter selects,
        /// by the same scoped lookup that resolves every top-level name from
        /// the row's own source (modules.md, "Resolution"). When that lookup
        /// finds no requirement, it says why: nothing visible there has the
        /// spelling (`Undeclared`, wrong in every program), or something
        /// does (another kind, two requirements) and the row stays a request.
        /// A field path through a parameter is a valid row typing does not
        /// follow yet, so it is never classified as naming nothing.
        fn invocation_target(
            program: &resolved::SymbolResolvedTrees,
            declaration: &resolved::name::DiagnosticName,
        ) -> typed::signature::AuthoredInvocationTarget {
            use typed::signature::AuthoredInvocationTarget as Target;
            let name = declaration.as_str();
            let span = declaration.source_span();
            if let Some(service) = program
                .symbols
                .find_top_level_by_name_and_kinds_from_source(name, &[SymbolKind::Trait], span)
            {
                return Target::Service(service);
            }
            let plain_path = !name.is_empty()
                && name.split("::").all(|segment| {
                    !segment.is_empty()
                        && segment
                            .chars()
                            .all(|character| character == '_' || character.is_alphanumeric())
                });
            let visible = program
                .symbols
                .lookup_top_level_by_name_and_kinds_from_source_matching(
                    name,
                    &DECLARATION_KINDS,
                    span,
                    |_| true,
                );
            if declaration.is_source_backed()
                && plain_path
                && visible == crate::source_symbols::SymbolLookup::NotFound
            {
                Target::Undeclared
            } else {
                Target::Unresolved
            }
        }

        /// Every kind a top-level name can select: a written row naming any
        /// of these names something, even when it is not a requirement.
        pub(crate) const DECLARATION_KINDS: [SymbolKind; 16] = [
            SymbolKind::Module,
            SymbolKind::BuiltinType,
            SymbolKind::BuiltinFunction,
            SymbolKind::Data,
            SymbolKind::Domain,
            SymbolKind::Machine,
            SymbolKind::Operator,
            SymbolKind::Measure,
            SymbolKind::Proposition,
            SymbolKind::MathematicalDefinition,
            SymbolKind::State,
            SymbolKind::Trait,
            SymbolKind::Conformance,
            SymbolKind::Const,
            SymbolKind::WireSchema,
            SymbolKind::TypeAlias,
        ];
    }
    pub(crate) mod parameter_domains {
        use crate::lowerer::Lowerer;
        use crate::signatures::parameters::lower_state_parameter;
        use crate::source_resolved as resolved;
        use crate::source_state as typed;

        fn domain_constraints(
            program: &typed::TypedTrees,
            mut reference: typed::types::TypeReferenceHandle,
        ) -> Vec<(
            symbols::SymbolHandle,
            String,
            Vec<typed::types::TypeReferenceHandle>,
        )> {
            use typed::types::{TypeConstraintNode, TypeReferenceNode};
            let mut domains = Vec::new();
            loop {
                match program.type_reference_table.type_reference(reference) {
                    TypeReferenceNode::Reference { referee, .. } => reference = *referee,
                    TypeReferenceNode::Constrained {
                        base_type,
                        constraints,
                    } => {
                        for constraint in program.type_reference_table.constraints(*constraints) {
                            let TypeConstraintNode::Domain(domain) = constraint else {
                                continue;
                            };
                            if let Some(definition) = program.domain_definition(domain.symbol) {
                                domains.push((
                                    domain.symbol,
                                    definition.name.as_str().to_owned(),
                                    domain.arguments.clone(),
                                ));
                            }
                        }
                        reference = *base_type;
                    }
                    _ => {
                        if let Some(storage) = program.layout_storage_arguments(reference) {
                            reference = storage.semantic_type;
                        } else {
                            break;
                        }
                    }
                }
            }
            domains
        }

        pub(crate) type DomainConstrainedParameter = (
            symbols::SymbolHandle,
            typed::name::Identifier,
            symbols::SymbolHandle,
            String,
            Vec<typed::types::TypeReferenceHandle>,
        );

        pub(crate) fn lower_state_parameters_collecting_domain_constraints(
            lowerer: &mut Lowerer,
            parameters: arena::HandleSpan<resolved::signature::StateParameter>,
            mut push_parameter: impl FnMut(&mut typed::TypedTrees, typed::signature::StateParameter),
        ) -> Result<Vec<DomainConstrainedParameter>, diagnostics::Diagnostic> {
            let mut domain_constrained_parameters: Vec<DomainConstrainedParameter> = Vec::new();
            for parameter in lowerer.source_trees.state_parameters(parameters) {
                let parameter = lower_state_parameter(lowerer, parameter)?;
                for (domain_symbol, domain_full_name, domain_arguments) in
                    domain_constraints(&lowerer.typed_trees, parameter.type_reference)
                {
                    domain_constrained_parameters.push((
                        parameter.symbol,
                        parameter.name.clone(),
                        domain_symbol,
                        domain_full_name,
                        domain_arguments,
                    ));
                }
                push_parameter(&mut lowerer.typed_trees, parameter);
            }
            Ok(domain_constrained_parameters)
        }

        pub(crate) fn push_domain_membership_contracts(
            lowerer: &mut Lowerer,
            domain_constrained_parameters: Vec<DomainConstrainedParameter>,
            mut push_contract: impl FnMut(&mut typed::TypedTrees, typed::signature::SignatureContract),
        ) {
            for (param_symbol, param_name, domain_symbol, domain_full_name, domain_arguments) in
                domain_constrained_parameters
            {
                let contract = lowerer.typed_trees.parameter_domain_membership_contract(
                    param_symbol,
                    param_name,
                    domain_symbol,
                    &domain_full_name,
                    domain_arguments,
                    );
                push_contract(&mut lowerer.typed_trees, contract);
            }
        }
    }
    pub(crate) mod proof_facts {
        pub(crate) mod domain_selections {
            use crate::source_state::deferred_refusals::DeferredRequest;
            use crate::source_state::{TypedTrees, domain::ProofFact};
            use diagnostics::Diagnostic;

            /// Select a pending membership's exact declared carrier family.
            /// Missing types and ambiguous families stay deferred on their
            /// real declaration owners; selecting a domain proves no membership.
            pub(crate) fn normalize(
                source: &crate::source_resolved::SymbolResolvedTrees,
                program: &mut TypedTrees,
                owners: &crate::expressions::operand_owners::CohortOperandOwners,
                proof_fact_frontier: usize,
                include: impl Fn(arena::Handle<ProofFact>) -> bool,
            ) -> Result<(), Diagnostic> {
                use crate::declaration_selection::{
                    AuthoredDeclarationSelectionKind as Kind,
                    AuthoredDeclarationSelectionLateBinding as Binding,
                    AuthoredDeclarationSelectionTarget as Target,
                };
                let unselected = program
                    .proof_facts
                    .iter_from(proof_fact_frontier)
                    .filter(|(handle, _)| include(*handle))
                    .filter_map(|(handle, fact)| match fact {
                        ProofFact::Membership(membership)
                            if !membership.domain_symbol.is_valid()
                                && membership.authored_domain_selection.is_some() =>
                        {
                            Some((handle, *membership))
                        }
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                if unselected.is_empty() {
                    return Ok(());
                }
                let mut rows = Vec::new();
                let mut updates = Vec::new();
                let mut types = crate::types::typing_queries::DeclaredExpressionTypes::default();
                for (handle, membership) in unselected {
                    let value = membership.value;
                    let source_span = program
                        .proof_fact_source_span(handle)
                        .or_else(|| program.expression_table.try_source_span(value))
                        .unwrap_or_default();
                    let holders = owners
                        .expression_owners(value)
                        .filter(|owner| owner.is_valid())
                        .collect::<Vec<_>>();
                    if holders.is_empty() {
                        return Err(crate::unavailable_judgment(
                            "contract membership carrier selection",
                        )
                        .with_source_span(source_span));
                    }
                    let mut carriers = Vec::new();
                    let mut missing = false;
                    for owner in &holders {
                        let found = types.get(program, *owner, value).and_then(|reference| {
                            super::membership_carrier_type(program, reference)
                        });
                        let Some(found) = found else {
                            missing = true;
                            continue;
                        };
                        let plain = |reference| {
                            program
                                .type_reference_table
                                .unconstrained_type_reference(reference)
                        };
                        if let Some(&first) = carriers.first()
                            && plain(first) != plain(found)
                            && program.package_qualified_type_identity(plain(first))
                                != program.package_qualified_type_identity(plain(found))
                        {
                            return Err(Diagnostic::error(
                                "domain membership has conflicting declared carrier contexts",
                            )
                            .with_source_span(source_span));
                        }
                        if !carriers.contains(&found) {
                            carriers.push(found);
                        }
                    }
                    if !missing && !carriers.is_empty() {
                        let occurrence = membership.authored_domain_selection.ok_or_else(|| {
                            crate::unavailable_judgment("contract membership custody")
                        })?;
                        let selection = program
                            .authored_declaration_selections()
                            .get(occurrence)
                            .ok_or_else(|| {
                            crate::unavailable_judgment("contract membership custody")
                        })?;
                        let authored_span = selection.source_span();
                        if selection.kind() != Kind::DomainMembership
                            || authored_span.span.start >= authored_span.span.end
                            || !matches!(
                                selection.target(),
                                Target::LateBound(Binding::CheckedDomainMembership)
                                    | Target::Resolved(_)
                            )
                        {
                            return Err(crate::unavailable_judgment(
                                "contract membership domain custody",
                            )
                            .with_source_span(source_span));
                        }
                        let name = program
                            .domain_path_members(membership.domain)
                            .iter()
                            .map(|part| part.as_str())
                            .collect::<Vec<_>>()
                            .join("::");
                        let arguments = program
                            .type_reference_table
                            .type_reference_handles(membership.domain_arguments)
                            .to_vec();
                        let written =
                            crate::types::type_reference::carrier_qualifications::DomainUse {
                                name: &name,
                                arguments: &arguments,
                                reference: Some(authored_span),
                                retained: symbols::SymbolHandle::invalid(),
                            };
                        let mut selected = None;
                        for carrier in carriers {
                            let matches = written.on_operand(source, program, carrier);
                            let [domain] = matches.as_slice() else {
                                if let [first, second, ..] = matches.as_slice() {
                                    return Err(Diagnostic::error(format!("ambiguous domain `{name}`: competing visible declarations `{}` and `{}`",
                                        source.symbols.display_path(first.symbol, "::"), source.symbols.display_path(second.symbol, "::"))).with_source_span(authored_span));
                                }
                                selected = None;
                                break;
                            };
                            super::check_membership_argument_count(
                                program,
                                domain,
                                arguments.len(),
                            )
                            .map_err(|error| error.with_source_span(source_span))?;
                            if selected.is_some_and(|earlier| earlier != domain.symbol) {
                                return Err(Diagnostic::error("domain membership selects different declarations in its carrier contexts").with_source_span(source_span));
                            }
                            selected = Some(domain.symbol);
                        }
                        if let Some(domain) = selected {
                            updates.push((handle, occurrence, domain));
                            continue;
                        }
                    }
                    rows.extend(holders.into_iter().map(|owner| (owner, source_span)));
                }
                let mut selections = program.authored_declaration_selections().clone();
                for (_, occurrence, domain) in &updates {
                    if let Some(resolved) = selections
                        .get(*occurrence)
                        .and_then(|selection| selection.target().as_resolved().copied())
                    {
                        if resolved.selected_symbol() != *domain {
                            return Err(Diagnostic::error(
                                "copied contract membership changes its authored domain declaration",
                            ));
                        }
                    } else {
                        selections.finalize_late_bound(*occurrence, Binding::CheckedDomainMembership, *domain)
                            .map_err(|error| Diagnostic::error(format!(
                                "failed to finalize contract membership domain custody: {error:?}",
                            )))?;
                    }
                }
                program.retain_authored_declaration_selections(selections);
                for (handle, _, domain) in updates {
                    let ProofFact::Membership(membership) = program.proof_facts.get_mut(handle)
                    else {
                        return Err(Diagnostic::error("domain membership changed its fact kind"));
                    };
                    membership.domain_symbol = domain;
                }
                for (owner, source_span) in rows {
                    program.record_deferred_refusal(
                        owner,
                        DeferredRequest::ContractMembershipSelection,
                        source_span,
                    );
                }
                Ok(())
            }

            #[cfg(test)]
            mod tests {
                use super::*;
                use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;
                use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
                use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding as Binding;
                use crate::source_state::data::DataDefinition;
                use crate::source_state::domain::ProofMembershipFact;
                use crate::source_state::expression::ExpressionNode;
                use crate::source_state::name::Identifier;
                use crate::source_symbols::SymbolTableBuilder;
                use symbols::{SymbolKind, SymbolNameRef};

                /// A program with data `Held` and `Bystander`, and one
                /// membership fact whose domain selection stays late-bound.
                /// With `held`, the fact is `Held`'s `requires` clause;
                /// without it, no declaration holds the fact.
                fn unselected_membership(held: bool) -> (TypedTrees, [symbols::SymbolHandle; 2]) {
                    let mut builder = SymbolTableBuilder::new();
                    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
                    let declarations = builder.insert_children(
                        root,
                        [
                            (SymbolKind::Data, SymbolNameRef::Static("Held")),
                            (SymbolKind::Data, SymbolNameRef::Static("Bystander")),
                        ],
                    );
                    let [holder, bystander] =
                        [declarations.handle_at(0), declarations.handle_at(1)];
                    let mut program = TypedTrees {
                        symbols: builder.finish(),
                        ..Default::default()
                    };
                    let span = source_text::SourceSpan::new(
                        source_text::SourceId::default(),
                        source_text::Span::new(4, 9),
                    );
                    let selection = program
                        .record_late_bound_authored_declaration_selection(
                            span,
                            Exposure::PrivateImplementation,
                            Kind::DomainMembership,
                            Binding::CheckedDomainMembership,
                        )
                        .unwrap();
                    let value = program.expression_table.insert(ExpressionNode::Integer(
                        numeric_literals::IntegerLiteral::from_value(1),
                    ));
                    let mut facts = arena::HandleSpan::empty();
                    let fact = program.proof_facts.append_to_span(
                        &mut facts,
                        ProofFact::Membership(ProofMembershipFact {
                            value,
                            authored_domain_selection: Some(selection),
                            ..Default::default()
                        }),
                    );
                    program.set_proof_fact_source_span(fact, span);
                    program.push_data_definition(DataDefinition {
                        symbol: holder,
                        name: Identifier::generated("Held"),
                        requires_facts: if held {
                            facts
                        } else {
                            arena::HandleSpan::empty()
                        },
                        ..Default::default()
                    });
                    program.push_data_definition(DataDefinition {
                        symbol: bystander,
                        name: Identifier::generated("Bystander"),
                        ..Default::default()
                    });
                    (program, [holder, bystander])
                }

                #[test]
                fn pending_reference_memberships_select_the_exact_referent_carrier() {
                    let program = crate::qualified_operator_home_tests::checked(&[(
                        "memberships.omg",
                        r#"
                            domain [u8; 4]::Ascii;
                            domain [u8; 16]::Ascii;
                            machine short(value: @[u8; 4]) ensures value in Ascii {}
                            machine long(value: @mutable [u8; 16]) ensures value in Ascii {}
                        "#,
                    )])
                    .expect("reference membership retains its actual carrier family");
                    let mut seen = Vec::new();
                    for (_, fact) in program.proof_facts.iter() {
                        let ProofFact::Membership(membership) = fact else {
                            continue;
                        };
                        let occurrence = membership
                            .authored_domain_selection
                            .expect("written membership retains declaration custody");
                        let selection = program
                            .authored_declaration_selections()
                            .get(occurrence)
                            .expect("retained occurrence");
                        assert_eq!(
                            selection.target().as_resolved().unwrap().selected_symbol(),
                            membership.domain_symbol
                        );
                        assert!(membership.semantic_domain.is_valid());
                        let domain = program
                            .domain_definition_for_instance(
                                membership.domain_symbol,
                                membership.semantic_domain,
                            )
                            .expect("the complete selected domain application");
                        let crate::source_state::types::TypeReferenceNode::FixedArray {
                            length,
                            ..
                        } = program
                            .type_reference_table
                            .type_reference(domain.target_type)
                        else {
                            panic!("the selected carrier is the actual fixed array")
                        };
                        let crate::source_state::types::FixedArrayLength::Literal(length) = length
                        else {
                            panic!("the complete capacity is retained")
                        };
                        seen.push(*length);
                    }
                    seen.sort_unstable();
                    assert_eq!(seen, [4, 16]);
                }

                #[test]
                fn indexed_membership_selection_preserves_the_authored_arguments() {
                    let program = crate::qualified_operator_home_tests::checked(&[(
                        "indexed-membership.omg",
                        r#"
                            domain<Index> i64::Tagged<Index>;
                            machine retains(value: @i64) ensures $value in Tagged<u32> {}
                        "#,
                    )])
                    .expect("the indexed membership retains its complete application");
                    let memberships = program
                        .proof_facts
                        .iter()
                        .filter_map(|(_, fact)| {
                            let ProofFact::Membership(membership) = fact else {
                                return None;
                            };
                            Some(membership)
                        })
                        .collect::<Vec<_>>();
                    let [membership] = memberships.as_slice() else {
                        panic!("one membership")
                    };
                    let arguments = program
                        .type_reference_table
                        .type_reference_handles(membership.domain_arguments);
                    assert_eq!(arguments.len(), 1);
                    assert_eq!(
                        program.domain_arguments_for_instance(
                            membership.domain_symbol,
                            membership.semantic_domain
                        ),
                        Some(arguments)
                    );
                    let crate::source_state::types::TypeReferenceNode::Named { symbol, .. } =
                        program.type_reference_table.type_reference(arguments[0])
                    else {
                        panic!("the actual index type is retained")
                    };
                    assert_eq!(
                        program.symbols.builtin_type_atom(*symbol),
                        Some(symbols::BuiltinTypeAtom::Integer(
                            numerics::integer_carrier::FixedInteger::unsigned(32)
                        ))
                    );
                }

                #[test]
                fn a_membership_with_another_capacity_stays_unselected() {
                    let program = crate::qualified_operator_home_tests::checked(&[(
                        "mismatched-membership.omg",
                        r#"
                            domain [u8; 4]::Ascii;
                            domain [u8; 16]::Ascii;
                            machine wrong(value: @[u8; 32]) ensures value in Ascii {}
                        "#,
                    )])
                    .expect("unserved carrier selection stays on its actual declaration");
                    let wrong = program
                        .machines()
                        .iter()
                        .find(|machine| machine.name.as_str() == "wrong")
                        .unwrap();
                    assert_eq!(
                        program
                            .deferred_refusal(wrong.symbol)
                            .map(|row| row.request),
                        Some(DeferredRequest::ContractMembershipSelection)
                    );
                    for (_, fact) in program.proof_facts.iter() {
                        let ProofFact::Membership(membership) = fact else {
                            continue;
                        };
                        assert!(!membership.domain_symbol.is_valid());
                        assert!(!membership.semantic_domain.is_valid());
                    }
                }

                #[test]
                fn copied_membership_cannot_change_its_authored_domain() {
                    let text = r#"
                        domain u32::First;
                        domain u32::Second;
                        machine keep(value: @u32) ensures $value in First {}
                    "#;
                    let mut sources = crate::source_inputs::SourceMap::default();
                    let id = sources
                        .add("membership-custody.omg".into(), text.to_owned())
                        .source_id;
                    let tokens = crate::frontend_fixture::Lexer::new(text)
                        .tokenize()
                        .unwrap();
                    let syntax =
                        crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap();
                    let mut request = crate::resolution::ResolutionRequest::new(syntax);
                    request.sources = Some(std::sync::Arc::new(sources));
                    let resolved = crate::resolution::resolve(request).unwrap();
                    let mut program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
                    let handle = program
                        .proof_facts
                        .iter()
                        .find_map(|(handle, fact)| {
                            matches!(fact, ProofFact::Membership(_)).then_some(handle)
                        })
                        .unwrap();
                    let second = program
                        .domain_path_members
                        .insert_many([Identifier::generated("Second")]);
                    let ProofFact::Membership(membership) = program.proof_facts.get_mut(handle)
                    else {
                        panic!("one authored membership")
                    };
                    membership.domain = second;
                    membership.domain_symbol = symbols::SymbolHandle::invalid();
                    membership.semantic_domain = semantic_vocabulary::SemanticDomainId::NULL;
                    let owners =
                        crate::expressions::operand_owners::CohortOperandOwners::full(&program);
                    let error =
                        normalize(&resolved, &mut program, &owners, 0, |_| true).unwrap_err();
                    assert!(
                        error
                            .message
                            .contains("changes its authored domain declaration"),
                        "{}",
                        error.message
                    );
                    let ProofFact::Membership(membership) = program.proof_facts.get(handle) else {
                        panic!("membership retained")
                    };
                    assert!(!membership.domain_symbol.is_valid());
                }

                #[test]
                fn an_unselected_membership_refuses_only_the_declaration_holding_it() {
                    let (mut program, [holder, bystander]) = unselected_membership(true);
                    let owners =
                        crate::expressions::operand_owners::CohortOperandOwners::full(&program);
                    normalize(
                        &crate::source_resolved::SymbolResolvedTrees::default(),
                        &mut program,
                        &owners,
                        0,
                        |_| true,
                    )
                    .unwrap();
                    assert_eq!(
                        program.deferred_refusal(holder).map(|row| row.request),
                        Some(DeferredRequest::ContractMembershipSelection)
                    );
                    assert!(program.deferred_refusal(bystander).is_none());
                }

                #[test]
                fn an_unselected_membership_no_declaration_holds_still_refuses() {
                    let (mut program, [holder, bystander]) = unselected_membership(false);
                    let owners =
                        crate::expressions::operand_owners::CohortOperandOwners::full(&program);
                    let error = normalize(
                        &crate::source_resolved::SymbolResolvedTrees::default(),
                        &mut program,
                        &owners,
                        0,
                        |_| true,
                    )
                    .unwrap_err();
                    assert!(
                        error
                            .message
                            .contains("contract membership carrier selection"),
                        "{}",
                        error.message
                    );
                    assert!(program.deferred_refusal(holder).is_none());
                    assert!(program.deferred_refusal(bystander).is_none());
                }
            }
        }
        use crate::types::type_reference::lower_type_reference_into_table;
        pub(crate) use domain_selections::normalize as normalize_membership_selections;

        use crate::expressions::expression::{
            lower_expression_handle_from_table_with_symbol_substitution, lower_fact_expression,
        };
        use crate::expressions::proposition::is_proposition_call_target;
        use crate::lowerer::Lowerer;
        use crate::lowerer::name::lower_name;
        use crate::source_resolved as resolved;
        use crate::source_state as typed;
        use crate::source_symbols::JoinedPath;
        use crate::tables::resolved_expressions;
        use crate::types::type_reference::domain_aliases::expand_domain_reference;
        use arena::HandleSpan;
        use diagnostics::Diagnostic;

        pub(crate) fn lower_proof_facts(
            lowerer: &mut Lowerer,
            facts: HandleSpan<resolved::domain::ProofFact>,
        ) -> Result<HandleSpan<typed::domain::ProofFact>, Diagnostic> {
            let mut lowered = HandleSpan::empty();

            for (offset, fact) in lowerer.source_trees.proof_facts(facts).iter().enumerate() {
                let source_fact =
                    facts.handle_at(u32::try_from(offset).expect("proof fact offset overflow"));
                let source_span = lowerer.source_trees.proof_fact_source_span(source_fact);
                match fact {
                    resolved::domain::ProofFact::Expression(expression) => {
                        let fact = lower_expression_fact(lowerer, *expression)?;
                        let handle = lowerer
                            .typed_trees
                            .proof_facts
                            .append_to_span(&mut lowered, fact);
                        if let Some(source_span) = source_span {
                            lowerer
                                .typed_trees
                                .set_proof_fact_source_span(handle, source_span);
                        }
                    }
                    resolved::domain::ProofFact::Membership(membership) => {
                        let value = lower_expression_handle_from_table_with_symbol_substitution(
                            Some(lowerer.source_trees),
                            &lowerer.source_trees.tables.bodies.expressions,
                            &mut lowerer.typed_trees,
                            membership.value,
                            None,
                        )?;
                        let authored_path = lowerer
                            .source_trees
                            .domain_path_members(membership.domain)
                            .to_vec();
                        let domain_arguments =
                            lower_membership_domain_arguments(lowerer, membership, source_span)?;
                        let expanded = expand_domain_reference(
                            lowerer.source_trees,
                            &lowerer.typed_trees,
                            membership.domain_symbol,
                            authored_path,
                        )?;
                        if !domain_arguments.is_empty() && expanded.len() != 1 {
                            let alias = lowerer
                                .source_trees
                                .domain_path_members(membership.domain)
                                .joined_path();
                            return Err(with_optional_source_span(
                                Diagnostic::error(format!(
                                    "domain alias `{alias}` does not take index arguments"
                                )),
                                source_span,
                            ));
                        }
                        for atom in expanded {
                            let mut domain = HandleSpan::empty();
                            for member in atom.path {
                                lowerer
                                    .typed_trees
                                    .domain_path_members
                                    .append_to_span(&mut domain, lower_name(&member));
                            }
                            let (semantic_domain, domain_arguments) = match atom.application {
                                Some((identity, indices)) => (
                                    identity,
                                    lowerer
                                        .typed_trees
                                        .type_reference_table
                                        .insert_type_reference_handles(indices),
                                ),
                                None => (
                                    semantic_vocabulary::SemanticDomainId::NULL,
                                    domain_arguments,
                                ),
                            };
                            let handle = lowerer.typed_trees.proof_facts.append_to_span(
                                &mut lowered,
                                typed::domain::ProofFact::Membership(
                                    typed::domain::ProofMembershipFact {
                                        value,
                                        domain,
                                        domain_symbol: atom.symbol,
                                        domain_arguments,
                                        semantic_domain,
                                        authored_domain_selection: membership
                                            .authored_domain_selection,
                                    },
                                ),
                            );
                            if let Some(source_span) = source_span {
                                lowerer
                                    .typed_trees
                                    .set_proof_fact_source_span(handle, source_span);
                            }
                        }
                    }
                }
            }

            Ok(lowered)
        }

        fn with_optional_source_span(
            diagnostic: Diagnostic,
            source_span: Option<source_text::SourceSpan>,
        ) -> Diagnostic {
            match diagnostic.source_span.or(source_span) {
                Some(source_span) => diagnostic.with_source_span(source_span),
                None => diagnostic,
            }
        }

        fn lower_membership_domain_arguments(
            lowerer: &mut Lowerer,
            membership: &resolved::domain::ProofMembershipFact,
            source_span: Option<source_text::SourceSpan>,
        ) -> Result<HandleSpan<typed::types::TypeReferenceHandle>, Diagnostic> {
            if membership.domain_arguments.is_empty() {
                return Ok(HandleSpan::empty());
            }
            let source_arguments = lowerer
                .source_trees
                .child_type_references(membership.domain_arguments)
                .to_vec();
            let mut arguments = Vec::with_capacity(source_arguments.len());
            for argument in &source_arguments {
                arguments.push(lower_type_reference_into_table(lowerer, argument)?);
            }
            if let Some(domain) = lowerer
                .typed_trees
                .domain_definition(membership.domain_symbol)
            {
                check_membership_argument_count(&lowerer.typed_trees, domain, arguments.len())
                    .map_err(|diagnostic| with_optional_source_span(diagnostic, source_span))?;
            }
            Ok(lowerer
                .typed_trees
                .type_reference_table
                .insert_type_reference_handles(arguments))
        }

        fn check_membership_argument_count(
            program: &typed::TypedTrees,
            domain: &typed::domain::DomainDefinition,
            supplied: usize,
        ) -> Result<(), Diagnostic> {
            let index_parameters = typed::domain::index_parameters(program, domain);
            if supplied != index_parameters.len() {
                return Err(Diagnostic::error(format!(
                    "domain family `{}` requires {} closed index argument(s), but {} were supplied",
                    domain.name,
                    index_parameters.len(),
                    supplied
                )));
            }
            Ok(())
        }

        /// Membership on a reference names the domains of its referent.
        /// Keep the complete nominal carrier; neither field layout nor a
        /// receiving domain may replace the actual operand's declared type.
        fn membership_carrier_type(
            program: &typed::TypedTrees,
            reference: typed::types::TypeReferenceHandle,
        ) -> Option<typed::types::TypeReferenceHandle> {
            let types = &program.type_reference_table;
            if !types.contains_type_reference(reference) {
                return None;
            }
            let carrier = types.unconstrained_type_reference(reference);
            let carrier = match types.type_reference(carrier) {
                typed::types::TypeReferenceNode::Reference { referee, .. } => {
                    if !types.contains_type_reference(*referee) {
                        return None;
                    }
                    *referee
                }
                _ => reference,
            };
            types.contains_type_reference(carrier).then_some(carrier)
        }

        pub(crate) fn has_pending_memberships_from(
            program: &typed::TypedTrees,
            proof_fact_frontier: usize,
        ) -> bool {
            program
                .proof_facts
                .iter_from(proof_fact_frontier)
                .any(|(_, fact)| {
                    let Some(membership) = fact.as_membership() else {
                        return false;
                    };
                    if !membership.domain_symbol.is_valid() {
                        return membership.authored_domain_selection.is_some();
                    }
                    program
                        .domain_arguments_for_instance(
                            membership.domain_symbol,
                            membership.semantic_domain,
                        )
                        .is_none()
                })
        }

        pub(crate) fn intern_proof_membership_instances(
            program: &mut typed::TypedTrees,
            owners: &mut crate::expressions::operand_owners::CohortOperandOwners,
            proof_fact_frontier: usize,
            include: impl Fn(arena::Handle<typed::domain::ProofFact>) -> bool,
        ) -> Result<(), Diagnostic> {
            let mut types = crate::types::typing_queries::DeclaredExpressionTypes::default();
            let mut instances = Vec::new();
            for (handle, fact) in program
                .proof_facts
                .iter_from(proof_fact_frontier)
                .filter(|(handle, _)| include(*handle))
            {
                let Some(membership) = fact.as_membership() else {
                    continue;
                };
                if !membership.domain_symbol.is_valid() {
                    continue;
                }
                if program
                    .domain_arguments_for_instance(
                        membership.domain_symbol,
                        membership.semantic_domain,
                    )
                    .is_some()
                {
                    continue;
                }
                let Some(domain) = program.domain_definition(membership.domain_symbol) else {
                    continue;
                };
                let source_span = program.proof_fact_source_span(handle);
                check_membership_argument_count(program, domain, membership.domain_arguments.len())
                    .map_err(|diagnostic| with_optional_source_span(diagnostic, source_span))?;
                let alias = membership.authored_domain_selection
                    .and_then(|occurrence| program.authored_declaration_selections().get(occurrence))
                    .and_then(|selection| match selection.target() {
                        crate::declaration_selection::AuthoredDeclarationSelectionTarget::Resolved(selected) =>
                            program.domain_definition(selected.selected_symbol()),
                        _ => None,
                    })
                    .filter(|written| written.alias.is_some() && written.type_parameters.is_empty());
                if let Some(alias) = alias {
                    // The fact names one expanded leaf. Its carrier comes from
                    // the written alias, including when the candidate's own
                    // carrier is different. The ordinary membership check compares them.
                    let identity = typed::domain::expanded_alias_members(program, alias.symbol)
                        .ok()
                        .and_then(|leaves| {
                            leaves.into_iter().find(|(leaf, identity)| {
                                leaf.symbol == domain.symbol
                                    && (!membership.semantic_domain.is_valid()
                                        || *identity == membership.semantic_domain)
                            })
                        })
                        .map(|(_, identity)| identity)
                        .unwrap_or_default();
                    instances.push((
                        handle,
                        domain.symbol,
                        None,
                        membership.domain_arguments,
                        identity,
                    ));
                    continue;
                }
                if program.domain_type_parameters(domain).is_empty() {
                    instances.push((
                        handle,
                        membership.domain_symbol,
                        None,
                        membership.domain_arguments,
                        domain.semantic_id,
                    ));
                    continue;
                }
                let arguments = membership.domain_arguments;
                let mut carrier = None;
                let mut missing = false;
                let holders = owners
                    .expression_owners(membership.value)
                    .collect::<Vec<_>>();
                for owner in &holders {
                    let Some(found) = types
                        .get(program, *owner, membership.value)
                        .and_then(|reference| membership_carrier_type(program, reference))
                        .map(|reference| {
                            program
                                .type_reference_table
                                .unconstrained_type_reference(reference)
                        })
                    else {
                        missing = true;
                        continue;
                    };
                    if carrier.is_some_and(|earlier| {
                        program.package_qualified_type_identity(earlier)
                            != program.package_qualified_type_identity(found)
                    }) {
                        return Err(with_optional_source_span(
                            Diagnostic::error(
                                "domain membership has conflicting declared carrier contexts",
                            ),
                            source_span,
                        ));
                    }
                    carrier = Some(found);
                }
                if missing || carrier.is_none() {
                    // A missing receiving type is pending work on its actual
                    // declaration, not permission to guess the family's carrier.
                    instances.push((
                        handle,
                        membership.domain_symbol,
                        None,
                        arguments,
                        semantic_vocabulary::SemanticDomainId::NULL,
                    ));
                } else {
                    instances.push((
                        handle,
                        membership.domain_symbol,
                        carrier,
                        arguments,
                        semantic_vocabulary::SemanticDomainId::NULL,
                    ));
                }
            }
            let mut updated_facts = Vec::new();
            for (handle, declaration, carrier, arguments, original) in instances {
                let (semantic_domain, supplied) = if let Some(carrier) = carrier {
                    crate::types::type_reference::selected_domain_application(
                        program,
                        declaration,
                        carrier,
                        arguments,
                    )
                    .map_err(|diagnostic| {
                        with_optional_source_span(
                            diagnostic,
                            program.proof_fact_source_span(handle),
                        )
                    })?
                } else if original.is_valid() {
                    (original, arguments)
                } else {
                    let typed::domain::ProofFact::Membership(membership) =
                        program.proof_facts.get(handle)
                    else {
                        return Err(Diagnostic::error("domain membership changed its fact kind"));
                    };
                    let holders = owners
                        .expression_owners(membership.value)
                        .collect::<Vec<_>>();
                    let source_span = program.proof_fact_source_span(handle).unwrap_or_default();
                    if holders.is_empty() {
                        return Err(with_optional_source_span(
                            Diagnostic::error(
                                "no product route yet: domain membership has no declared carrier owner",
                            ),
                            Some(source_span),
                        ));
                    }
                    for owner in holders {
                        program.record_deferred_refusal(
                            owner,
                            typed::deferred_refusals::DeferredRequest::ContractMembershipSelection,
                            source_span,
                        );
                    }
                    continue;
                };
                if let typed::domain::ProofFact::Membership(membership) =
                    program.proof_facts.get_mut(handle)
                {
                    let value = membership.value;
                    membership.semantic_domain = semantic_domain;
                    membership.domain_arguments = supplied;
                    if supplied != arguments {
                        updated_facts.push((value, handle));
                    }
                }
            }
            for (value, handle) in updated_facts {
                owners.propagate_proof_fact_for_value(
                    program,
                    value,
                    program.proof_facts.get(handle),
                );
            }
            owners.sync_applications(program);
            Ok(())
        }

        pub(crate) fn lower_contract_kind(
            kind: &resolved::signature::SignatureContractKind,
        ) -> typed::signature::SignatureContractKind {
            match kind {
                resolved::signature::SignatureContractKind::Requires => {
                    typed::signature::SignatureContractKind::Requires
                }
                resolved::signature::SignatureContractKind::Ensures => {
                    typed::signature::SignatureContractKind::Ensures
                }
                resolved::signature::SignatureContractKind::EnsuresForResultCase {
                    result_data,
                    result_case,
                } => typed::signature::SignatureContractKind::EnsuresForResultCase {
                    result_data: *result_data,
                    result_case: *result_case,
                },
                resolved::signature::SignatureContractKind::Crashes { cause } => {
                    typed::signature::SignatureContractKind::Crashes {
                        cause: match cause {
                            resolved::signature::CrashCause::Trap => {
                                typed::signature::CrashCause::Trap
                            }
                            resolved::signature::CrashCause::Abort => {
                                typed::signature::CrashCause::Abort
                            }
                        },
                    }
                }
            }
        }

        pub(crate) fn lower_signature_contract(
            lowerer: &mut Lowerer,
            contract: &resolved::signature::SignatureContract,
        ) -> Result<typed::signature::SignatureContract, Diagnostic> {
            // Every callable contract admits total policy arithmetic, including
            // requirements without a body. The declaration kind is irrelevant.
            let facts = lowerer.admitting_contract_policy_operators(|lowerer| {
                lower_proof_facts(lowerer, contract.facts)
            })?;
            Ok(typed::signature::SignatureContract {
                kind: lower_contract_kind(&contract.kind),
                keyword_source_span: contract.keyword_source_span,
                binding: contract
                    .binding
                    .as_ref()
                    .map(crate::lowerer::name::lower_name),
                facts,
            })
        }

        pub(crate) fn lower_expression_fact(
            lowerer: &mut Lowerer,
            expression: resolved::expression::ExpressionHandle,
        ) -> Result<typed::domain::ProofFact, Diagnostic> {
            if let resolved::expression::ExpressionNode::Call(call) =
                resolved_expressions(lowerer.source_trees).expression(expression)
                && is_proposition_call_target(&lowerer.source_trees.symbols, call.target_symbol)
            {
                return crate::expressions::proposition::lower_proposition_application(
                    lowerer, call,
                )
                .map(typed::domain::ProofFact::Proposition);
            }
            lower_fact_expression(lowerer, expression).map(typed::domain::ProofFact::Expression)
        }
        pub(crate) fn lower_statement_fact(
            lowerer: &mut Lowerer,
            expression: resolved::expression::ExpressionHandle,
        ) -> Result<arena::Handle<typed::domain::ProofFact>, Diagnostic> {
            let span = resolved_expressions(lowerer.source_trees).source_span(expression);
            let fact = lower_expression_fact(lowerer, expression)?;
            let handle = lowerer.typed_trees.proof_facts.insert(fact);
            lowerer.typed_trees.set_proof_fact_source_span(handle, span);
            Ok(handle)
        }
    }
}

pub(crate) mod signatures {
    pub(crate) mod callable_signature {
        use crate::lowerer::Lowerer;
        use crate::lowerer::name::lower_names;
        use crate::signatures::type_parameters::lower_type_parameters;
        use crate::source_resolved as resolved;
        use crate::source_state as typed;
        use diagnostics::Diagnostic;

        use crate::contracts::invocations::lower_authored_invocations;

        pub(crate) fn lower_state_signature(
            lowerer: &mut Lowerer,
            signature: &resolved::signature::StateSignature,
        ) -> Result<typed::signature::StateSignature, Diagnostic> {
            let mut typed_signature = typed::signature::StateSignature {
                symbol: signature.symbol,
                name: crate::lowerer::name::lower_name(&signature.name),
                spelling: signature.spelling,
                lifetime_parameters: lower_names(&signature.lifetime_parameters),
                type_parameters: Default::default(),
                conformance_bounds: crate::signatures::evidence::lower_conformance_bounds(
                    lowerer,
                    &signature.conformance_bounds,
                )?,
                is_default: signature.is_default,
                parameters: Default::default(),
                native_callback_parameters: signature
                    .native_callback_parameters
                    .iter()
                    .map(|parameter| typed::signature::NativeCallbackParameter {
                        name: crate::lowerer::name::lower_name(&parameter.name),
                        binder: crate::lowerer::name::lower_name(&parameter.binder),
                        native_ordinal: parameter.native_ordinal,
                    })
                    .collect(),
                return_type: crate::types::type_reference::lower_return_type(
                    lowerer,
                    &signature.return_type,
                )?,
                invokes: Default::default(),
                service_reach_row: signature.service_reach_row,
                service_reach_is_installation_bound: signature.service_reach_is_installation_bound,
                suspends_keyword_source_spans: signature.suspends_keyword_source_spans.clone(),
                blocks_keyword_source_spans: signature.blocks_keyword_source_spans.clone(),
                suspends: signature.suspends,
                blocks: signature.blocks,
                admitted_same_stack_bytes: signature.admitted_same_stack_bytes,
                contracts: Default::default(),
                termination_guarantee: if signature.terminates_guarantee {
                    source_declarations::TerminationGuarantee::Terminates {
                        premises: Vec::new(),
                    }
                } else {
                    source_declarations::TerminationGuarantee::NoGuarantee
                },
                declares_no_crash_route: signature.declares_no_crash_route,
            };

            typed_signature.type_parameters =
                lower_type_parameters(lowerer, signature.type_parameters)?;

            let domain_constrained_parameters =
        crate::contracts::parameter_domains::lower_state_parameters_collecting_domain_constraints(
            lowerer,
            signature.parameters,
            |typed_trees, parameter| {
                typed_trees.push_state_signature_parameter(&mut typed_signature, parameter)
            },
        )?;

            let invocations = lower_authored_invocations(
                lowerer.source_trees,
                lowerer.source_trees.signature_invokes(signature.invokes),
                lowerer.source_trees.state_parameters(signature.parameters),
                signature.name.as_str(),
            )?;
            for invocation in invocations {
                lowerer
                    .typed_trees
                    .push_state_signature_invoke(&mut typed_signature, invocation);
            }

            for contract in lowerer
                .source_trees
                .signature_contracts(signature.contracts)
            {
                let contract =
                    crate::contracts::proof_facts::lower_signature_contract(lowerer, contract)?;
                lowerer
                    .typed_trees
                    .push_state_signature_contract(&mut typed_signature, contract);
            }

            crate::contracts::parameter_domains::push_domain_membership_contracts(
                lowerer,
                domain_constrained_parameters,
                |typed_trees, contract| {
                    typed_trees.push_state_signature_contract(&mut typed_signature, contract)
                },
            );

            Ok(typed_signature)
        }
    }
    pub(crate) mod evidence {
        use crate::lowerer::Lowerer;
        use crate::lowerer::name::lower_name;
        use diagnostics::Diagnostic;

        pub(crate) fn lower_conformance_bounds<'source>(
            lowerer: &mut Lowerer,
            bounds: impl IntoIterator<
                Item = &'source crate::source_resolved::machine::GenericConformanceBound,
            >,
        ) -> Result<Vec<crate::source_state::machine::GenericConformanceBound>, Diagnostic>
        {
            bounds
                .into_iter()
                .map(|bound| {
                    let arguments = crate::types::type_reference::lower_trait_arguments(
                        lowerer,
                        bound.trait_symbol,
                        bound.arguments,
                    )?;
                    Ok(crate::source_state::machine::GenericConformanceBound {
                        binder: bound.binder,
                        binder_name: lower_name(&bound.binder_name),
                        trait_symbol: bound.trait_symbol,
                        trait_name: lower_name(&bound.trait_name),
                        lifetime_arguments: bound
                            .lifetime_arguments
                            .iter()
                            .map(lower_name)
                            .collect(),
                        arguments,
                    })
                })
                .collect()
        }
    }
    pub(crate) mod lexical_context {
        use crate::declaration_selection::AuthoredDeclarationSelectionExposure as SelectionExposure;
        use crate::source_resolved as resolved;
        use crate::source_state as typed;
        use diagnostics::Diagnostic;
        use symbols::{SymbolHandle, SymbolKind};

        fn enclosing_declarations<'program>(
            program: &'program resolved::SymbolResolvedTrees,
            machine: &resolved::machine::Machine,
        ) -> impl Iterator<Item = &'program resolved::machine::Machine> {
            let mut owners = Vec::new();
            let mut parent = machine.lexical_parent;
            while parent.is_valid() {
                let owner = program.machines.get(parent);
                owners.push(owner);
                parent = owner.lexical_parent;
            }
            owners.into_iter().rev()
        }

        pub(crate) fn enclosing_parameters<'program>(
            program: &'program resolved::SymbolResolvedTrees,
            machine: &resolved::machine::Machine,
        ) -> Vec<&'program resolved::data::TypeParameter> {
            enclosing_declarations(program, machine)
                .flat_map(|owner| program.machine_type_parameters(owner))
                .collect()
        }

        pub(crate) fn enclosing_bounds<'program>(
            program: &'program resolved::SymbolResolvedTrees,
            machine: &resolved::machine::Machine,
        ) -> impl Iterator<Item = &'program resolved::machine::GenericConformanceBound> {
            enclosing_declarations(program, machine).flat_map(|owner| &owner.conformance_bounds)
        }

        pub(crate) fn call_arguments(
            program: Option<&resolved::SymbolResolvedTrees>,
            target: &mut typed::TypedTrees,
            exposure: Option<SelectionExposure>,
            callee: SymbolHandle,
            authored: &[resolved::expression::StaticMachineArgument],
            occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
        ) -> Result<Box<[typed::expression::StaticMachineArgument]>, Diagnostic> {
            let mut arguments = captured_arguments(program, callee);
            for argument in authored {
                arguments.push(
                    crate::expressions::expression::lower_static_machine_argument_with_occurrences(
                        program,
                        target,
                        exposure,
                        argument,
                        occurrences,
                    )?,
                );
            }
            Ok(arguments.into_boxed_slice())
        }

        pub(crate) fn captured_arguments(
            program: Option<&resolved::SymbolResolvedTrees>,
            callee: SymbolHandle,
        ) -> Vec<typed::expression::StaticMachineArgument> {
            let Some(program) = program.filter(|_| callee.is_valid()) else {
                return Vec::new();
            };
            let owner = match program.symbols.get(callee).kind {
                SymbolKind::Machine => callee,
                SymbolKind::State => program.symbols.get(callee).parent,
                _ => return Vec::new(),
            };
            if !owner.is_valid() {
                return Vec::new();
            }
            let enclosing = program.symbols.get(owner).parent;
            if !enclosing.is_valid() || program.symbols.get(enclosing).kind != SymbolKind::Machine {
                return Vec::new();
            }
            let machine = program.machine(owner);
            machine.map_or_else(Vec::new, |machine| {
                enclosing_parameters(program, machine)
                    .into_iter()
                    .map(|parameter| typed::expression::StaticMachineArgument {
                        symbol: parameter.symbol,
                        path: vec![crate::lowerer::name::lower_name(&parameter.name)]
                            .into_boxed_slice(),
                        ..Default::default()
                    })
                    .chain(enclosing_bounds(program, machine).map(|bound| {
                        typed::expression::StaticMachineArgument {
                            symbol: bound.binder,
                            path: vec![crate::lowerer::name::lower_name(&bound.binder_name)]
                                .into_boxed_slice(),
                            ..Default::default()
                        }
                    }))
                    .collect()
            })
        }
    }
    pub(crate) mod parameters {
        use crate::lowerer::Lowerer;
        use crate::source_resolved as resolved;
        use crate::source_state as typed;
        use crate::types::type_reference::lower_type_reference_into_table;
        use diagnostics::Diagnostic;

        pub(crate) fn lower_state_parameter(
            lowerer: &mut Lowerer,
            parameter: &resolved::signature::StateParameter,
        ) -> Result<typed::signature::StateParameter, Diagnostic> {
            let type_reference =
                lower_type_reference_into_table(lowerer, &parameter.type_reference)?;
            crate::types::type_reference::domain_constraints::normalize_domain_constraints_for_type(
                lowerer.source_trees,
                &mut lowerer.typed_trees,
                type_reference,
            )?;
            Ok(state_parameter(parameter, type_reference))
        }

        pub(crate) fn state_parameter(
            parameter: &resolved::signature::StateParameter,
            type_reference: typed::types::TypeReferenceHandle,
        ) -> typed::signature::StateParameter {
            typed::signature::StateParameter {
                symbol: parameter.symbol,
                name: crate::lowerer::name::lower_name(&parameter.name),
                type_reference,
                is_const: parameter.is_const,
                is_mutable: parameter.is_mutable,
                relevance: parameter.relevance,
            }
        }
    }
    pub(crate) mod type_parameters {
        use crate::lowerer::Lowerer;
        use crate::signatures::callable_signature::lower_state_signature;
        use crate::source_resolved as resolved;
        use crate::source_state as typed;
        use crate::types::type_reference::lower_type_reference_into_table;
        use diagnostics::Diagnostic;

        pub(crate) fn lower_type_parameters(
            lowerer: &mut Lowerer,
            parameters: arena::HandleSpan<resolved::data::TypeParameter>,
        ) -> Result<arena::HandleSpan<typed::data::TypeParameter>, Diagnostic> {
            let parameters = lowerer
                .source_trees
                .data_type_parameters(parameters)
                .iter()
                .map(|parameter| lower_type_parameter(lowerer, parameter))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(lowerer
                .typed_trees
                .data_type_parameters
                .insert_many(parameters))
        }

        pub(crate) fn lower_type_parameter(
            lowerer: &mut Lowerer,
            parameter: &resolved::data::TypeParameter,
        ) -> Result<typed::data::TypeParameter, Diagnostic> {
            Ok(typed::data::TypeParameter {
                symbol: parameter.symbol,
                name: crate::lowerer::name::lower_name(&parameter.name),
                kind: lower_type_parameter_kind(lowerer, &parameter.kind)?,
                bounds: typed::data::DataProperties {
                    multiplicity: parameter.bounds.multiplicity,
                },
            })
        }

        pub(crate) fn lower_type_parameter_kind(
            lowerer: &mut Lowerer,
            kind: &resolved::data::TypeParameterKind,
        ) -> Result<typed::data::TypeParameterKind, Diagnostic> {
            match kind {
                resolved::data::TypeParameterKind::Type
                | resolved::data::TypeParameterKind::SomeType => {
                    Ok(typed::data::TypeParameterKind::Type)
                }
                resolved::data::TypeParameterKind::Implementation => {
                    Ok(typed::data::TypeParameterKind::Implementation)
                }
                resolved::data::TypeParameterKind::Const { type_reference } => {
                    Ok(typed::data::TypeParameterKind::Const {
                        type_reference: lower_type_reference_into_table(lowerer, type_reference)?,
                    })
                }
                resolved::data::TypeParameterKind::Value { type_reference } => {
                    Ok(typed::data::TypeParameterKind::Value {
                        type_reference: lower_type_reference_into_table(lowerer, type_reference)?,
                    })
                }
                resolved::data::TypeParameterKind::Proof { contract } => {
                    Ok(typed::data::TypeParameterKind::Proof {
                        contract: lower_state_signature(lowerer, contract)?,
                    })
                }
                resolved::data::TypeParameterKind::Machine { contract } => {
                    let contract = match contract {
                        resolved::data::MachineParameterContract::Inferred => {
                            return Err(Diagnostic::error(
                                "an inferred callable parameter reached typed lowering without an exact originating type",
                            ));
                        }
                        resolved::data::MachineParameterContract::RequirementIdentity => {
                            typed::data::MachineParameterContract::RequirementIdentity
                        }
                        resolved::data::MachineParameterContract::Structural(signature) => {
                            typed::data::MachineParameterContract::Structural(
                                lower_state_signature(lowerer, signature)?,
                            )
                        }
                        resolved::data::MachineParameterContract::AuthoredNominal { .. } => {
                            return Err(Diagnostic::error(
                                "an unresolved nominal machine-parameter requirement reached typed lowering",
                            ));
                        }
                        resolved::data::MachineParameterContract::Nominal {
                            trait_definition,
                            requirement,
                            authored_path,
                            trait_arguments,
                        } => {
                            let [trait_path @ .., requirement_name] = authored_path.as_slice()
                            else {
                                return Err(Diagnostic::error(
                                    "a nominal machine-parameter requirement lost its authored `Trait::requirement` path before typed lowering",
                                ));
                            };
                            if trait_path.is_empty() {
                                return Err(Diagnostic::error(
                                    "a nominal machine-parameter requirement lost its authored trait path before typed lowering",
                                ));
                            }
                            crate::types::type_reference::retain_path_selection(
                        &mut lowerer.typed_trees,
                        trait_path,
                        *trait_definition,
                        lowerer.type_reference_exposure,
                        crate::declaration_selection::AuthoredDeclarationSelectionKind::TypeReference,
                        "nominal machine-parameter trait requirement",
                    )?;
                            crate::types::type_reference::retain_static_path_selection(
                                &mut lowerer.typed_trees,
                                std::slice::from_ref(requirement_name),
                                *requirement,
                                lowerer.type_reference_exposure,
                                "nominal machine-parameter requirement",
                            )?;
                            let lowered_arguments =
                                crate::types::type_reference::lower_trait_arguments(
                                    lowerer,
                                    *trait_definition,
                                    *trait_arguments,
                                )?;
                            typed::data::MachineParameterContract::Nominal {
                                receiving_trait: *trait_definition,
                                receiving_arguments: lowered_arguments.clone(),
                                trait_definition: *trait_definition,
                                requirement: *requirement,
                                trait_arguments: lowered_arguments,
                                instantiated: None,
                            }
                        }
                    };
                    Ok(typed::data::TypeParameterKind::Machine { contract })
                }
                resolved::data::TypeParameterKind::Proposition { contract } => {
                    // The kernel reads every relation family as a family of
                    // types at the lowest universe, so its written result
                    // must select the foundation Type declaration.
                    let resolved::types::TypeReference::Named { symbol, .. } = &contract.result
                    else {
                        return Err(Diagnostic::error(format!(
                            "relation family `{}` must end in the foundation type `Type`, with its universe level elided",
                            contract.name.as_str()
                        )));
                    };
                    if lowerer
                        .source_trees
                        .symbols
                        .fixed_core_declaration_for_symbol(*symbol)
                        != Some(symbols::FixedCoreDeclaration::Type)
                    {
                        return Err(Diagnostic::error(format!(
                            "relation family `{}` must end in the foundation type `Type`, a family of types",
                            contract.name.as_str()
                        )));
                    }
                    let mut parameters = arena::HandleSpan::empty();
                    for parameter in lowerer.source_trees.state_parameters(contract.parameters) {
                        let parameter = crate::signatures::parameters::lower_state_parameter(
                            lowerer, parameter,
                        )?;
                        lowerer
                            .typed_trees
                            .state_parameters
                            .append_to_span(&mut parameters, parameter);
                    }
                    Ok(typed::data::TypeParameterKind::Proposition {
                        contract: typed::data::PropositionParameterSignature {
                            name: crate::lowerer::name::lower_name(&contract.name),
                            parameters,
                        },
                    })
                }
            }
        }
    }
}
