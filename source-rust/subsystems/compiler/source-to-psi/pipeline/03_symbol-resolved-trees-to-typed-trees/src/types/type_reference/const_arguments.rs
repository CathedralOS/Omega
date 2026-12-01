pub(crate) mod closed_applications {
    use crate::source_state::TypedTrees;
    use crate::source_state::data::TypeParameterKind;
    use crate::source_state::deferred_refusals::DeferredRequest;
    use crate::source_state::name::Identifier;
    use crate::source_state::types::TypeReferenceNode;
    use application_identity::const_value::CanonicalConstValue;
    use application_identity::const_value::DecodedCanonicalConstValue;
    use diagnostics::Diagnostic;

    use crate::source_state::types::TypeReferenceHandle;
    use symbols::SymbolHandle;

    #[cfg(test)]
    pub(crate) fn normalize(
        source: &crate::source_resolved::SymbolResolvedTrees,
        program: &mut TypedTrees,
        frontier: usize,
    ) -> Result<(), Diagnostic> {
        let mut owners = None;
        let cohort = crate::lowerer::TypingCohort::with_type_references(frontier);
        normalize_in_cohort(source, program, &cohort, &mut owners)
    }

    pub(crate) fn normalize_in_cohort(
        source: &crate::source_resolved::SymbolResolvedTrees,
        program: &mut TypedTrees,
        cohort: &crate::lowerer::TypingCohort<'_>,
        owners: &mut Option<crate::expressions::operand_owners::CohortOperandOwners>,
    ) -> Result<(), Diagnostic> {
        let frontier = cohort.typed_type_references;
        // A shared argument may appear in several receiving applications.
        // Check each carrier while the selected declaration and any typed
        // literal still exist, then publish the canonical keys together.
        let mut applications = program
            .type_reference_table
            .type_reference_rows_from(frontier)
            .filter_map(|(reference, node)| {
                let TypeReferenceNode::Generic {
                    base_symbol,
                    arguments,
                    ..
                } = node
                else {
                    return None;
                };
                Some((
                    *base_symbol,
                    program
                        .type_reference_table
                        .type_reference_handles(*arguments)
                        .to_vec(),
                    program
                        .type_reference_table
                        .operand_lifetime_owner(reference),
                ))
            })
            .collect::<Vec<_>>();
        // A qualifier applies the selected domain's own telescope. Resolve it with
        // the same carrier and source visibility that establish its semantic identity.
        let constrained_sites = program
            .type_reference_table
            .type_reference_rows_from(frontier)
            .filter_map(|(site, node)| match node {
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => Some((site, *base_type, *constraints)),
                _ => None,
            })
            .collect::<Vec<_>>();
        for (site, carrier, constraints) in constrained_sites {
            let domain_constraints: Vec<_> = program
                .type_reference_table
                .constraints(constraints)
                .iter()
                .filter_map(|constraint| match constraint {
                    crate::source_state::types::TypeConstraintNode::Domain(domain) => {
                        Some(domain.clone())
                    }
                    _ => None,
                })
                .collect();
            for domain in domain_constraints {
                if !domain.arguments.iter().any(|argument| {
                    match program.type_reference_table.type_reference(*argument) {
                        TypeReferenceNode::ConstExpression(_) => true,
                        TypeReferenceNode::Named { symbol, .. } => {
                            program.const_declaration_by_symbol(*symbol).is_some()
                        }
                        _ => false,
                    }
                }) {
                    continue;
                }
                let reference = domain
                    .source_selection
                    .map(|selection| selection.source_span)
                    .filter(|span| span.span.start != span.span.end);
                let candidates =
                    crate::types::type_reference::domain_constraints::select_domain_candidates(
                        source,
                        program,
                        carrier,
                        domain.name.as_str(),
                        reference,
                        domain.symbol,
                        &domain.arguments,
                    );
                if let [selected] = candidates.as_slice() {
                    let mut arguments = Vec::new();
                    if let Some(implicit) = crate::source_state::domain::extract_carrier_argument(
                        program, selected, carrier,
                    )? {
                        arguments.push(implicit);
                    }
                    arguments.extend_from_slice(&domain.arguments);
                    applications.push((
                        selected.symbol,
                        arguments,
                        program.type_reference_table.operand_lifetime_owner(site),
                    ));
                }
            }
        }
        for service in program.service_reaches.definitions() {
            let Some(application) = &service.application else {
                continue;
            };
            let scope = application.arguments.scope(program).ok_or_else(|| {
                Diagnostic::error("an applied service lost the receiver of its static arguments")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::BoundaryServiceInvalid)
            })?;
            let args: Vec<_> = program
                .trait_type_parameters(scope.declaration)
                .iter()
                .map(|binder| scope.parameter_argument(program, binder.symbol))
                .collect();
            if frontier == 0
                || args
                    .iter()
                    .any(|argument| argument.arena_index() as usize > frontier)
            {
                applications.push((scope.declaration.symbol, args, scope.argument_owner));
            }
        }
        applications.extend(program.conformances().iter().skip(cohort.conformances).map(
            |declaration| {
                (
                    declaration.trait_symbol,
                    program
                        .type_reference_table
                        .type_reference_handles(declaration.arguments)
                        .to_vec(),
                    declaration.symbol,
                )
            },
        ));
        for machine in program.machines().iter().skip(cohort.typed_machines) {
            applications.extend(
                program
                    .machine_trait_conformances(machine)
                    .iter()
                    .map(|edge| {
                        (
                            edge.symbol,
                            program
                                .type_reference_table
                                .type_reference_handles(edge.arguments)
                                .to_vec(),
                            machine.symbol,
                        )
                    }),
            );
        }
        for declaration in program.traits().iter().skip(cohort.traits) {
            applications.extend(
                program
                    .trait_requirements(declaration)
                    .iter()
                    .map(|parent| {
                        (
                            parent.symbol,
                            program
                                .type_reference_table
                                .type_reference_handles(parent.arguments)
                                .to_vec(),
                            declaration.symbol,
                        )
                    }),
            );
            if let Some(base) = &declaration.refines {
                applications.push((
                    base.symbol,
                    program
                        .type_reference_table
                        .type_reference_handles(base.arguments)
                        .to_vec(),
                    declaration.symbol,
                ));
            }
        }
        let bounds = program
            .machines()
            .iter()
            .skip(cohort.typed_machines)
            .map(|item| (item.symbol, &item.conformance_bounds))
            .chain(
                program
                    .traits()
                    .iter()
                    .skip(cohort.traits)
                    .map(|item| (item.symbol, &item.conformance_bounds)),
            )
            .chain(
                program
                    .data_definitions()
                    .iter()
                    .skip(cohort.data_definitions)
                    .map(|item| (item.symbol, &item.conformance_bounds)),
            )
            .chain(
                program
                    .type_aliases()
                    .iter()
                    .skip(cohort.type_aliases)
                    .map(|item| (item.symbol, &item.conformance_bounds)),
            );
        for (owner, bounds) in bounds {
            applications.extend(bounds.iter().map(|bound| {
                let owner = if bound.binder.is_valid() {
                    program.symbols.get(bound.binder).parent
                } else {
                    owner
                };
                (bound.trait_symbol, bound.arguments.clone(), owner)
            }));
        }
        for (argument, spelling) in
            replacements_in_cohort(program, cohort, frontier, owners, applications)?
        {
            program
                .type_reference_table
                .substitute_node(argument, canonical_argument(spelling));
        }
        Ok(())
    }

    fn canonical_argument(spelling: String) -> TypeReferenceNode {
        TypeReferenceNode::Named {
            symbol: SymbolHandle::invalid(),
            name: Identifier::generated(spelling),
        }
    }

    /// A cast or membership fact learns its receiving telescope when it
    /// selects its domain. Normalize that occurrence with the same carrier
    /// judgment as a type annotation, preserving the source of each index.
    pub(crate) fn selected_domain_application(
        program: &mut TypedTrees,
        declaration: SymbolHandle,
        carrier: TypeReferenceHandle,
        supplied: arena::HandleSpan<TypeReferenceHandle>,
    ) -> Result<
        (
            semantic_vocabulary::SemanticDomainId,
            arena::HandleSpan<TypeReferenceHandle>,
        ),
        Diagnostic,
    > {
        let mut indices = program
            .type_reference_table
            .type_reference_handles(supplied)
            .to_vec();
        let mut normalized = supplied;
        if indices.iter().any(|index| needs_admission(program, *index)) {
            let domain = program
                .domain_definition(declaration)
                .ok_or_else(|| {
                    Diagnostic::error("domain application lost its declaration")
                        .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                })?
                .clone();
            let mut complete = Vec::new();
            if let Some(implicit) =
                crate::source_state::domain::extract_carrier_argument(program, &domain, carrier)?
            {
                complete.push(implicit);
            }
            complete.extend_from_slice(&indices);
            let values = replacements_in_cohort(
                program,
                &crate::lowerer::TypingCohort::default(),
                0,
                &mut None,
                [(declaration, complete, SymbolHandle::invalid())],
            )?;
            if !values.is_empty() {
                for index in &mut indices {
                    if let Some((_, spelling)) =
                        values.iter().find(|(argument, _)| argument == index)
                    {
                        let fresh = program.type_reference_table.fresh_occurrence(*index);
                        program
                            .type_reference_table
                            .substitute_node(fresh, canonical_argument(spelling.clone()));
                        *index = fresh;
                    }
                }
                normalized = program
                    .type_reference_table
                    .insert_type_reference_handles(indices.iter().copied());
            }
        }
        let id = program.retain_domain_application(declaration, carrier, &indices)?;
        Ok((id, normalized))
    }

    fn replacements_in_cohort(
        program: &mut TypedTrees,
        cohort: &crate::lowerer::TypingCohort<'_>,
        frontier: usize,
        owners: &mut Option<crate::expressions::operand_owners::CohortOperandOwners>,
        applications: impl IntoIterator<Item = (SymbolHandle, Vec<TypeReferenceHandle>, SymbolHandle)>,
    ) -> Result<Vec<(TypeReferenceHandle, String)>, Diagnostic> {
        let mut replacements = Vec::new();
        for (declaration, arguments, owner) in applications {
            if let Some(sort) = program.symbols.universe_sort_for_symbol(declaration) {
                // `core::Type<u>` and `core::Strict<u>` apply one universe
                // level, which is not a constant argument: it has no
                // carrier and no value to admit. Typing owns the arity;
                // the level grammar and its constraints belong to sort
                // formation in the proof kernel.
                if arguments.len() != 1 {
                    return Err(Diagnostic::error(format!(
                        "`{}` takes exactly one universe level, found {} arguments",
                        sort.name(),
                        arguments.len()
                    ))
                    .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidSortUniverseArity));
                }
                continue;
            }
            let has_closed_demand = arguments.iter().any(|argument| {
                argument.arena_index() as usize > frontier && needs_admission(program, *argument)
            });
            let Some(parameters) = parameter_declarations(program, declaration)
                .filter(|parameters| parameters.len() == arguments.len())
            else {
                if has_closed_demand {
                    let demanded = arguments
                        .iter()
                        .copied()
                        .filter(|argument| {
                            argument.arena_index() as usize > frontier
                                && needs_admission(program, *argument)
                        })
                        .collect::<Vec<_>>();
                    defer_to_holders(
                        program,
                        cohort,
                        owners,
                        owner,
                        &demanded,
                        DeferredRequest::ConstArgumentAdmission,
                        crate::unavailable_judgment("closed const argument declaration custody"),
                    )?;
                }
                continue;
            };
            // This is retained supplying scope, not const admission. It
            // also belongs to ordinary type arguments with no judgment.
            for argument in &arguments {
                if argument.arena_index() as usize > frontier
                    && owner.is_valid()
                    && !program
                        .type_reference_table
                        .operand_lifetime_owner(*argument)
                        .is_valid()
                {
                    program
                        .type_reference_table
                        .retain_operand_lifetime_owner(*argument, owner)
                        .map_err(|reason| {
                            Diagnostic::error(reason).with_refusal_kind(
                                diagnostics::TypingRefusalKind::TypingStateDefect,
                            )
                        })?;
                }
            }
            for (parameter, argument) in parameters.iter().zip(arguments.iter().copied()) {
                if argument.arena_index() as usize <= frontier {
                    continue;
                }
                match const_argument(
                    program,
                    declaration,
                    parameter,
                    argument,
                    &parameters,
                    &arguments,
                )? {
                    ConstArgument::Canonical(spelling) => {
                        replacements.push((argument, spelling));
                    }
                    ConstArgument::Unchanged => {}
                    ConstArgument::RequiresTyping => defer_to_holders(
                        program,
                        cohort,
                        owners,
                        owner,
                        &[argument],
                        DeferredRequest::ConstArgumentAdmission,
                        Diagnostic::error(
                            "no product route yet: a record or case const argument is \
                             not typed against its declared data type",
                        )
                        .with_refusal_kind(diagnostics::TypingRefusalKind::NoProductRoute),
                    )?,
                }
            }
        }
        Ok(replacements)
    }

    enum ConstArgument {
        Canonical(String),
        Unchanged,
        RequiresTyping,
    }

    fn const_argument(
        program: &TypedTrees,
        declaration: SymbolHandle,
        parameter: &crate::source_state::data::TypeParameter,
        argument: TypeReferenceHandle,
        parameters: &[crate::source_state::data::TypeParameter],
        arguments: &[TypeReferenceHandle],
    ) -> Result<ConstArgument, Diagnostic> {
        // Value binders also admit static arguments of their declared carrier.
        let (TypeParameterKind::Const { type_reference }
        | TypeParameterKind::Value { type_reference }) = parameter.kind
        else {
            return Ok(ConstArgument::Unchanged);
        };
        if let Some(spelling) = named_argument_in_carrier(
            program,
            declaration,
            parameter,
            argument,
            type_reference,
            parameters,
            arguments,
        )? {
            return Ok(ConstArgument::Canonical(spelling));
        }
        let closed = needs_admission(program, argument);
        match program.type_reference_table.type_reference(argument) {
            TypeReferenceNode::ConstExpression(_) if closed => {}
            TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => {}
            _ if closed => return Ok(ConstArgument::RequiresTyping),
            _ => return Ok(ConstArgument::Unchanged),
        }
        if let Some(carrier) = builtin_carrier(program, type_reference, parameters, arguments)
            && let Some(spelling) =
                argument_in_carrier(program, declaration, parameter, argument, carrier)?
        {
            return Ok(ConstArgument::Canonical(spelling));
        }
        Ok(ConstArgument::Unchanged)
    }

    /// Read index identities under this declaration's binders. The authored
    /// occurrences retain their own admission and any deferred obligations.
    pub(crate) fn canonical_domain_indices<'a>(
        program: &mut TypedTrees,
        declaration: SymbolHandle,
        carrier: TypeReferenceHandle,
        mut indices: std::borrow::Cow<'a, [TypeReferenceHandle]>,
    ) -> Result<std::borrow::Cow<'a, [TypeReferenceHandle]>, Diagnostic> {
        if !indices.iter().any(|index| needs_admission(program, *index)) {
            return Ok(indices);
        }
        let domain = program
            .domain_definition(declaration)
            .ok_or_else(|| {
                Diagnostic::error("domain application lost its declaration")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
            })?
            .clone();
        let implicit =
            crate::source_state::domain::extract_carrier_argument(program, &domain, carrier)?;
        let parameters = program.domain_type_parameters(&domain).to_vec();
        let arguments: Vec<_> = implicit
            .into_iter()
            .chain(indices.iter().copied())
            .collect();
        if parameters.len() != arguments.len() {
            return Ok(indices);
        }
        let first = usize::from(implicit.is_some());
        for (position, &index) in arguments[first..].iter().enumerate() {
            if let ConstArgument::Canonical(spelling) = const_argument(
                program,
                declaration,
                &parameters[first + position],
                index,
                &parameters,
                &arguments,
            )? {
                let fresh = program.type_reference_table.fresh_occurrence(index);
                program
                    .type_reference_table
                    .substitute_node(fresh, canonical_argument(spelling));
                indices.to_mut()[position] = fresh;
            }
        }
        Ok(indices)
    }

    /// An alias can erase an argument. Keep its static-value judgment even
    /// when no consumer of the expansion will ever read the argument again.
    pub(crate) fn alias_const_argument_request(
        program: &TypedTrees,
        declaration: SymbolHandle,
        parameter: &crate::source_state::data::TypeParameter,
        argument: TypeReferenceHandle,
        parameters: &[crate::source_state::data::TypeParameter],
        arguments: &[TypeReferenceHandle],
    ) -> Result<Option<DeferredRequest>, Diagnostic> {
        if let ConstArgument::Canonical(_) = const_argument(
            program,
            declaration,
            parameter,
            argument,
            parameters,
            arguments,
        )? {
            return Ok(None);
        }
        match program.type_reference_table.type_reference(argument) {
            TypeReferenceNode::Named { symbol, .. }
                if program
                    .data_type_parameter_by_symbol(*symbol)
                    .is_some_and(|binder| {
                        matches!(binder.kind, TypeParameterKind::Const { .. })
                    }) =>
            {
                Ok(None)
            }
            TypeReferenceNode::Named { symbol, .. }
                if program.const_declaration_by_symbol(*symbol).is_some() =>
            {
                Ok(Some(DeferredRequest::ConstArgumentAdmission))
            }
            TypeReferenceNode::ConstExpression(_)
                if needs_admission(program, argument)
                    && let TypeParameterKind::Const { type_reference } = parameter.kind
                    && builtin_carrier(program, type_reference, parameters, arguments)
                        .is_some() =>
            {
                // Source preparation checks the call in its receiving carrier and replaces
                // this exact expression with the resulting value. Other restrictions on
                // the declaration remain independent of that evaluation.
                Ok(Some(DeferredRequest::TypeExpressionEvaluation))
            }
            TypeReferenceNode::ConstExpression(_) => {
                Ok(Some(DeferredRequest::ConstArgumentAdmission))
            }
            _ => Err(Diagnostic::error(format!(
                "const parameter `{}` of type alias `{}` requires a static value",
                parameter.name,
                program.symbols.name(declaration),
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidConstArgument)),
        }
    }

    /// A selected constant already has a declared carrier. Compare it
    /// against the complete receiving application before its name is
    /// replaced by an index key. This types the argument; its declaration's
    /// constructor and predicates remain the ordinary checker's work.
    fn named_argument_in_carrier(
        program: &TypedTrees,
        owner: symbols::SymbolHandle,
        parameter: &crate::source_state::data::TypeParameter,
        argument: crate::source_state::types::TypeReferenceHandle,
        carrier: crate::source_state::types::TypeReferenceHandle,
        parameters: &[crate::source_state::data::TypeParameter],
        arguments: &[crate::source_state::types::TypeReferenceHandle],
    ) -> Result<Option<String>, Diagnostic> {
        let TypeReferenceNode::Named { symbol, name } =
            program.type_reference_table.type_reference(argument)
        else {
            return Ok(None);
        };
        let origins = program
            .type_reference_table
            .constant_origins(argument)
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
            })?;
        let symbol = if symbol.is_valid() {
            *symbol
        } else {
            if CanonicalConstValue::from_atom(name.as_str()).is_none() {
                return Ok(None);
            }
            let Some(origin) = origins.first() else {
                return Ok(None);
            };
            if origins
                .iter()
                .any(|other| other.declaration != origin.declaration)
            {
                return Err(Diagnostic::error(
                    "canonical const argument has ambiguous declaration custody",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidConstArgument));
            }
            origin.declaration
        };
        let declaration = program.const_declaration_by_symbol(symbol);
        let forwarded = program.data_type_parameter_by_symbol(symbol);
        let declared_type = if let Some(declaration) = declaration {
            declaration.declared_type
        } else if let Some(
            TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference },
        ) = forwarded.map(|binder| &binder.kind)
        {
            *type_reference
        } else {
            return Ok(None);
        };
        let refuse = |reason: &str| {
            Diagnostic::error(format!(
                "const argument for `{}` of `{}` is invalid: {reason}",
                parameter.name.as_str(),
                program.symbols.name(owner),
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidConstArgument)
            .with_source_span(
                origins
                    .iter()
                    .find(|origin| origin.declaration == symbol)
                    .map(|origin| origin.reference)
                    .or_else(|| program.symbols.symbol_source_span(symbol))
                    .unwrap_or_default(),
            )
        };
        if !program
            .type_reference_table
            .contains_type_reference(carrier)
            || !program
                .type_reference_table
                .contains_type_reference(declared_type)
        {
            return Err(refuse(
                "the selected constant or receiving carrier is stale",
            ));
        }
        let substitutions = parameters
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| (parameter.symbol, *argument))
            .collect::<Vec<_>>();
        let expected = program.type_identity_with_simultaneous_substitutions(
            crate::source_state::type_identity::TypeIdentityRequest {
                substitutions: &substitutions,
                ..crate::source_state::type_identity::TypeIdentityRequest::ordinary(carrier)
            },
        );
        if expected != program.normalized_type_identity(declared_type) {
            return Err(refuse(
                "the argument's declared carrier differs from its receiving parameter",
            ));
        }
        // A pending initializer still has a declared type. Compare that type
        // before deferring the value to the checked evaluator.
        if declaration.is_none_or(|declaration| declaration.evaluated_value.is_none()) {
            return Ok(None);
        }
        let value = crate::source_state::canonical_const_declaration_value(program, symbol)
            .ok_or_else(|| refuse("the selected constant has no canonical static value"))?;
        if let Some(retained) = CanonicalConstValue::from_atom(name.as_str())
            && retained.encoding != value.encoding
        {
            return Err(refuse(
                "the represented value differs from its selected declaration",
            ));
        }
        match value.decode_encoding() {
            Some(
                DecodedCanonicalConstValue::Integer { .. } | DecodedCanonicalConstValue::Boolean(_),
            ) => {
                let Some(carrier) = builtin_carrier(program, carrier, parameters, arguments) else {
                    return Ok(None);
                };
                let primitive = match carrier {
                    Carrier::Integer(landed) => {
                        crate::source_state::types::PrimitiveType::from_landed_integer(landed)
                    }
                    Carrier::Boolean => crate::source_state::types::PrimitiveType::Bool,
                };
                let checked = program
                    .prepare_callable_scalar_argument(
                        primitive,
                        &crate::source_state::expression::StaticMachineArgument {
                            symbol,
                            ..Default::default()
                        },
                    )
                    .map_err(refuse)?;
                match checked {
                    crate::source_state::expression::ExpressionNode::Integer(value) => value
                        .value_bignum()
                        .map(|value| Some(value.to_string()))
                        .ok_or_else(|| refuse("the scalar value is not an integer")),
                    crate::source_state::expression::ExpressionNode::Boolean(value) => {
                        Ok(Some(value.to_string()))
                    }
                    _ => Err(refuse(
                        "the selected constant has no scalar materialization",
                    )),
                }
            }
            Some(
                DecodedCanonicalConstValue::Record { .. }
                | DecodedCanonicalConstValue::Variant { .. }
                | DecodedCanonicalConstValue::Array { .. },
            ) => Ok(Some(value.atom())),
            _ => Err(refuse(
                "the selected constant is not a canonical index value",
            )),
        }
    }

    /// Records a const argument typing does not admit on the
    /// declarations that hold it. This pass sees the program with every
    /// bundled library, so an application in a declaration nobody demands
    /// must not stop the program: the argument stays as written, and its
    /// declaration is refused where a reader demands it. The holders are
    /// the retained owners of the application and the argument and every
    /// declaration the argument is written in; an argument no declaration holds has no
    /// reader to raise it and refuses here with `unheld`.
    pub(crate) fn defer_to_holders(
        program: &mut TypedTrees,
        cohort: &crate::lowerer::TypingCohort<'_>,
        owners: &mut Option<crate::expressions::operand_owners::CohortOperandOwners>,
        owner: symbols::SymbolHandle,
        arguments: &[crate::source_state::types::TypeReferenceHandle],
        request: DeferredRequest,
        unheld: Diagnostic,
    ) -> Result<(), Diagnostic> {
        let owners = owners.get_or_insert_with(|| {
            crate::expressions::operand_owners::CohortOperandOwners::collect(program, cohort)
        });
        let mut holders = arguments
            .iter()
            .flat_map(|argument| {
                owners.type_owners(*argument).chain([program
                    .type_reference_table
                    .operand_lifetime_owner(*argument)])
            })
            .chain([owner])
            .filter(|holder| holder.is_valid())
            .collect::<Vec<_>>();
        holders.sort_unstable_by_key(|holder| (holder.arena_index(), holder.generation()));
        holders.dedup();
        let source_span = arguments
            .iter()
            .find_map(
                |argument| match program.type_reference_table.type_reference(*argument) {
                    TypeReferenceNode::ConstExpression(expression) => {
                        program.expression_table.try_source_span(*expression)
                    }
                    _ => None,
                },
            )
            .unwrap_or_default();
        if holders.is_empty() {
            return Err(if source_span == source_text::SourceSpan::default() {
                unheld
            } else {
                unheld.with_source_span(source_span)
            });
        }
        for holder in holders {
            program.record_deferred_refusal(holder, request, source_span);
        }
        Ok(())
    }

    /// The builtin scalar a const parameter is declared in.
    enum Carrier {
        Integer(numeric_literals::LandedIntegerType),
        Boolean,
    }

    /// The builtin integer or `bool` that `carrier` names, directly or as
    /// the type this application supplies for a type parameter of the
    /// same header (`<T, const N: T>` applied at `<u8, 4>`).
    ///
    /// `None` for every other carrier. A carrier with a domain or an
    /// arithmetic policy asks whether the value is a member, which is a
    /// proof question, and an alias or data carrier asks for a structured
    /// value; neither is answered by reading a literal, so the argument
    /// stays as written.
    fn builtin_carrier(
        program: &TypedTrees,
        carrier: crate::source_state::types::TypeReferenceHandle,
        parameters: &[crate::source_state::data::TypeParameter],
        arguments: &[crate::source_state::types::TypeReferenceHandle],
    ) -> Option<Carrier> {
        use numeric_literals::LandedIntegerType as Landed;
        use symbols::BuiltinTypeAtom as Atom;
        let named = |reference| match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => Some(*symbol),
            _ => None,
        };
        let mut symbol = named(carrier)?;
        if let Some(supplied) = parameters.iter().position(|parameter| {
            parameter.symbol == symbol && matches!(parameter.kind, TypeParameterKind::Type)
        }) {
            symbol = named(arguments[supplied])?;
        }
        Some(match program.symbols.builtin_type_atom(symbol)? {
            Atom::Bool => Carrier::Boolean,
            Atom::Integer(carrier) => Carrier::Integer(Landed::Fixed(carrier)),
            _ => return None,
        })
    }

    /// Normalize the known value of a scalar const argument in its
    /// declared carrier. Leave calls and other unevaluated work for
    /// source evaluation. An anonymous integer lands here, while a
    /// typed operand keeps the exact carrier it already has.
    fn argument_in_carrier(
        program: &TypedTrees,
        declaration: symbols::SymbolHandle,
        parameter: &crate::source_state::data::TypeParameter,
        argument: crate::source_state::types::TypeReferenceHandle,
        carrier: Carrier,
    ) -> Result<Option<String>, Diagnostic> {
        use crate::source_state::expression::ExpressionNode;

        let refuse = |source_span, found: String| {
            let expected = match carrier {
                Carrier::Integer(landed) => landed.name(),
                Carrier::Boolean => "bool".to_owned(),
            };
            Diagnostic::error(format!(
                "const argument for `{}` of `{}` must be a `{expected}`, found {found}",
                parameter.name.as_str(),
                program.symbols.name(declaration),
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidConstArgument)
            .with_source_span(source_span)
        };
        let expression = match *program.type_reference_table.type_reference(argument) {
            TypeReferenceNode::ConstExpression(expression) => expression,
            _ => return Ok(None),
        };
        let refuse = |found| refuse(program.expression_table.source_span(expression), found);
        let literal = program.static_const_literal_from_type_reference(argument);
        match (
            literal.as_ref(),
            program.expression_table.expression(expression),
            &carrier,
        ) {
            (Some(literal), _, Carrier::Integer(landed)) => {
                if let Some(landing) = literal.landing() {
                    if landing.landed_type != *landed {
                        return Err(refuse(format!(
                            "a `{}` literal",
                            landing.landed_type.name()
                        )));
                    }
                    if landing.domain != numerics::arithmetic::ArithmeticDomain::Exact {
                        return Ok(None);
                    }
                }
                let argument = crate::source_state::expression::StaticMachineArgument {
                    const_literal: Some(literal.clone()),
                    ..Default::default()
                };
                match program.prepare_callable_scalar_argument(
                    crate::source_state::types::PrimitiveType::from_landed_integer(*landed),
                    &argument,
                ) {
                    Ok(ExpressionNode::Integer(value)) => Ok(Some(
                        value
                            .value_bignum()
                            .expect("admission retained the exact integer value")
                            .to_string(),
                    )),
                    _ => Err(refuse(format!(
                        "`{}`, which is outside that type",
                        literal.canonical_spelling().as_str()
                    ))),
                }
            }
            (None, ExpressionNode::Boolean(value), Carrier::Boolean) => Ok(Some(value.to_string())),
            (Some(_), _, Carrier::Boolean) => Err(refuse("an integer literal".to_owned())),
            (None, ExpressionNode::Boolean(_), Carrier::Integer(_)) => {
                Err(refuse("a Boolean literal".to_owned()))
            }
            // `Buffer<capacity()>`: the evaluator gives the call its
            // value, and that value is one of the type the machine
            // returns. generics.md, "Applications and specialization": "`const N:
            // u64` binds a static value of the declared carrier", and
            // "Transparent type aliases": "A computed const value
            // retains its declared carrier". A machine that returns
            // another builtin scalar computes no value of this carrier,
            // whatever the number is, so the argument is wrong as
            // written. A result of any other type is not judged here.
            (None, ExpressionNode::Call(call), _) => {
                let result = program
                    .machine_by_symbol(call.target_symbol)
                    .or_else(|| program.machine_holding_state(call.target_symbol))
                    .and_then(|machine| match program.machine_states(machine).as_array() {
                        Some([state]) => Some(state.return_type),
                        _ => None,
                    })
                    .filter(|result| result.is_valid())
                    .and_then(
                        |result| match program.type_reference_table.type_reference(result) {
                            TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => {
                                program.symbols.builtin_type_atom(*symbol)
                            }
                            _ => None,
                        },
                    );
                use symbols::BuiltinTypeAtom as Atom;
                match (result, &carrier) {
                    (Some(Atom::Bool), Carrier::Boolean) => Ok(None),
                    (Some(Atom::Integer(returned)), Carrier::Integer(landed))
                        if numeric_literals::LandedIntegerType::Fixed(returned) == *landed =>
                    {
                        Ok(None)
                    }
                    (Some(Atom::Bool), _) => Err(refuse("a call that returns a `bool`".into())),
                    (Some(Atom::Integer(returned)), _) => Err(refuse(format!(
                        "a call that returns a `{}`",
                        numeric_literals::LandedIntegerType::Fixed(returned).name()
                    ))),
                    _ => Ok(None),
                }
            }
            _ => Ok(None),
        }
    }

    fn parameter_declarations(
        program: &mut TypedTrees,
        declaration: symbols::SymbolHandle,
    ) -> Option<Vec<crate::source_state::data::TypeParameter>> {
        fn unique<T>(mut rows: impl Iterator<Item = T>) -> Option<T> {
            let row = rows.next()?;
            rows.next().is_none().then_some(row)
        }
        if !declaration.is_valid() {
            return None;
        }
        if program.symbols.integer_family(declaration).is_some() {
            if let Some(parameter) = program.integer_family_parameter(declaration) {
                return Some(vec![parameter]);
            }
            program
                .fixed_integer_reference(numerics::integer_carrier::FixedInteger::U64)
                .ok()?;
            return Some(vec![program.integer_family_parameter(declaration)?]);
        }
        match program.symbols.get(declaration).kind {
            symbols::SymbolKind::Domain => {
                let domain = program.domain_definition(declaration)?;
                Some(program.domain_type_parameters(domain).to_vec())
            }
            symbols::SymbolKind::Data => {
                let data = program.unique_data_definition_by_symbol(declaration)?;
                Some(program.data_type_parameters(data).to_vec())
            }
            symbols::SymbolKind::Trait => {
                let interface = unique(
                    program
                        .traits()
                        .iter()
                        .filter(|row| row.symbol == declaration),
                )?;
                Some(program.trait_type_parameters(interface).to_vec())
            }
            symbols::SymbolKind::Conformance => {
                let implementation = unique(
                    program
                        .conformances()
                        .iter()
                        .filter(|row| row.symbol == declaration),
                )?;
                Some(program.conformance_type_parameters(implementation).to_vec())
            }
            symbols::SymbolKind::TypeAlias => {
                let alias = unique(
                    program
                        .type_aliases()
                        .iter()
                        .filter(|row| row.symbol == declaration),
                )?;
                program
                    .tables
                    .data_type_parameters
                    .span(alias.type_parameters)
                    .map(|rows| rows.to_vec())
            }
            symbols::SymbolKind::Machine | symbols::SymbolKind::State => {
                let machine = program
                    .machine_by_symbol(declaration)
                    .or_else(|| program.machine_holding_state(declaration))?;
                Some(program.machine_callable_parameters(machine))
            }
            _ => None,
        }
    }

    fn needs_admission(
        program: &TypedTrees,
        argument: crate::source_state::types::TypeReferenceHandle,
    ) -> bool {
        match program.type_reference_table.type_reference(argument) {
            TypeReferenceNode::Named { symbol, .. } if symbol.is_valid() => {
                program.const_declaration_by_symbol(*symbol).is_some()
            }
            TypeReferenceNode::ConstExpression(expression) => {
                !program.pending_const_range_endpoints.contains(expression)
                    && crate::source_state::domain::index_argument_is_closed(program, argument)
            }
            TypeReferenceNode::Named { symbol, name } if !symbol.is_valid() => {
                CanonicalConstValue::from_atom(name.as_str()).is_some_and(|value| {
                    matches!(
                        value.decode_encoding(),
                        Some(
                            DecodedCanonicalConstValue::Record { .. }
                                | DecodedCanonicalConstValue::Variant { .. }
                        )
                    )
                })
            }
            _ => false,
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::source_state::{
            constant::ConstDeclaration,
            data::TypeParameter,
            expression::{BinaryOperator, ExpressionNode, NamePath, TableBinaryExpression},
            trait_definition::Conformance,
            type_aliases::TypeAliasDefinition,
        };
        use crate::source_symbols::SymbolTableBuilder;
        use numeric_literals::{IntegerLanding, IntegerLiteral, LandedIntegerType};
        use numerics::arithmetic::ArithmeticDomain;
        use symbols::{SymbolKind, SymbolNameRef};

        fn normalize(program: &mut TypedTrees, frontier: usize) -> Result<(), Diagnostic> {
            super::normalize(&Default::default(), program, frontier)
        }

        #[test]
        fn empty_const_admission_needs_no_unavailable_judgment() {
            normalize(&mut TypedTrees::default(), 0).unwrap();
        }

        /// A program holding `base<level, ...>` with `count` closed
        /// integer arguments, where `base` is either the installed
        /// `core::Strict` slot or an authored definition spelled the same.
        fn sort_application(
            installed: bool,
            count: usize,
        ) -> (
            TypedTrees,
            Vec<crate::source_state::types::TypeReferenceHandle>,
        ) {
            let mut builder = SymbolTableBuilder::new();
            let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            builder.insert_children(
                root,
                crate::source_symbols::builtin_type_symbols()
                    .into_iter()
                    .chain(crate::source_symbols::builtin_function_symbols())
                    .chain(crate::source_symbols::fixed_core_declaration_symbols())
                    .chain([(
                        SymbolKind::MathematicalDefinition,
                        SymbolNameRef::Static("core::Strict"),
                    )]),
            );
            let mut program = TypedTrees {
                symbols: builder.finish(),
                ..Default::default()
            };
            let base = if installed {
                program
                    .symbols
                    .fixed_core_declaration_symbol(symbols::FixedCoreDeclaration::Strict)
                    .unwrap()
            } else {
                program
                    .symbols
                    .child_handles(program.symbols.root())
                    .unwrap()
                    .last()
                    .unwrap()
            };
            let levels = (0..count)
                .map(|_| {
                    let level = program
                        .expression_table
                        .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
                    program
                        .type_reference_table
                        .insert(TypeReferenceNode::ConstExpression(level))
                })
                .collect::<Vec<_>>();
            let arguments = program
                .type_reference_table
                .insert_type_reference_handles(levels.iter().copied());
            program
                .type_reference_table
                .insert(TypeReferenceNode::Generic {
                    base_symbol: base,
                    base_name: Identifier::generated("core::Strict"),
                    arguments,
                    lifetime_arguments: Vec::new(),
                });
            (program, levels)
        }

        #[test]
        fn a_universe_level_is_not_a_constant_argument_to_admit() {
            let (mut program, levels) = sort_application(true, 1);
            let authored = program.clone();
            normalize(&mut program, 0).unwrap();
            assert!(matches!(
                program.type_reference_table.type_reference(levels[0]),
                TypeReferenceNode::ConstExpression(_)
            ));
            assert_eq!(program, authored);
        }

        #[test]
        fn a_sort_applied_to_no_level_or_two_is_a_typing_error() {
            for count in [0, 2] {
                let (mut program, _) = sort_application(true, count);
                let error = normalize(&mut program, 0).unwrap_err();
                assert_eq!(
                    error.refusal_kind,
                    Some(diagnostics::RefusalKind::Typing(
                        diagnostics::TypingRefusalKind::InvalidSortUniverseArity,
                    )),
                    "{}",
                    error.message
                );
            }
        }

        #[test]
        fn a_definition_spelled_like_a_sort_keeps_its_refusal() {
            let (mut program, _) = sort_application(false, 1);
            let error = normalize(&mut program, 0).unwrap_err();
            assert_eq!(
                error.refusal_kind,
                Some(diagnostics::RefusalKind::Typing(
                    diagnostics::TypingRefusalKind::UnavailableJudgment,
                )),
                "{}",
                error.message
            );
        }

        #[test]
        fn ordinary_type_arguments_keep_their_exact_supplier_scope() {
            let mut builder = SymbolTableBuilder::new();
            let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            let children = builder.insert_children(
                root,
                crate::source_symbols::builtin_type_symbols()
                    .into_iter()
                    .chain([
                        (SymbolKind::TypeAlias, SymbolNameRef::Static("Alias")),
                        (SymbolKind::Machine, SymbolNameRef::Static("supplier")),
                    ]),
            );
            let alias = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32);
            let supplier = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 1);
            let formal = builder
                .insert_children(
                    alias,
                    [(SymbolKind::TypeParameter, SymbolNameRef::Static("T"))],
                )
                .start();
            let mut program = TypedTrees {
                symbols: builder.finish(),
                ..Default::default()
            };
            let argument = program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: children.handle_at(symbols::BuiltinTypeAtom::U64.ordinal() as u32),
                    name: Identifier::generated("u64"),
                });
            let parameters = program.data_type_parameters.insert_many([TypeParameter {
                symbol: formal,
                name: Identifier::generated("T"),
                kind: TypeParameterKind::Type,
                ..Default::default()
            }]);
            program.push_type_alias_definition(TypeAliasDefinition {
                symbol: alias,
                name: Identifier::generated("Alias"),
                type_parameters: parameters,
                expansion: argument,
                ..Default::default()
            });
            let arguments = program
                .type_reference_table
                .insert_type_reference_handles([argument]);
            let application = program
                .type_reference_table
                .insert(TypeReferenceNode::Generic {
                    base_symbol: alias,
                    base_name: Identifier::generated("Alias"),
                    arguments,
                    lifetime_arguments: Vec::new(),
                });
            program
                .type_reference_table
                .retain_operand_lifetime_owner(application, supplier)
                .unwrap();
            normalize(&mut program, 0).unwrap();
            assert_eq!(
                program
                    .type_reference_table
                    .operand_lifetime_owner(argument),
                supplier
            );
            assert!(
                matches!(program.type_reference_table.type_reference(argument), TypeReferenceNode::Named { symbol, .. } if *symbol == children.handle_at(symbols::BuiltinTypeAtom::U64.ordinal() as u32))
            );
        }

        #[test]
        fn a_literal_of_the_declared_type_is_admitted_and_the_rest_wait_or_refuse() {
            for (kind, header_count, argument_scope) in [
                (SymbolKind::TypeAlias, 0, false),
                (SymbolKind::TypeAlias, 1, false),
                (SymbolKind::TypeAlias, 2, false),
                (SymbolKind::TypeAlias, 1, true),
                (SymbolKind::Conformance, 0, true),
                (SymbolKind::Conformance, 1, true),
                (SymbolKind::Conformance, 2, true),
            ] {
                let mut builder = SymbolTableBuilder::default();
                let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
                let children = builder.insert_children(
                    root,
                    crate::source_symbols::builtin_type_symbols()
                        .into_iter()
                        .chain([
                            (kind, SymbolNameRef::Static("Alias")),
                            (SymbolKind::Machine, SymbolNameRef::Static("supplier")),
                            (SymbolKind::Const, SymbolNameRef::Static("ZERO")),
                        ]),
                );
                let u64_symbol = children.handle_at(symbols::BuiltinTypeAtom::U64.ordinal() as u32);
                let alias = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32);
                let supplier = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 1);
                let zero = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 2);
                let parameter = builder
                    .insert_children(
                        alias,
                        [(SymbolKind::TypeParameter, SymbolNameRef::Static("N"))],
                    )
                    .start();
                let mut program = TypedTrees {
                    symbols: builder.finish(),
                    ..Default::default()
                };
                let carrier = program
                    .type_reference_table
                    .insert(TypeReferenceNode::Named {
                        symbol: u64_symbol,
                        name: Identifier::generated("u64"),
                    });
                program
                    .type_reference_table
                    .insert(TypeReferenceNode::Named {
                        symbol: children.handle_at(symbols::BuiltinTypeAtom::U8.ordinal() as u32),
                        name: Identifier::generated("u8"),
                    });
                let parameters = program.data_type_parameters.insert_many([TypeParameter {
                    symbol: parameter,
                    name: Identifier::generated("N"),
                    kind: TypeParameterKind::Const {
                        type_reference: carrier,
                    },
                    ..Default::default()
                }]);
                for _ in 0..header_count {
                    if kind == SymbolKind::Conformance {
                        program.push_conformance(Conformance {
                            symbol: alias,
                            type_parameters: parameters,
                            ..Default::default()
                        });
                    } else {
                        program.push_type_alias_definition(TypeAliasDefinition {
                            symbol: alias,
                            type_parameters: parameters,
                            ..Default::default()
                        });
                    }
                }
                let value = program.expression_table.insert(ExpressionNode::Integer(
                    IntegerLiteral::from_value(1).with_landing(IntegerLanding {
                        landed_type: LandedIntegerType::U64,
                        domain: ArithmeticDomain::Exact,
                    }),
                ));
                let value = if argument_scope {
                    let materialized_initializer =
                        program.expression_table.insert(ExpressionNode::Integer(
                            IntegerLiteral::from_value(0).with_landing(IntegerLanding {
                                landed_type: LandedIntegerType::U64,
                                domain: ArithmeticDomain::Exact,
                            }),
                        ));
                    program.push_const_declaration(ConstDeclaration {
                        symbol: zero,
                        declared_type: carrier,
                        materialized_initializer,
                        evaluated_value: Some(numeric_literals::EvaluatedConstant::Encoded(
                            application_identity::const_value::CanonicalConstIdentity::integer(
                                LandedIntegerType::U64,
                                0,
                            )
                            .encoding,
                        )),
                        ..Default::default()
                    });
                    let left = program
                        .expression_table
                        .insert_name_path(&NamePath::resolved(
                            vec![Identifier::generated("ZERO")],
                            zero,
                            zero,
                        ));
                    program
                        .expression_table
                        .insert(ExpressionNode::Binary(TableBinaryExpression {
                            policy: numerics::arithmetic::ArithmeticDomain::Exact,
                            policy_operands: None,
                            negation: false,
                            left,
                            operator: BinaryOperator::Add,
                            right: value,
                        }))
                } else {
                    value
                };
                let argument = program
                    .type_reference_table
                    .insert(TypeReferenceNode::ConstExpression(value));
                let arguments = program
                    .type_reference_table
                    .insert_type_reference_handles([argument]);
                let application = program
                    .type_reference_table
                    .insert(TypeReferenceNode::Generic {
                        base_symbol: alias,
                        base_name: Identifier::generated("Alias"),
                        arguments,
                        lifetime_arguments: Vec::new(),
                    });
                program
                    .type_reference_table
                    .retain_operand_lifetime_owner(
                        if argument_scope {
                            argument
                        } else {
                            application
                        },
                        supplier,
                    )
                    .unwrap();
                normalize(&mut program, 0).unwrap();
                // With no header or two, typing cannot say which
                // parameter the argument answers. The supplier that
                // holds the application is refused where it is
                // demanded, and no other program is stopped.
                assert_eq!(
                    program.deferred_refusal(supplier).map(|row| row.request),
                    (header_count != 1).then_some(
                        crate::source_state::deferred_refusals::DeferredRequest::ConstArgumentAdmission
                    )
                );
                if header_count == 1 && !argument_scope {
                    // The `u64` literal has the declared type: it takes
                    // its canonical spelling.
                    assert!(matches!(
                        program.type_reference_table.type_reference(argument),
                        TypeReferenceNode::Named { symbol, name }
                            if !symbol.is_valid() && name.as_str() == "1"
                    ));
                } else {
                    // `ZERO + 1` is not a literal: it waits as written
                    // for an evaluator.
                    assert_eq!(
                        program.type_reference_table.type_reference(argument),
                        &TypeReferenceNode::ConstExpression(value)
                    );
                }
                assert_eq!(
                    program
                        .type_reference_table
                        .operand_lifetime_owner(if argument_scope {
                            argument
                        } else {
                            application
                        }),
                    supplier
                );
                if header_count == 1 {
                    for (literal, found) in [
                        (
                            IntegerLiteral::from_value(1).with_landing(IntegerLanding {
                                landed_type: LandedIntegerType::U8,
                                domain: ArithmeticDomain::Exact,
                            }),
                            "must be a `u64`, found a `u8` literal",
                        ),
                        (
                            IntegerLiteral::from_value(-1),
                            "must be a `u64`, found `-1`, which is outside that type",
                        ),
                    ] {
                        let refused = program
                            .expression_table
                            .insert(ExpressionNode::Integer(literal));
                        program
                            .type_reference_table
                            .substitute_node(argument, TypeReferenceNode::ConstExpression(refused));
                        let error = normalize(&mut program, 0).unwrap_err();
                        assert_eq!(
                            error.refusal_kind,
                            Some(diagnostics::RefusalKind::Typing(
                                diagnostics::TypingRefusalKind::InvalidConstArgument,
                            )),
                            "{found}: {}",
                            error.message
                        );
                        assert_eq!(
                            program.type_reference_table.type_reference(argument),
                            &TypeReferenceNode::ConstExpression(refused)
                        );
                    }
                }
            }
        }

        /// `data Alias<T, const N: carrier>` applied at `<u8, value>`.
        /// The carrier is `T`, `u8 in Wrapping` or `bool`.
        fn applied_alias(
            carrier: &str,
            value: ExpressionNode,
        ) -> (TypedTrees, crate::source_state::types::TypeReferenceHandle) {
            let mut builder = SymbolTableBuilder::new();
            let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            let children = builder.insert_children(
                root,
                crate::source_symbols::builtin_type_symbols()
                    .into_iter()
                    .chain([(SymbolKind::TypeAlias, SymbolNameRef::Static("Alias"))]),
            );
            let alias = children.handle_at(symbols::BUILTIN_TYPE_COUNT as u32);
            let formals = builder.insert_children(
                alias,
                [
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("N")),
                ],
            );
            let mut program = TypedTrees {
                symbols: builder.finish(),
                ..Default::default()
            };
            let named = |program: &mut TypedTrees, symbol, name: &'static str| {
                program
                    .type_reference_table
                    .insert(TypeReferenceNode::Named {
                        symbol,
                        name: Identifier::generated(name),
                    })
            };
            let atom = |atom: symbols::BuiltinTypeAtom| children.handle_at(atom.ordinal() as u32);
            let u8_type = named(&mut program, atom(symbols::BuiltinTypeAtom::U8), "u8");
            let carrier = match carrier {
                "T" => named(&mut program, formals.handle_at(0), "T"),
                "bool" => named(&mut program, atom(symbols::BuiltinTypeAtom::Bool), "bool"),
                _ => {
                    let constraints = program.type_reference_table.insert_constraints([
                        crate::source_state::types::TypeConstraintNode::ArithmeticDomain(
                            ArithmeticDomain::Wrapping,
                        ),
                    ]);
                    program
                        .type_reference_table
                        .insert(TypeReferenceNode::Constrained {
                            base_type: u8_type,
                            constraints,
                        })
                }
            };
            let parameters = program.data_type_parameters.insert_many([
                TypeParameter {
                    symbol: formals.handle_at(0),
                    name: Identifier::generated("T"),
                    kind: TypeParameterKind::Type,
                    ..Default::default()
                },
                TypeParameter {
                    symbol: formals.handle_at(1),
                    name: Identifier::generated("N"),
                    kind: TypeParameterKind::Const {
                        type_reference: carrier,
                    },
                    ..Default::default()
                },
            ]);
            program.push_type_alias_definition(TypeAliasDefinition {
                symbol: alias,
                name: Identifier::generated("Alias"),
                type_parameters: parameters,
                expansion: u8_type,
                ..Default::default()
            });
            let value = program.expression_table.insert(value);
            let argument = program
                .type_reference_table
                .insert(TypeReferenceNode::ConstExpression(value));
            let supplied = named(&mut program, atom(symbols::BuiltinTypeAtom::U8), "u8");
            let arguments = program
                .type_reference_table
                .insert_type_reference_handles([supplied, argument]);
            program
                .type_reference_table
                .insert(TypeReferenceNode::Generic {
                    base_symbol: alias,
                    base_name: Identifier::generated("Alias"),
                    arguments,
                    lifetime_arguments: Vec::new(),
                });
            (program, argument)
        }

        fn integer(value: i64) -> ExpressionNode {
            ExpressionNode::Integer(IntegerLiteral::from_value(value))
        }

        #[test]
        fn a_carrier_naming_a_type_parameter_is_the_type_the_application_supplies() {
            let (mut program, argument) = applied_alias("T", integer(255));
            normalize(&mut program, 0).unwrap();
            assert!(matches!(
                program.type_reference_table.type_reference(argument),
                TypeReferenceNode::Named { symbol, name }
                    if !symbol.is_valid() && name.as_str() == "255"
            ));
            let (mut program, _) = applied_alias("T", integer(256));
            let error = normalize(&mut program, 0).unwrap_err();
            assert!(
                error
                    .message
                    .contains("const argument for `N` of `Alias` must be a `u8`, found `256`"),
                "{}",
                error.message
            );
        }

        #[test]
        fn every_receiver_checks_a_shared_typed_argument_before_its_name_is_erased() {
            for named in [false, true] {
                let literal = IntegerLiteral::from_value(1).with_landing(IntegerLanding {
                    landed_type: LandedIntegerType::U8,
                    domain: ArithmeticDomain::Exact,
                });
                let (mut program, argument) = applied_alias("T", ExpressionNode::Integer(literal));
                let alias = program.type_aliases()[0].symbol;
                if named {
                    let symbol = program.symbols.insert_generated_root_from(
                        alias,
                        SymbolKind::Const,
                        "VALUE",
                    );
                    let declared_type = program.type_aliases()[0].expansion;
                    program.push_const_declaration(ConstDeclaration {
                        symbol,
                        declared_type,
                        evaluated_value: Some(numeric_literals::EvaluatedConstant::Encoded(
                            application_identity::const_value::CanonicalConstIdentity::integer(
                                LandedIntegerType::U8,
                                1,
                            )
                            .encoding,
                        )),
                        ..Default::default()
                    });
                    program.type_reference_table.substitute_node(
                        argument,
                        TypeReferenceNode::Named {
                            symbol,
                            name: Identifier::generated("VALUE"),
                        },
                    );
                    program
                        .type_reference_table
                        .attach_constant_origins(
                            argument,
                            [crate::source_state::types::TypeConstantOrigin {
                                declaration: symbol,
                                reference: Default::default(),
                            }],
                        )
                        .unwrap();
                }
                let original = program
                    .type_reference_table
                    .type_reference(argument)
                    .clone();
                let u16_symbol = program
                    .symbols
                    .builtin_atom_symbol(symbols::BuiltinTypeAtom::Integer(
                        numerics::integer_carrier::FixedInteger::unsigned(16),
                    ))
                    .unwrap();
                let u16_type = program
                    .type_reference_table
                    .insert(TypeReferenceNode::Named {
                        symbol: u16_symbol,
                        name: Identifier::generated("u16"),
                    });
                let arguments = program
                    .type_reference_table
                    .insert_type_reference_handles([u16_type, argument]);
                program
                    .type_reference_table
                    .insert(TypeReferenceNode::Generic {
                        base_symbol: alias,
                        base_name: Identifier::generated("Alias"),
                        arguments,
                        lifetime_arguments: Vec::new(),
                    });
                let error = normalize(&mut program, 0).unwrap_err();
                assert_eq!(
                    error.refusal_kind,
                    Some(diagnostics::RefusalKind::Typing(
                        diagnostics::TypingRefusalKind::InvalidConstArgument,
                    )),
                    "named={named}: {}",
                    error.message
                );
                assert_eq!(
                    program.type_reference_table.type_reference(argument),
                    &original
                );
            }
        }

        #[test]
        fn a_boolean_carrier_takes_a_boolean_literal_only() {
            let (mut program, argument) = applied_alias("bool", ExpressionNode::Boolean(true));
            normalize(&mut program, 0).unwrap();
            assert!(matches!(
                program.type_reference_table.type_reference(argument),
                TypeReferenceNode::Named { symbol, name }
                    if !symbol.is_valid() && name.as_str() == "true"
            ));
            let (mut program, _) = applied_alias("bool", integer(1));
            let error = normalize(&mut program, 0).unwrap_err();
            assert!(
                error
                    .message
                    .contains("must be a `bool`, found an integer literal")
            );
        }

        #[test]
        fn membership_in_a_constrained_carrier_is_not_decided_by_typing() {
            // 300 is outside `u8`, and whether it is a member of
            // `u8 in Wrapping` is the checker's question: typing neither
            // accepts nor rejects, and the argument stays unadmitted.
            let (mut program, argument) = applied_alias("u8 in Wrapping", integer(300));
            let authored = program.clone();
            normalize(&mut program, 0).unwrap();
            assert!(matches!(
                program.type_reference_table.type_reference(argument),
                TypeReferenceNode::ConstExpression(_)
            ));
            assert_eq!(program, authored);
        }
    }
}

pub(crate) use closed_applications::normalize_in_cohort as normalize_const_argument_carriers_in_cohort;
pub(crate) use closed_applications::{canonical_domain_indices, selected_domain_application};
