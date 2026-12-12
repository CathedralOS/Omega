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

    fn has_frontier_work(
        program: &TypedTrees,
        declaration: SymbolHandle,
        arguments: &[TypeReferenceHandle],
        frontier: usize,
    ) -> bool {
        program
            .symbols
            .universe_sort_for_symbol(declaration)
            .is_some()
            || arguments
                .iter()
                .any(|argument| argument.arena_index() as usize > frontier)
    }

    fn domain_constraint_has_const_argument(
        program: &TypedTrees,
        domain: &crate::source_state::types::DomainConstraint,
    ) -> bool {
        domain.arguments.iter().any(|argument| {
            match program.type_reference_table.type_reference(*argument) {
                TypeReferenceNode::ConstExpression(_) => true,
                TypeReferenceNode::Named { symbol, .. } => {
                    program.const_declaration_by_symbol(*symbol).is_some()
                }
                _ => false,
            }
        })
    }

    enum ApplicationArguments {
        Span(arena::HandleSpan<TypeReferenceHandle>),
        Owned(Vec<TypeReferenceHandle>),
    }

    impl ApplicationArguments {
        fn len(&self) -> usize {
            match self {
                Self::Span(span) => span.count() as usize,
                Self::Owned(handles) => handles.len(),
            }
        }

        fn as_slice<'a>(&'a self, program: &'a TypedTrees) -> &'a [TypeReferenceHandle] {
            match self {
                Self::Span(span) => program.type_reference_table.type_reference_handles(*span),
                Self::Owned(handles) => handles.as_slice(),
            }
        }

        fn get(&self, program: &TypedTrees, index: usize) -> TypeReferenceHandle {
            self.as_slice(program)[index]
        }
    }

    pub(crate) fn normalize_in_cohort(
        source: &crate::source_resolved::SymbolResolvedTrees,
        program: &mut TypedTrees,
        cohort: &crate::lowerer::TypingCohort<'_>,
        owners: &mut Option<crate::expressions::operand_owners::CohortOperandOwners>,
    ) -> Result<(), Diagnostic> {
        let frontier = cohort.typed_type_references;
        // A shared argument may appear in several applications. Check each target
        // type while the declaration and literal still exist, then publish canonical keys.
        // Scan cohort type references once for both Generic applications and
        // Constrained domain qualifiers carrying const arguments.
        let mut applications = Vec::new();
        let mut constrained_sites = Vec::new();
        for (reference, node) in program
            .type_reference_table
            .type_reference_rows_from(frontier)
        {
            match node {
                TypeReferenceNode::Generic {
                    base_symbol,
                    arguments,
                    ..
                } => {
                    let handles = program
                        .type_reference_table
                        .type_reference_handles(*arguments);
                    if has_frontier_work(program, *base_symbol, handles, frontier) {
                        applications.push((
                            *base_symbol,
                            ApplicationArguments::Span(*arguments),
                            program
                                .type_reference_table
                                .operand_lifetime_owner(reference),
                        ));
                    }
                }
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    let has_const_domain = program
                        .type_reference_table
                        .constraints(*constraints)
                        .iter()
                        .any(|constraint| match constraint {
                            crate::source_state::types::TypeConstraintNode::Domain(domain) => {
                                domain_constraint_has_const_argument(program, domain)
                            }
                            _ => false,
                        });
                    if has_const_domain {
                        constrained_sites.push((reference, *base_type, *constraints));
                    }
                }
                _ => {}
            }
        }
        // A qualifier applies the selected domain's parameters; resolve it with the
        // same base type and visibility that determine its semantic identity.
        for (site, carrier, constraints) in constrained_sites {
            let site_owner = program.type_reference_table.operand_lifetime_owner(site);
            let mut deferred_carrier_domains = Vec::new();
            for constraint in program.type_reference_table.constraints(constraints) {
                let crate::source_state::types::TypeConstraintNode::Domain(domain) = constraint
                else {
                    continue;
                };
                if !domain_constraint_has_const_argument(program, domain) {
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
                    if crate::source_state::domain::carrier_binding(program, selected).is_none() {
                        if has_frontier_work(program, selected.symbol, &domain.arguments, frontier)
                        {
                            applications.push((
                                selected.symbol,
                                ApplicationArguments::Owned(domain.arguments.clone()),
                                site_owner,
                            ));
                        }
                    } else {
                        deferred_carrier_domains.push((selected.clone(), domain.arguments.clone()));
                    }
                }
            }
            for (selected, domain_arguments) in deferred_carrier_domains {
                let mut arguments = Vec::with_capacity(domain_arguments.len() + 1);
                if let Some(implicit) = crate::source_state::domain::extract_carrier_argument(
                    program, &selected, carrier,
                )? {
                    arguments.push(implicit);
                }
                arguments.extend_from_slice(&domain_arguments);
                if has_frontier_work(program, selected.symbol, &arguments, frontier) {
                    applications.push((
                        selected.symbol,
                        ApplicationArguments::Owned(arguments),
                        site_owner,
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
            let parameters = program.trait_type_parameters(scope.declaration);
            if parameters.is_empty()
                && program
                    .symbols
                    .universe_sort_for_symbol(scope.declaration.symbol)
                    .is_none()
            {
                continue;
            }
            let needs_check = frontier == 0
                || parameters.iter().any(|binder| {
                    scope
                        .parameter_argument(program, binder.symbol)
                        .arena_index() as usize
                        > frontier
                });
            if !needs_check {
                continue;
            }
            let args: Vec<_> = parameters
                .iter()
                .map(|binder| scope.parameter_argument(program, binder.symbol))
                .collect();
            if has_frontier_work(program, scope.declaration.symbol, &args, frontier) {
                applications.push((
                    scope.declaration.symbol,
                    ApplicationArguments::Owned(args),
                    scope.argument_owner,
                ));
            }
        }
        for declaration in program.conformances().iter().skip(cohort.conformances) {
            let handles = program
                .type_reference_table
                .type_reference_handles(declaration.arguments);
            if has_frontier_work(program, declaration.trait_symbol, handles, frontier) {
                applications.push((
                    declaration.trait_symbol,
                    ApplicationArguments::Span(declaration.arguments),
                    declaration.symbol,
                ));
            }
        }
        for machine in program.machines().iter().skip(cohort.typed_machines) {
            for edge in program.machine_trait_conformances(machine) {
                let handles = program
                    .type_reference_table
                    .type_reference_handles(edge.arguments);
                if has_frontier_work(program, edge.symbol, handles, frontier) {
                    applications.push((
                        edge.symbol,
                        ApplicationArguments::Span(edge.arguments),
                        machine.symbol,
                    ));
                }
            }
        }
        for declaration in program.traits().iter().skip(cohort.traits) {
            for parent in program.trait_requirements(declaration) {
                let handles = program
                    .type_reference_table
                    .type_reference_handles(parent.arguments);
                if has_frontier_work(program, parent.symbol, handles, frontier) {
                    applications.push((
                        parent.symbol,
                        ApplicationArguments::Span(parent.arguments),
                        declaration.symbol,
                    ));
                }
            }
            if let Some(base) = &declaration.refines {
                let handles = program
                    .type_reference_table
                    .type_reference_handles(base.arguments);
                if has_frontier_work(program, base.symbol, handles, frontier) {
                    applications.push((
                        base.symbol,
                        ApplicationArguments::Span(base.arguments),
                        declaration.symbol,
                    ));
                }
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
            for bound in bounds {
                if !has_frontier_work(program, bound.trait_symbol, &bound.arguments, frontier) {
                    continue;
                }
                let owner = if bound.binder.is_valid() {
                    program.symbols.get(bound.binder).parent
                } else {
                    owner
                };
                applications.push((
                    bound.trait_symbol,
                    ApplicationArguments::Owned(bound.arguments.clone()),
                    owner,
                ));
            }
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

    /// A cast or membership fact learns its target parameter list when it
    /// selects a domain. Normalize it using the same base-type check as a type
    /// annotation while preserving each index's source.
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
        if supplied.is_empty() {
            let id = program.retain_domain_application(declaration, carrier, &[])?;
            return Ok((id, supplied));
        }
        let mut indices = program
            .type_reference_table
            .type_reference_handles(supplied)
            .to_vec();
        let mut normalized = supplied;
        if indices.iter().any(|index| needs_admission(program, *index)) {
            let carrier_domain = {
                let domain = program.domain_definition(declaration).ok_or_else(|| {
                    Diagnostic::error("domain application lost its declaration")
                        .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                })?;
                crate::source_state::domain::carrier_binding(program, domain)
                    .is_some()
                    .then(|| domain.clone())
            };
            let complete = if let Some(domain) = carrier_domain {
                let mut complete = Vec::with_capacity(indices.len() + 1);
                if let Some(implicit) = crate::source_state::domain::extract_carrier_argument(
                    program, &domain, carrier,
                )? {
                    complete.push(implicit);
                }
                complete.extend_from_slice(&indices);
                ApplicationArguments::Owned(complete)
            } else {
                ApplicationArguments::Span(supplied)
            };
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
        applications: impl IntoIterator<Item = (SymbolHandle, ApplicationArguments, SymbolHandle)>,
    ) -> Result<Vec<(TypeReferenceHandle, String)>, Diagnostic> {
        let mut replacements = Vec::new();
        for (declaration, arguments, owner) in applications {
            let arg_len = arguments.len();
            if let Some(sort) = program.symbols.universe_sort_for_symbol(declaration) {
                // `core::Type<u>` and `core::Strict<u>` take one universe level, not a
                // const argument (no value type to check). Typing checks arity; the
                // proof kernel checks level grammar and constraints.
                if arg_len != 1 {
                    return Err(Diagnostic::error(format!(
                        "`{}` takes exactly one universe level, found {} arguments",
                        sort.name(),
                        arg_len
                    ))
                    .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidSortUniverseArity));
                }
                continue;
            }
            if !arguments
                .as_slice(program)
                .iter()
                .any(|argument| argument.arena_index() as usize > frontier)
            {
                continue;
            }
            ensure_integer_family_parameter(program, declaration);
            let arity_matches = parameter_declarations_ref(program, declaration)
                .is_some_and(|parameters| parameters.len() == arg_len);
            if !arity_matches {
                let demanded = arguments
                    .as_slice(program)
                    .iter()
                    .copied()
                    .filter(|argument| {
                        argument.arena_index() as usize > frontier
                            && needs_admission(program, *argument)
                    })
                    .collect::<Vec<_>>();
                if !demanded.is_empty() {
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
            }
            // Record the supplying scope for ordinary type arguments too, not just const checks.
            if owner.is_valid() {
                for index in 0..arg_len {
                    let argument = arguments.get(program, index);
                    if argument.arena_index() as usize > frontier
                        && !program
                            .type_reference_table
                            .operand_lifetime_owner(argument)
                            .is_valid()
                    {
                        program
                            .type_reference_table
                            .retain_operand_lifetime_owner(argument, owner)
                            .map_err(|reason| {
                                Diagnostic::error(reason).with_refusal_kind(
                                    diagnostics::TypingRefusalKind::TypingStateDefect,
                                )
                            })?;
                    }
                }
            }
            let has_const_or_value =
                parameter_declarations_ref(program, declaration).is_some_and(|parameter_list| {
                    parameter_list.as_rows().iter().any(|parameter| {
                        matches!(
                            parameter.kind,
                            TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
                        )
                    })
                });
            if !has_const_or_value {
                continue;
            }
            let mut next_index = 0usize;
            while next_index < arg_len {
                let Some(parameter_list) = parameter_declarations_ref(program, declaration) else {
                    break;
                };
                let parameters = parameter_list.as_rows();
                let args_slice = arguments.as_slice(program);
                let mut deferred_argument = None;
                for (offset, (parameter, argument)) in parameters
                    .slice(next_index..parameters.len())
                    .iter()
                    .zip(args_slice[next_index..].iter().copied())
                    .enumerate()
                {
                    if argument.arena_index() as usize <= frontier {
                        continue;
                    }
                    match const_argument(
                        program,
                        declaration,
                        parameter,
                        argument,
                        parameters,
                        args_slice,
                    )? {
                        ConstArgument::Canonical(spelling) => {
                            replacements.push((argument, spelling));
                        }
                        ConstArgument::Unchanged => {}
                        ConstArgument::RequiresTyping => {
                            deferred_argument = Some(argument);
                            next_index += offset + 1;
                            break;
                        }
                    }
                }
                drop(parameter_list);
                if let Some(argument) = deferred_argument {
                    defer_to_holders(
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
                    )?;
                } else {
                    break;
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
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
        arguments: &[TypeReferenceHandle],
    ) -> Result<ConstArgument, Diagnostic> {
        // Value binders also accept static arguments of their declared type.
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

    /// Reads index identities under this declaration's binders. Authored
    /// occurrences keep their own checks and any deferred requirements.
    pub(crate) fn canonical_domain_indices<'a>(
        program: &mut TypedTrees,
        declaration: SymbolHandle,
        carrier: TypeReferenceHandle,
        mut indices: std::borrow::Cow<'a, [TypeReferenceHandle]>,
    ) -> Result<std::borrow::Cow<'a, [TypeReferenceHandle]>, Diagnostic> {
        if !indices.iter().any(|index| needs_admission(program, *index)) {
            return Ok(indices);
        }
        let carrier_domain = {
            let domain = program.domain_definition(declaration).ok_or_else(|| {
                Diagnostic::error("domain application lost its declaration")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
            })?;
            crate::source_state::domain::carrier_binding(program, domain)
                .is_some()
                .then(|| domain.clone())
        };
        let implicit = match &carrier_domain {
            Some(domain) => {
                crate::source_state::domain::extract_carrier_argument(program, domain, carrier)?
            }
            None => None,
        };
        let owned_arguments;
        let arguments: &[TypeReferenceHandle] = match implicit {
            Some(implicit) => {
                let mut combined = Vec::with_capacity(indices.len() + 1);
                combined.push(implicit);
                combined.extend_from_slice(&indices);
                owned_arguments = combined;
                &owned_arguments
            }
            None => &indices,
        };
        let rewrites = {
            let domain = match &carrier_domain {
                Some(domain) => domain,
                None => program.domain_definition(declaration).ok_or_else(|| {
                    Diagnostic::error("domain application lost its declaration")
                        .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                })?,
            };
            let parameters = program.domain_type_parameters(domain);
            if parameters.len() != arguments.len() {
                return Ok(indices);
            }
            let first = usize::from(implicit.is_some());
            let mut rewrites = Vec::new();
            for (position, &index) in arguments[first..].iter().enumerate() {
                if let ConstArgument::Canonical(spelling) = const_argument(
                    program,
                    declaration,
                    &parameters[first + position],
                    index,
                    parameters,
                    arguments,
                )? {
                    rewrites.push((position, index, spelling));
                }
            }
            rewrites
        };
        for (position, index, spelling) in rewrites {
            let fresh = program.type_reference_table.fresh_occurrence(index);
            program
                .type_reference_table
                .substitute_node(fresh, canonical_argument(spelling));
            indices.to_mut()[position] = fresh;
        }
        Ok(indices)
    }

    /// An alias can drop an argument; keep its static-value check even when
    /// no consumer of the expansion reads it again.
    pub(crate) fn alias_const_argument_request(
        program: &TypedTrees,
        declaration: SymbolHandle,
        parameter: &crate::source_state::data::TypeParameter,
        argument: TypeReferenceHandle,
        parameters: &[crate::source_state::data::TypeParameter],
        arguments: &[TypeReferenceHandle],
    ) -> Result<Option<DeferredRequest>, Diagnostic> {
        let parameters = arena::RootRows::from_slice(parameters);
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
                // Source preparation checks the call in its target type and replaces this
                // expression with the result; other declaration restrictions stay separate.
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

    /// Compares a selected constant's declared type against the receiving
    /// application before replacing its name with an index key. Ordinary
    /// checking still verifies its constructor and predicates.
    fn named_argument_in_carrier(
        program: &TypedTrees,
        owner: symbols::SymbolHandle,
        parameter: &crate::source_state::data::TypeParameter,
        argument: crate::source_state::types::TypeReferenceHandle,
        carrier: crate::source_state::types::TypeReferenceHandle,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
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
        let owned_substitutions;
        let substitutions: &[(SymbolHandle, TypeReferenceHandle)] =
            if parameters.is_empty() || arguments.is_empty() {
                &[]
            } else {
                owned_substitutions = parameters
                    .iter()
                    .zip(arguments)
                    .map(|(parameter, argument)| (parameter.symbol, *argument))
                    .collect::<Vec<_>>();
                &owned_substitutions
            };
        let expected = program.type_identity_with_simultaneous_substitutions(
            crate::source_state::type_identity::TypeIdentityRequest {
                substitutions,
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

    /// Records a const argument that typing does not accept on its holding
    /// declarations. Because this pass sees bundled libraries, an unreferenced
    /// application leaves the argument as written and fails only if demanded.
    /// If no declaration holds the argument, fail immediately with `unheld`.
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
        if holders.len() > 1 {
            if !holders.is_sorted_by_key(|holder| (holder.arena_index(), holder.generation())) {
                holders.sort_unstable_by_key(|holder| (holder.arena_index(), holder.generation()));
            }
            holders.dedup();
        }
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

    /// Builtin scalar type of a const parameter.
    enum Carrier {
        Integer(numeric_literals::LandedIntegerType),
        Boolean,
    }

    /// Returns the builtin integer or `bool` named by `carrier`, directly or
    /// via an earlier type parameter (`<T, const N: T>` applied at `<u8, 4>`).
    ///
    /// Returns `None` for domain-qualified, policy-qualified, alias, or data
    /// types; those require proof or structured-value checks, so the argument
    /// stays as written.
    fn builtin_carrier(
        program: &TypedTrees,
        carrier: crate::source_state::types::TypeReferenceHandle,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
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

    /// Normalizes a scalar const literal in its declared type; leaves calls and
    /// unevaluated work for source evaluation. Anonymous integers land here,
    /// while typed literals keep their existing type.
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
        match (program.expression_table.expression(expression), &carrier) {
            (ExpressionNode::Boolean(value), Carrier::Boolean) => Ok(Some(value.to_string())),
            (ExpressionNode::Boolean(_), Carrier::Integer(_)) => {
                Err(refuse("a Boolean literal".to_owned()))
            }
            // `Buffer<capacity()>`: the evaluator computes the call's value in the
            // callee's return type (generics.md: "`const N: u64` binds a static value
            // of the declared carrier", "A computed const value retains its declared
            // carrier"). Reject a callee returning a different builtin scalar here;
            // leave other return types for later.
            (ExpressionNode::Call(call), _) => {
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
            _ => match (
                program.static_const_literal_from_type_reference(argument),
                &carrier,
            ) {
                (Some(literal), Carrier::Integer(landed)) => {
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
                        const_literal: Some(literal),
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
                            argument
                                .const_literal
                                .as_ref()
                                .expect("literal was just stored")
                                .canonical_spelling()
                                .as_str()
                        ))),
                    }
                }
                (Some(_), Carrier::Boolean) => Err(refuse("an integer literal".to_owned())),
                (None, _) => Ok(None),
            },
        }
    }

    fn ensure_integer_family_parameter(
        program: &mut TypedTrees,
        declaration: symbols::SymbolHandle,
    ) {
        if declaration.is_valid()
            && program.symbols.integer_family(declaration).is_some()
            && program.integer_family_parameter(declaration).is_none()
        {
            let _ = program.fixed_integer_reference(numerics::integer_carrier::FixedInteger::U64);
        }
    }

    enum ParameterList<'a> {
        Borrowed(arena::RootRows<'a, crate::source_state::data::TypeParameter>),
        Owned(Vec<crate::source_state::data::TypeParameter>),
    }

    impl ParameterList<'_> {
        fn len(&self) -> usize {
            match self {
                Self::Borrowed(rows) => rows.len(),
                Self::Owned(rows) => rows.len(),
            }
        }

        fn as_rows(&self) -> arena::RootRows<'_, crate::source_state::data::TypeParameter> {
            match self {
                Self::Borrowed(rows) => *rows,
                Self::Owned(rows) => arena::RootRows::from_slice(rows),
            }
        }
    }

    fn parameter_declarations_ref(
        program: &TypedTrees,
        declaration: symbols::SymbolHandle,
    ) -> Option<ParameterList<'_>> {
        fn unique<T>(mut rows: impl Iterator<Item = T>) -> Option<T> {
            let row = rows.next()?;
            rows.next().is_none().then_some(row)
        }
        if !declaration.is_valid() {
            return None;
        }
        if program.symbols.integer_family(declaration).is_some() {
            return Some(ParameterList::Owned(vec![
                program.integer_family_parameter(declaration)?,
            ]));
        }
        match program.symbols.get(declaration).kind {
            symbols::SymbolKind::Domain => {
                let domain = program.domain_definition(declaration)?;
                Some(ParameterList::Borrowed(
                    program.domain_type_parameters(domain),
                ))
            }
            symbols::SymbolKind::Data => {
                let data = program.unique_data_definition_by_symbol(declaration)?;
                Some(ParameterList::Borrowed(program.data_type_parameters(data)))
            }
            symbols::SymbolKind::Trait => {
                let interface = unique(
                    program
                        .traits()
                        .iter()
                        .filter(|row| row.symbol == declaration),
                )?;
                Some(ParameterList::Borrowed(
                    program.trait_type_parameters(interface),
                ))
            }
            symbols::SymbolKind::Conformance => {
                let implementation = unique(
                    program
                        .conformances()
                        .iter()
                        .filter(|row| row.symbol == declaration),
                )?;
                Some(ParameterList::Borrowed(
                    program.conformance_type_parameters(implementation),
                ))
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
                    .map(ParameterList::Borrowed)
            }
            symbols::SymbolKind::Machine | symbols::SymbolKind::State => {
                let machine = program
                    .machine_by_symbol(declaration)
                    .or_else(|| program.machine_holding_state(declaration))?;
                Some(ParameterList::Owned(
                    program.machine_callable_parameters(machine),
                ))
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
            // 300 is outside `u8`, and checking `u8 in Wrapping` belongs to the
            // checker: typing leaves the argument untouched.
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
