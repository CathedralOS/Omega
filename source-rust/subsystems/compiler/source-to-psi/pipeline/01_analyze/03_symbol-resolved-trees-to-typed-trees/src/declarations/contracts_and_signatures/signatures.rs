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
        let first_type_reference = lowerer
            .typed_trees
            .type_reference_table
            .type_reference_count();
        let mut typed_signature = typed::signature::StateSignature {
            symbol: signature.symbol,
            name: crate::lowerer::name::lower_name(&signature.name),
            spelling: signature.spelling,
            lifetime_parameters: lower_names(&signature.lifetime_parameters),
            type_parameters: Default::default(),
            conformance_bounds: if signature.conformance_bounds.is_empty() {
                Vec::new()
            } else {
                crate::signatures::evidence::lower_conformance_bounds(
                    lowerer,
                    &signature.conformance_bounds,
                )?
            },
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
            suspend_modality: signature.suspend_modality,
            block_modality: signature.block_modality,
            admitted_same_stack_bytes: signature.admitted_same_stack_bytes,
            contracts: Default::default(),
            termination_guarantee: if signature.terminates_guarantee {
                source_declarations::TerminationGuarantee::Terminates {
                    premises: Vec::new(),
                }
            } else {
                source_declarations::TerminationGuarantee::NoGuarantee
            },
            contract_axes: signature.contract_axes,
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

        if !signature.invokes.is_empty() {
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

        if !domain_constrained_parameters.is_empty() {
            crate::contracts::parameter_domains::push_domain_membership_contracts(
                lowerer,
                domain_constrained_parameters,
                |typed_trees, contract| {
                    typed_trees.push_state_signature_contract(&mut typed_signature, contract)
                },
            );
        }

        if typed_signature.symbol.is_valid()
            && typed_signature.symbol != lowerer.source_owner
            && !typed_signature.lifetime_parameters.is_empty()
            && lowerer
                .typed_trees
                .type_reference_table
                .type_reference_count()
                > first_type_reference
        {
            // Nested callable contracts bind their own invocation lifetimes.
            // Captured slots keep their enclosing declaration and ordinal.
            lowerer
                .typed_trees
                .type_reference_table
                .bind_operand_lifetimes_from(
                    first_type_reference,
                    typed_signature.symbol,
                    &typed_signature.lifetime_parameters,
                );
        }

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
    ) -> Result<Vec<crate::source_state::machine::GenericConformanceBound>, Diagnostic> {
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
                    lifetime_arguments: bound.lifetime_arguments.iter().map(lower_name).collect(),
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

    /// Follow parent links once. Ordinary nesting stays inline. Only deeper
    /// chains spill handles, and both binder groups read the same order.
    #[derive(Default)]
    pub(crate) struct EnclosingDeclarations {
        nearest: [arena::Handle<resolved::machine::Machine>; 4],
        nearest_count: usize,
        outer: Vec<arena::Handle<resolved::machine::Machine>>,
        pub(crate) parameter_count: usize,
        pub(crate) bound_count: usize,
    }

    pub(crate) fn enclosing_declarations(
        program: &resolved::SymbolResolvedTrees,
        machine: &resolved::machine::Machine,
    ) -> EnclosingDeclarations {
        let mut declarations = EnclosingDeclarations::default();
        let mut parent = machine.lexical_parent;
        while parent.is_valid() {
            if declarations.nearest_count < declarations.nearest.len() {
                declarations.nearest[declarations.nearest_count] = parent;
                declarations.nearest_count += 1;
            } else {
                declarations.outer.push(parent);
            }
            let owner = program.machines.get(parent);
            declarations.parameter_count += owner.type_parameters.len();
            declarations.bound_count += owner.conformance_bounds.len();
            parent = owner.lexical_parent;
        }
        declarations
    }

    impl EnclosingDeclarations {
        fn owners<'program>(
            &self,
            program: &'program resolved::SymbolResolvedTrees,
        ) -> impl Iterator<Item = &'program resolved::machine::Machine> {
            self.nearest[..self.nearest_count]
                .iter()
                .chain(&self.outer)
                .rev()
                .map(move |&handle| program.machines.get(handle))
        }

        pub(crate) fn parameters<'program>(
            &self,
            program: &'program resolved::SymbolResolvedTrees,
        ) -> impl Iterator<Item = &'program resolved::data::TypeParameter> {
            self.owners(program)
                .flat_map(move |owner| program.machine_type_parameters(owner))
        }

        pub(crate) fn bounds<'program>(
            &self,
            program: &'program resolved::SymbolResolvedTrees,
        ) -> impl Iterator<Item = &'program resolved::machine::GenericConformanceBound> {
            self.owners(program)
                .flat_map(|owner| &owner.conformance_bounds)
        }
    }

    fn pin_call_lifetimes_inner(
        source: Option<&resolved::SymbolResolvedTrees>,
        program: &mut typed::TypedTrees,
        owner: SymbolHandle,
        target: SymbolHandle,
        application: typed::static_applications::StaticMachineApplicationHandle,
        written: &[resolved::name::DiagnosticName],
        retain_call: impl FnOnce(
            &mut typed::expression::ExpressionTable,
        ) -> typed::static_applications::StaticMachineApplicationHandle,
    ) -> Result<typed::static_applications::StaticMachineApplicationHandle, Diagnostic> {
        use crate::lowerer::name::lower_name;
        use typed::static_applications::StaticMachineLifetimeBinding;

        let error = |detail: &str| {
            Diagnostic::error(detail)
                .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidLifetimeArgument)
                .with_source_span(written[0].source_span())
        };
        let source =
            source.ok_or_else(|| error("explicit call lifetimes need a declared target"))?;
        let symbols = &source.symbols;
        if !symbols.symbols().nodes().is_valid(target) {
            return Err(error("explicit call lifetimes need a declared target"));
        }
        let symbol = symbols.get(target);
        let declaration = if symbol.kind == SymbolKind::State {
            if !symbols.symbols().nodes().is_valid(symbol.parent) {
                return Err(error("explicit call lifetimes need a declared target"));
            }
            symbol.parent
        } else {
            target
        };

        // Resolve and check the complete group before retaining any call operands.
        let retain = |table: &mut typed::expression::ExpressionTable| {
            if application.is_valid() {
                return Ok(application);
            }
            let retained = retain_call(table);
            if !retained.is_valid() {
                return Err(error("explicit call lifetimes need a declared target"));
            }
            let row = table.static_machine_application_mut(retained);
            row.lexical_owner = owner;
            row.binding_declaration = declaration;
            Ok(retained)
        };
        let check_count = |count| {
            if written.len() != count {
                return Err(error(
                    "explicit lifetime argument count differs from the selected declaration",
                ));
            }
            Ok(())
        };
        if symbols.get(declaration).kind == SymbolKind::Machine
            && let Some(machine) = source.machine(declaration)
        {
            check_count(machine.lifetime_parameters.len())?;
            let application = retain(&mut program.expression_table)?;
            let bindings =
                machine
                    .lifetime_parameters
                    .iter()
                    .zip(written)
                    .map(|(parameter, argument)| StaticMachineLifetimeBinding {
                        parameter: lower_name(parameter),
                        argument: lower_name(argument),
                    });
            program
                .expression_table
                .set_static_machine_application_lifetimes_from(application, declaration, bindings);
            Ok(application)
        } else {
            // These names borrow the typed program itself. Own the group
            // before taking the mutable borrow of its expression table.
            let parameters =
                typed::type_identity::declaration_lifetime_parameters(program, declaration)
                    .ok_or_else(|| {
                        error("the selected call has no declared lifetime parameters")
                    })?;
            check_count(parameters.len())?;
            let bindings: Vec<_> = parameters
                .iter()
                .zip(written)
                .map(|(parameter, argument)| StaticMachineLifetimeBinding {
                    parameter: parameter.clone(),
                    argument: lower_name(argument),
                })
                .collect();
            let application = retain(&mut program.expression_table)?;
            program
                .expression_table
                .set_static_machine_application_lifetimes_from(
                    application,
                    declaration,
                    bindings.into_iter(),
                );
            Ok(application)
        }
    }

    /// Attach the written group to this occurrence's existing application.
    /// Its ordinary operands still select types, constants and machines.
    pub(crate) fn pin_call_lifetimes(
        source: Option<&resolved::SymbolResolvedTrees>,
        program: &mut typed::TypedTrees,
        owner: SymbolHandle,
        call: typed::references::StaticArgumentCall<'_>,
        written: &[resolved::name::DiagnosticName],
    ) -> Result<typed::static_applications::StaticMachineApplicationHandle, Diagnostic> {
        let target = call.registration_operation(program);
        pin_call_lifetimes_inner(
            source,
            program,
            owner,
            target,
            call.application(),
            written,
            |table| {
                let (name, arguments) = match call {
                    typed::references::StaticArgumentCall::Expression(_, call) => {
                        (&call.target, &call.machine_arguments)
                    }
                    typed::references::StaticArgumentCall::Statement(call) => {
                        (&call.target, &call.machine_arguments)
                    }
                };
                table.retain_static_machine_application(target, name.clone(), arguments)
            },
        )
    }

    pub(crate) fn pin_expression_lifetimes(
        source: Option<&resolved::SymbolResolvedTrees>,
        program: &mut typed::TypedTrees,
        owner: SymbolHandle,
        expression: typed::expression::ExpressionHandle,
        written: &[resolved::name::DiagnosticName],
    ) -> Result<(), Diagnostic> {
        let Some(call) = program.expression_table.call_node(expression) else {
            return Err(
                Diagnostic::error("explicit call lifetimes need a declared target")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidLifetimeArgument)
                    .with_source_span(written[0].source_span()),
            );
        };
        let static_call = typed::references::StaticArgumentCall::Expression(expression, call);
        let target = static_call.registration_operation(program);
        let previous = static_call.application();
        let application =
            pin_call_lifetimes_inner(source, program, owner, target, previous, written, |table| {
                table.retain_call_expression_application(expression)
            })?;
        if !previous.is_valid()
            && let typed::expression::ExpressionNode::Call(call) =
                program.expression_table.expression_mut(expression)
        {
            call.authored_machine_application = application;
        }
        Ok(())
    }

    pub(crate) fn call_arguments(
        program: Option<&resolved::SymbolResolvedTrees>,
        target: &mut typed::TypedTrees,
        owner: SymbolHandle,
        exposure: Option<SelectionExposure>,
        callee: SymbolHandle,
        authored: &[resolved::expression::StaticMachineArgument],
        occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
    ) -> Result<Box<[typed::expression::StaticMachineArgument]>, Diagnostic> {
        let first = target.type_reference_table.type_reference_count();
        let arguments =
            application_arguments(program, target, exposure, callee, authored, occurrences)?;
        if target.type_reference_table.type_reference_count() > first {
            crate::types::type_reference::retain_new_type_owners(target, owner, first)?;
        }
        Ok(arguments)
    }

    /// Lower directly into the final application buffer. Nested applications
    /// leave type ownership to the enclosing call's reference range.
    pub(crate) fn application_arguments(
        program: Option<&resolved::SymbolResolvedTrees>,
        target: &mut typed::TypedTrees,
        exposure: Option<SelectionExposure>,
        callee: SymbolHandle,
        authored: &[resolved::expression::StaticMachineArgument],
        occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
    ) -> Result<Box<[typed::expression::StaticMachineArgument]>, Diagnostic> {
        let mut arguments = captured_arguments(program, callee, authored.len());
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
        authored_count: usize,
    ) -> Vec<typed::expression::StaticMachineArgument> {
        let authored_only = || Vec::with_capacity(authored_count);
        let Some(program) = program.filter(|_| callee.is_valid()) else {
            return authored_only();
        };
        let callee_symbol = program.symbols.get(callee);
        let owner = match callee_symbol.kind {
            SymbolKind::Machine => callee,
            SymbolKind::State => callee_symbol.parent,
            _ => return authored_only(),
        };
        if !owner.is_valid() {
            return authored_only();
        }
        let parent_symbol = program.symbols.get(owner).parent;
        if !parent_symbol.is_valid()
            || program.symbols.get(parent_symbol).kind != SymbolKind::Machine
        {
            return authored_only();
        }
        let Some(machine) = program.machine(owner) else {
            return authored_only();
        };
        if !machine.lexical_parent.is_valid() {
            return authored_only();
        }
        let enclosing = enclosing_declarations(program, machine);
        let total = enclosing.parameter_count + enclosing.bound_count;
        if total == 0 {
            return authored_only();
        }
        // Static applications carry all type parameters before any evidence.
        // Each group follows the outermost declaration first.
        let mut captured = Vec::with_capacity(total + authored_count);
        for parameter in enclosing.parameters(program) {
            captured.push(typed::expression::StaticMachineArgument {
                symbol: parameter.symbol,
                path: Box::new([crate::lowerer::name::lower_name(&parameter.name)]),
                ..Default::default()
            });
        }
        for bound in enclosing.bounds(program) {
            captured.push(typed::expression::StaticMachineArgument {
                symbol: bound.binder,
                path: Box::new([crate::lowerer::name::lower_name(&bound.binder_name)]),
                ..Default::default()
            });
        }
        captured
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
        let type_reference = lower_type_reference_into_table(lowerer, &parameter.type_reference)?;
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
        let source_parameters = lowerer.source_trees.data_type_parameters(parameters);
        lower_type_parameter_span(lowerer, source_parameters.iter())
    }

    pub(crate) fn lower_machine_type_parameters(
        lowerer: &mut Lowerer,
        machine: &resolved::machine::Machine,
        enclosing: &super::lexical_context::EnclosingDeclarations,
    ) -> Result<arena::HandleSpan<typed::data::TypeParameter>, Diagnostic> {
        use diagnostics::TypingRefusalKind;

        let source = lowerer.source_trees;
        let parameter_start = lowerer.pending_type_parameters.len();
        if enclosing.parameter_count != 0 {
            // Retain each owner's exact typed binder, including its schema,
            // lifetime payload and original selection exposure.
            lowerer
                .pending_type_parameters
                .reserve(enclosing.parameter_count + machine.type_parameters.len());
            let trees = &lowerer.typed_trees;
            for parameter in enclosing.parameters(source) {
                let declared = trees
                    .symbols
                    .symbols()
                    .nodes()
                    .is_valid(parameter.symbol)
                    .then(|| trees.symbols.get(parameter.symbol).parent)
                    .and_then(|owner| trees.machine_by_symbol(owner))
                    .and_then(|owner| {
                        trees
                            .machine_type_parameters(owner)
                            .iter()
                            .find(|declared| declared.symbol == parameter.symbol)
                    });
                let Some(declared) = declared else {
                    lowerer.pending_type_parameters.truncate(parameter_start);
                    return Err(Diagnostic::error(
                        "an inherited static parameter lost its declaring machine's typed binder",
                    )
                    .with_refusal_kind(TypingRefusalKind::MachineDeclarationInvalid)
                    .with_source_span(parameter.name.source_span()));
                };
                lowerer.pending_type_parameters.push(declared.clone());
            }
        }
        finish_type_parameter_span(
            lowerer,
            parameter_start,
            source.machine_type_parameters(machine).iter(),
        )
    }

    /// A callable parameter can lower another signature into the same table.
    /// Keep each unfinished span on the lowerer's stack until all its nested
    /// signatures have published their own contiguous spans.
    pub(crate) fn lower_type_parameter_span<'source>(
        lowerer: &mut Lowerer,
        parameters: impl Iterator<Item = &'source resolved::data::TypeParameter>,
    ) -> Result<arena::HandleSpan<typed::data::TypeParameter>, Diagnostic> {
        let start = lowerer.pending_type_parameters.len();
        finish_type_parameter_span(lowerer, start, parameters)
    }

    /// Include any inherited rows already staged since `start` in the same span.
    fn finish_type_parameter_span<'source>(
        lowerer: &mut Lowerer,
        start: usize,
        parameters: impl Iterator<Item = &'source resolved::data::TypeParameter>,
    ) -> Result<arena::HandleSpan<typed::data::TypeParameter>, Diagnostic> {
        lowerer
            .pending_type_parameters
            .reserve(parameters.size_hint().0);
        for parameter in parameters {
            match lower_type_parameter(lowerer, parameter) {
                Ok(lowered) => lowerer.pending_type_parameters.push(lowered),
                Err(diagnostic) => {
                    lowerer.pending_type_parameters.truncate(start);
                    return Err(diagnostic);
                }
            }
        }
        if lowerer.pending_type_parameters.len() == start {
            return Ok(arena::HandleSpan::empty());
        }
        Ok(lowerer
            .typed_trees
            .data_type_parameters
            .insert_many(lowerer.pending_type_parameters.drain(start..)))
    }

    fn lower_type_parameter(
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
                    type_reference: crate::types::type_reference::lower_static_parameter_type_reference_into_table(
                        lowerer,
                        type_reference,
                    )?,
                })
            }
            resolved::data::TypeParameterKind::Value { type_reference } => {
                Ok(typed::data::TypeParameterKind::Value {
                    type_reference: lower_type_reference_into_table(lowerer, type_reference)?,
                })
            }
            resolved::data::TypeParameterKind::Proof { contract } => {
                Ok(typed::data::TypeParameterKind::Proof {
                    contract: Box::new(lower_state_signature(lowerer, contract)?),
                })
            }
            resolved::data::TypeParameterKind::Machine { contract } => {
                let contract = match contract {
                    resolved::data::MachineParameterContract::Inferred => {
                        return Err(Diagnostic::error(
                            "an inferred callable parameter reached typed lowering without an exact originating type",
                        )
                        .with_refusal_kind(
                            diagnostics::TypingRefusalKind::InvalidMachineParameterContract,
                        ));
                    }
                    resolved::data::MachineParameterContract::RequirementIdentity => {
                        typed::data::MachineParameterContract::RequirementIdentity
                    }
                    resolved::data::MachineParameterContract::Structural(signature) => {
                        typed::data::MachineParameterContract::Structural(Box::new(
                            lower_state_signature(lowerer, signature)?,
                        ))
                    }
                    resolved::data::MachineParameterContract::AuthoredNominal { .. } => {
                        return Err(Diagnostic::error(
                            "internal compiler error: unresolved named machine-parameter requirement reached type checking",
                        )
                        .with_refusal_kind(
                            diagnostics::TypingRefusalKind::InvalidMachineParameterContract,
                        ));
                    }
                    resolved::data::MachineParameterContract::Nominal {
                        trait_definition,
                        requirement,
                        authored_path,
                        trait_arguments,
                    } => {
                        let [trait_path @ .., requirement_name] = authored_path.as_slice() else {
                            return Err(Diagnostic::error(
                                "a nominal machine-parameter requirement lost its authored `Trait::requirement` path before typed lowering",
                            )
                            .with_refusal_kind(
                                diagnostics::TypingRefusalKind::InvalidMachineParameterContract,
                            ));
                        };
                        if trait_path.is_empty() {
                            return Err(Diagnostic::error(
                                "a nominal machine-parameter requirement lost its authored trait path before typed lowering",
                            )
                            .with_refusal_kind(
                                diagnostics::TypingRefusalKind::InvalidMachineParameterContract,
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
                let resolved::types::TypeReference::Named { symbol, .. } = &contract.result else {
                    return Err(Diagnostic::error(format!(
                        "relation family `{}` must end in the foundation type `Type`, with its universe level elided",
                        contract.name.as_str()
                    ))
                    .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidRelationFamily)
                    .with_source_span(contract.name.source_span()));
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
                    ))
                    .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidRelationFamily)
                    .with_source_span(contract.name.source_span()));
                }
                let source_parameters = lowerer.source_trees.state_parameters(contract.parameters);
                let parameters = if source_parameters.is_empty() {
                    arena::HandleSpan::empty()
                } else {
                    let lowered = source_parameters
                        .iter()
                        .map(|parameter| {
                            crate::signatures::parameters::lower_state_parameter(lowerer, parameter)
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    lowerer.typed_trees.state_parameters.insert_many(lowered)
                };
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
