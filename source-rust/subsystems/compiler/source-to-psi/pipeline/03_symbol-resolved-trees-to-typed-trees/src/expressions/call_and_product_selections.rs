/*
Call result typing, captured product operands, construction destinations, build
and product selections, installed interrupts, and qualification casts.
*/

/// Whether the call the author wrote named a declared operation of the
/// toolchain Build prelude that typing replaces with a call of the Build
/// protocol.
///
/// `Build::exclude_crash(builder, cause)` and the Product queries are
/// declared prelude machines, so name resolution answers the authored call
/// with that declaration. Typing then spells the protocol requirement that
/// carries the request (the prelude: "typing normalizes the declaration to
/// the authenticated selection protocol"). The two are different
/// declarations and both answers are true: the record keeps what the author
/// named, and the generated call is not that call.
pub(crate) fn names_replaced_prelude_operation(
    program: &crate::source_state::TypedTrees,
    occurrence: crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
    target: symbols::SymbolHandle,
) -> bool {
    let Some(selected) = program
        .authored_declaration_selections()
        .get(occurrence)
        .and_then(|selection| selection.target().as_resolved().copied())
        .map(|resolved| resolved.selected_symbol())
    else {
        return false;
    };
    let authored_declaration = if program.symbols.get(selected).kind == symbols::SymbolKind::State {
        program.symbols.get(selected).parent
    } else {
        selected
    };
    let core_query = match program.core_vocabulary(authored_declaration) {
        Some(language_core::core_vocabulary::CoreVocabulary::Reflection(
            language_core::core_vocabulary::ReflectionDeclaration::Parameter,
        )) => Some("describe_parameter"),
        Some(language_core::core_vocabulary::CoreVocabulary::Reflection(
            language_core::core_vocabulary::ReflectionDeclaration::Field,
        )) => Some("describe_field"),
        _ => None,
    };
    selected != target
        && (program.symbols.is_build_prelude_symbol(selected)
            || core_query.is_some_and(|name| {
                program.symbols.name(target) == name
                    && crate::source_symbols::is_build_protocol(
                        &program.symbols,
                        program.symbols.get(target).parent,
                        language_core::build_protocol::SELECTION_PROTOCOL,
                    )
            }))
        && program.symbols.is_build_prelude_symbol(target)
        // The protocol call targets a requirement: a member of a trait.
        // The symbol table says so before the typed trees hold the trait.
        && program.symbols.get(program.symbols.get(target).parent).kind
            == symbols::SymbolKind::Trait
}

/// A rewrite that already selected an exact declaration must retain that
/// answer on the original call occurrence. An unresolved different question
/// or a contradictory earlier answer remains an error.
///
/// Returns whether the occurrence is the generated call's own selection. It
/// is not when the author named a declared prelude operation the rewrite
/// replaces (`names_replaced_prelude_operation`): the record is left as the
/// author's answer and the generated call carries no selection.
pub(crate) fn bind_generated_call_selection(
    program: &mut crate::source_state::TypedTrees,
    occurrence: crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
    target: symbols::SymbolHandle,
) -> Result<bool, diagnostics::Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding as Late;
    use crate::declaration_selection::AuthoredDeclarationSelectionTarget as Target;
    let selections = program.authored_declaration_selections();
    let selection = selections.get(occurrence).ok_or_else(|| {
        diagnostics::Diagnostic::error("rewritten call lost its original selection record")
    })?;
    let source_span = selection.source_span();
    let refused =
        |reason: &str| diagnostics::Diagnostic::error(reason).with_source_span(source_span);
    if selection.kind() != crate::declaration_selection::AuthoredDeclarationSelectionKind::Call {
        return Err(refused(
            "rewritten call does not own a call selection record",
        ));
    }
    match selection.target() {
        Target::LateBound(Late::CheckedCall) => program
            .finalize_authored_declaration_selection(occurrence, Late::CheckedCall, target)
            .map(|()| true)
            .map_err(|error| {
                refused(&format!(
                    "rewritten call cannot retain its selected declaration: {error:?}"
                ))
            }),
        Target::Resolved(selected) if selected.selected_symbol() == target => Ok(true),
        Target::Resolved(_) if names_replaced_prelude_operation(program, occurrence, target) => {
            Ok(false)
        }
        _ => Err(refused(
            "rewritten call contradicts its original selection record",
        )),
    }
}

pub(crate) mod build_selections {
    use crate::declaration_selection::BuildOperation;
    use crate::declaration_selection::BuildSelectionRequest;
    use crate::declaration_selection::RootBindingOperand;
    use crate::source_state::expression::{
        BuildSelectionCall, BuildSelectionInput, BuildSelectionInputs, BuildSelectionPhase,
        ExpressionHandle, ExpressionNode, TableCallExpression, TableNamePath,
    };
    use diagnostics::Diagnostic;

    pub(crate) fn lower(
        source: &crate::source_resolved::SymbolResolvedTrees,
        target: &mut crate::source_state::TypedTrees,
        request: crate::source_state::expression::BuildSelectionRequest,
        inputs: Vec<BuildSelectionInput>,
        lexical_owner: symbols::SymbolHandle,
        mut arguments: Vec<ExpressionHandle>,
        acknowledgement: language_core::CallOperationalAcknowledgement,
    ) -> Result<ExpressionHandle, Diagnostic> {
        let source_span = request.source_span();
        if !source.symbols.symbols().nodes().is_valid(lexical_owner)
            || source.symbols.get(lexical_owner).kind != symbols::SymbolKind::Machine
        {
            return Err(
                Diagnostic::error("Build selection has no exact lexical machine owner")
                    .with_source_span(source_span),
            );
        }
        for input in &inputs {
            let selection = target
                .authored_declaration_selections()
                .get(input.occurrence)
                .ok_or_else(|| Diagnostic::error("Build input lost its exact ledger occurrence"))?;
            if selection.target() != input.target {
                return Err(
                    Diagnostic::error("Build input changes its captured ledger target")
                        .with_source_span(selection.source_span()),
                );
            }
        }
        let operand_selections = inputs
            .iter()
            .map(|input| input.occurrence)
            .collect::<Vec<_>>();
        use language_core::build_protocol::SelectionProtocolOperation as Protocol;
        let operation = match (&request, arguments.len()) {
            (BuildSelectionRequest::Service { operation, .. }, 1) => match operation {
                crate::declaration_selection::BuildServiceOperation::Describe => Protocol::DescribeService,
                crate::declaration_selection::BuildServiceOperation::EnableUnsafe(_) => Protocol::EnableUnsafe,
            },
            (BuildSelectionRequest::ProviderReadiness(_), 1) => Protocol::AwaitProvider,
            (BuildSelectionRequest::Exclusion(_), 2) => Protocol::Exclude,
            (BuildSelectionRequest::Entry(binding), 1)
                if matches!(binding.implementation, RootBindingOperand::AuthoredPath(_)) =>
            {
                Protocol::Bind
            }
            (BuildSelectionRequest::Entry(binding), 2)
                if matches!(binding.implementation, RootBindingOperand::Description) =>
            {
                Protocol::BindDescription
            }
            (BuildSelectionRequest::Declaration(binding), 1)
                if binding.operation == BuildOperation::ProviderSelection =>
            {
                Protocol::Select
            }
            (BuildSelectionRequest::Declaration(binding), 2)
                if binding.operation == BuildOperation::ProviderSelection =>
            {
                Protocol::SelectProviderOption
            }
            (BuildSelectionRequest::Declaration(binding), count) => binding
                .operation
                .product_recording_operation()
                .filter(|(_, arity)| count == *arity)
                .map(|(operation, _)| operation)
                .ok_or_else(|| {
                    Diagnostic::error("Build selection has unexpected ordinary operands")
                        .with_source_span(source_span)
                })?,
            _ => {
                return Err(
                    Diagnostic::error("Build selection has unexpected ordinary operands")
                        .with_source_span(source_span),
                );
            }
        };
        let owner = source
            .traits
            .iter()
            .find(|definition| {
                definition.is_boundary
                    && crate::source_symbols::is_build_protocol(
                        &source.symbols,
                        definition.symbol,
                        language_core::build_protocol::SELECTION_PROTOCOL,
                    )
            })
            .ok_or_else(|| {
                Diagnostic::error("Build selection requires its exact toolchain protocol")
                    .with_source_span(source_span)
            })?;
        // The one place an operation meets its declared requirement: the
        // generated call targets that declaration, and its row records the
        // operation so no later reader matches the name again.
        let find = |operation: Protocol| {
            let name = operation.requirement_name();
            source
                .trait_machine_signatures(owner.machines)
                .iter()
                .find(|signature| signature.name.as_str() == name)
                .ok_or_else(|| {
                    Diagnostic::error(format!(
                        "Build selection protocol has no `{name}` operation"
                    ))
                    .with_source_span(source_span)
                })
        };
        // Test-group registration is authorized by the Build's own `tests`
        // facet, the operand it was authored on; every other selection by the
        // original Build value.
        let tests_facet = matches!(&request,
            BuildSelectionRequest::Declaration(binding) if binding.operation.uses_tests_facet());
        let preparing = if tests_facet {
            Protocol::PrepareTests
        } else {
            Protocol::Prepare
        };
        let describes = matches!(
            operation,
            Protocol::DescribeParameter | Protocol::DescribeField
        );
        let preparation = (!describes).then(|| find(preparing)).transpose()?;
        let commit = find(operation)?;
        let mut value_helpers = match (&request, operation) {
            (BuildSelectionRequest::Exclusion(request), _) => {
                vec![(1, request.vocabulary.helper())]
            }
            (_, Protocol::BindNative | Protocol::SelectProvider) => {
                vec![(1, "build_selection_target")]
            }
            _ => Vec::new(),
        };
        if !tests_facet && !describes {
            value_helpers.insert(0, (0, "build_selection_receiver"));
        }
        let table = &mut target.expression_table;
        let mut members = Default::default();
        let mut member_symbols = Default::default();
        table.push_name_path_member(&mut members, crate::lowerer::name::lower_name(&owner.name));
        table.push_name_path_member_symbol(&mut member_symbols, owner.symbol);
        let receiver = table.insert(ExpressionNode::Name(TableNamePath::new(
            members,
            member_symbols,
            owner.symbol,
            owner.symbol,
        )));
        let prepared_selection = preparation.map(|preparation| {
            (
                preparation,
                table.insert_build_selection_call(BuildSelectionCall {
                    request: request.clone(),
                    operation: preparing,
                }),
            )
        });
        let committed_selection =
            table.insert_build_selection_call(BuildSelectionCall { request, operation });
        let mut emit = |symbol,
                        name: crate::source_state::name::Identifier,
                        receiver,
                        arguments: Vec<ExpressionHandle>,
                        context,
                        operational_acknowledgement| {
            let arguments = table.insert_expression_handles(arguments);
            let expression = table.insert(ExpressionNode::Call(TableCallExpression {
                runtime_call: None,
                authored_call_selection: None,
                authored_call_binding: None,
                authored_machine_application: Default::default(),
                exact_coercion_target: Default::default(),
                requirement_application: Default::default(),
                receiver,
                target_symbol: symbol,
                static_machine_parameter: Default::default(),
                callback_result_relation: Default::default(),
                target: name,
                static_requirement_dispatch: None,
                machine_arguments: Box::default(),
                quotient_operation: None,
                private_layout_operation: None,
                installed_interrupt_operation: None,
                layout_query: None,
                native_code_layout: None,
                build_selection: context,
                arguments,
                evidence_arguments: Box::default(),
                operational_acknowledgement,
            }));
            table.set_source_span(expression, source_span);
            expression
        };
        for (position, helper_name) in value_helpers {
            let helper = source
                .machines
                .iter()
                .find(|machine| {
                    machine.name.as_str() == helper_name
                        && source.symbols.is_build_prelude_symbol(machine.symbol)
                })
                .and_then(|machine| source.machine_state_handles(machine.states).first())
                .map(|state| source.machine_state(*state))
                .ok_or_else(|| {
                    Diagnostic::error(format!(
                        "Build selection has no checked value helper `{helper_name}`"
                    ))
                    .with_source_span(source_span)
                })?;
            arguments[position] = emit(
                helper.symbol,
                crate::lowerer::name::lower_name(&helper.name),
                ExpressionHandle::invalid(),
                vec![arguments[position]],
                Default::default(),
                Default::default(),
            );
        }
        let prepared = prepared_selection.map(|(preparation, selection)| {
            let prepared = emit(
                preparation.symbol,
                crate::lowerer::name::lower_name(&preparation.name),
                receiver,
                vec![arguments[0]],
                selection,
                Default::default(),
            );
            arguments[0] = prepared;
            (prepared, selection)
        });
        let committed = emit(
            commit.symbol,
            crate::lowerer::name::lower_name(&commit.name),
            receiver,
            arguments,
            committed_selection,
            acknowledgement,
        );
        if let Some((prepared, selection)) = prepared {
            table
                .retain_build_selection_inputs(
                    prepared,
                    BuildSelectionInputs {
                        request: selection,
                        lexical_owner,
                        phase: BuildSelectionPhase::Preparation,
                        inputs: Vec::new(),
                    },
                )
                .map_err(|reason| Diagnostic::error(reason).with_source_span(source_span))?;
        }
        table
            .retain_build_selection_inputs(
                committed,
                BuildSelectionInputs {
                    request: committed_selection,
                    lexical_owner,
                    phase: BuildSelectionPhase::Commit,
                    inputs,
                },
            )
            .map_err(|reason| Diagnostic::error(reason).with_source_span(source_span))?;
        table.attach_authored_selection_occurrences(committed, operand_selections);
        Ok(committed)
    }
}

pub(crate) mod call_results {
    use crate::source_resolved as resolved;
    use crate::source_state::expression::{ExpressionHandle, ExpressionNode, ExpressionTable};
    use resolved::types::TypeReference;
    use symbols::{SymbolHandle, SymbolKind};

    pub(crate) fn declared_call_state(
        program: &resolved::SymbolResolvedTrees,
        target: SymbolHandle,
    ) -> Option<&resolved::state::State> {
        if !target.is_valid() || program.symbols.get(target).kind != SymbolKind::State {
            return None;
        }
        program
            .tables
            .declarations
            .machine_states
            .iter()
            .find(|(_, state)| state.symbol == target)
            .map(|(_, state)| state)
    }

    pub(crate) fn declared_call_return(
        program: &resolved::SymbolResolvedTrees,
        target: SymbolHandle,
    ) -> Option<&TypeReference> {
        if !target.is_valid() {
            return None;
        }
        match program.symbols.get(target).kind {
            SymbolKind::State => declared_call_state(program, target)
                .and_then(|state| state.return_type.as_ref())
                .or_else(|| {
                    program.traits.iter().find_map(|definition| {
                        program
                            .trait_machine_signatures(definition.machines)
                            .iter()
                            .find(|signature| signature.symbol == target)
                            .and_then(|signature| signature.return_type.as_ref())
                    })
                }),
            SymbolKind::Operator => program
                .operators
                .iter()
                .find(|operator| operator.symbol == target)?
                .return_type
                .as_ref(),
            _ => None,
        }
    }

    pub(crate) fn declared_call_type_parameters(
        program: &resolved::SymbolResolvedTrees,
        target: SymbolHandle,
    ) -> &[resolved::data::TypeParameter] {
        if !target.is_valid() {
            return &[];
        }
        match program.symbols.get(target).kind {
            SymbolKind::State => program
                .machine(program.symbols.get(target).parent)
                .map(|machine| program.machine_type_parameters(machine))
                .unwrap_or_default(),
            SymbolKind::Operator => program
                .operators
                .iter()
                .find(|operator| operator.symbol == target)
                .map(|operator| program.data_type_parameters(operator.type_parameters))
                .unwrap_or_default(),
            _ => &[],
        }
    }

    pub(crate) fn declared_call_parameters(
        program: &resolved::SymbolResolvedTrees,
        target: SymbolHandle,
    ) -> &[resolved::signature::StateParameter] {
        if !target.is_valid() {
            return &[];
        }
        match program.symbols.get(target).kind {
            SymbolKind::State => declared_call_state(program, target)
                .map(|state| program.state_parameters(state.parameters))
                .unwrap_or_default(),
            SymbolKind::Operator => program
                .operators
                .iter()
                .find(|operator| operator.symbol == target)
                .map(|operator| program.state_parameters(operator.parameters))
                .unwrap_or_default(),
            _ => &[],
        }
    }

    /// The type a receiver's members come from. A transparent alias
    /// (`CLayout<Record>`) names the same type as its substituted expansion
    /// (generics.md, "Transparent type aliases"), so its fields are the
    /// expansion's fields.
    pub(crate) fn peel<'program>(
        program: &'program resolved::SymbolResolvedTrees,
        mut reference: &'program TypeReference,
    ) -> &'program TypeReference {
        loop {
            reference = match reference {
                TypeReference::Reference(reference) => {
                    program.child_type_reference(reference.referee)
                }
                TypeReference::Constrained(reference) => {
                    program.child_type_reference(reference.base_type)
                }
                TypeReference::AliasUse { expansion, .. } => expansion,
                _ => return reference,
            };
        }
    }

    pub(crate) fn computed_receiver_method_target(
        program: &resolved::SymbolResolvedTrees,
        expressions: &ExpressionTable,
        mut receiver: ExpressionHandle,
        target: &resolved::name::DiagnosticName,
    ) -> SymbolHandle {
        let mut resolve = || {
            let mut projections = Vec::new();
            let call = loop {
                receiver = match expressions.expression(receiver) {
                    node @ ExpressionNode::Member(member) => {
                        projections.push(node);
                        member.receiver
                    }
                    node @ ExpressionNode::Indexed(indexed) => {
                        projections.push(node);
                        indexed.collection
                    }
                    ExpressionNode::Borrow(borrow) => borrow.target,
                    ExpressionNode::Call(call) => break call,
                    _ => return None,
                };
            };
            let state = declared_call_state(program, call.target_symbol)?;
            let owner = program.symbols.get(state.symbol).parent;
            let producer = program.machine(owner)?;
            if call.receiver.is_valid() != producer.attached_data.is_some() {
                return None;
            }
            let mut reference = state.return_type.as_ref()?;
            for projection in projections.into_iter().rev() {
                reference = match projection {
                    ExpressionNode::Indexed(_) => {
                        let element = match peel(program, reference) {
                            TypeReference::FixedArray(array) => array.element_type,
                            TypeReference::Slice(slice) => slice.element_type,
                            _ => return None,
                        };
                        if !element.is_valid() {
                            return None;
                        }
                        program.child_type_reference(element)
                    }
                    ExpressionNode::Member(member) => {
                        let TypeReference::Named { symbol, .. } = peel(program, reference) else {
                            return None;
                        };
                        let definition = program
                            .data_definitions
                            .iter()
                            .find(|definition| definition.symbol == *symbol && symbol.is_valid())?;
                        let mut fields = program
                            .data_members(definition.storage.members)
                            .iter()
                            .filter_map(|node| match node {
                                resolved::data::DataMember::Field(field)
                                    if field.name.as_str() == member.member.as_str() =>
                                {
                                    Some(field)
                                }
                                _ => None,
                            });
                        let field = fields.next()?;
                        if fields.next().is_some()
                            || (member.selection.field_symbol().is_valid()
                                && member.selection.field_symbol() != field.symbol)
                        {
                            return None;
                        }
                        &field.type_reference
                    }
                    _ => return None,
                };
            }
            Some(declared_type_method_target(program, reference, target))
        };
        resolve().unwrap_or_else(SymbolHandle::invalid)
    }

    pub(crate) fn declared_type_method_target(
        program: &resolved::SymbolResolvedTrees,
        reference: &TypeReference,
        target: &resolved::name::DiagnosticName,
    ) -> SymbolHandle {
        let TypeReference::Named { symbol: owner, .. } = peel(program, reference) else {
            return SymbolHandle::invalid();
        };
        if !owner.is_valid() || program.symbols.get(*owner).kind != SymbolKind::Data {
            return SymbolHandle::invalid();
        }
        let qualified = format!("{}::{}", program.symbols.name(*owner), target.as_str());
        let crate::source_symbols::SymbolLookup::Unique(machine_symbol) = program
            .symbols
            .lookup_signature_free_top_level_from_source_matching(
                &qualified,
                &[SymbolKind::Machine],
                target.source_span(),
                |candidate| {
                    program.machines.iter().any(|machine| {
                        machine.symbol == candidate && machine.attached_data_symbol == *owner
                    })
                },
            )
        else {
            return SymbolHandle::invalid();
        };
        let Some(machine) = program.machines.iter().find(|machine| {
            machine.symbol == machine_symbol && machine.attached_data_symbol == *owner
        }) else {
            return SymbolHandle::invalid();
        };
        let mut states = program
            .machine_state_handles(machine.states)
            .iter()
            .map(|handle| program.machine_state(*handle))
            .filter(|state| state.name.as_str() == target.as_str());
        let Some(state) = states.next() else {
            return SymbolHandle::invalid();
        };
        if states.next().is_none() {
            state.symbol
        } else {
            SymbolHandle::invalid()
        }
    }
}

pub(crate) mod capture_product_operands {

    use crate::declaration_selection::AuthoredDeclarationSelectionExposure as SelectionExposure;
    use crate::declaration_selection::product_operands::*;
    use crate::source_resolved::name::DiagnosticName;
    use crate::source_resolved::{
        SymbolResolvedTrees, expression as source_expression, types as source_types,
    };
    use crate::tables::{resolved_expressions, type_constraints};
    use arena::{Handle, HandleSpan};
    use diagnostics::Diagnostic;
    use symbols::SymbolHandle;

    pub(crate) struct Captured {
        pub graph: ProductStaticOperandGraph,
        pub inputs: Vec<crate::source_state::expression::BuildSelectionInput>,
    }

    pub(crate) fn capture(
        source: &SymbolResolvedTrees,
        typed: &mut crate::source_state::TypedTrees,
        exposure: Option<SelectionExposure>,
        occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
        argument: &source_expression::StaticMachineArgument,
        argument_ordinal: u32,
    ) -> Result<Captured, Diagnostic> {
        let mut capture = Capture {
            source,
            typed,
            exposure,
            graph: ProductStaticOperandGraph::default(),
            inputs: Vec::new(),
            argument_ordinal,
            expressions: Vec::new(),
            captures: Vec::new(),
            active: Vec::new(),
        };
        capture.graph.root = capture.operand(argument, occurrences, true)?;
        Ok(Captured {
            graph: capture.graph,
            inputs: capture.inputs,
        })
    }
    struct Capture<'a> {
        source: &'a SymbolResolvedTrees,
        typed: &'a mut crate::source_state::TypedTrees,
        exposure: Option<SelectionExposure>,
        graph: ProductStaticOperandGraph,
        inputs: Vec<crate::source_state::expression::BuildSelectionInput>,
        argument_ordinal: u32,
        expressions: Vec<(
            source_expression::ExpressionHandle,
            Handle<ProductOperandExpression>,
        )>,
        captures: Vec<(
            Handle<source_expression::MatchSubjectCapture>,
            Handle<ProductMatchSubject>,
        )>,
        active: Vec<source_expression::ExpressionHandle>,
    }
    impl Capture<'_> {
        fn retain_coordinate(
            &mut self,
            occurrence: crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
            from_type_producer: bool,
        ) -> Result<Handle<ProductOperandSelection>, Diagnostic> {
            let ledger = if from_type_producer {
                self.typed.authored_declaration_selections()
            } else {
                self.source.authored_declaration_selections()
            };
            let selection = ledger.get(occurrence).ok_or_else(|| {
                Diagnostic::error("original static input retains an unknown selection")
            })?;
            let retained = self
                .typed
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or_else(|| {
                    Diagnostic::error("captured static operand lost its typed selection occurrence")
                })?;
            self.inputs
                .push(crate::source_state::expression::BuildSelectionInput {
                    occurrence,
                    argument_ordinal: self.argument_ordinal,
                    resolved_target: retained
                        .target()
                        .as_resolved()
                        .map(|target| target.selected_symbol()),
                    target: retained.target(),
                });
            Ok(self.graph.selections.insert(ProductOperandSelection {
                source_span: selection.source_span(),
                exposure: selection.exposure(),
                kind: Some(selection.kind()),
            }))
        }
        fn type_name(
            &mut self,
            name: &DiagnosticName,
            symbol: SymbolHandle,
            kind: crate::declaration_selection::AuthoredDeclarationSelectionKind,
        ) -> Result<Handle<ProductOperandName>, Diagnostic> {
            let occurrence = crate::types::type_reference::retain_type_reference_recipe_selection(
                self.source,
                self.typed,
                name,
                symbol,
                self.exposure,
                kind,
            )?;
            let mut retained = self.named(name, symbol);
            if let Some(occurrence) = occurrence {
                retained.authored_selection = self.retain_coordinate(occurrence, true)?;
            }
            Ok(self.graph.names.insert(retained))
        }
        fn operand_selection(
            &mut self,
            argument: &source_expression::StaticMachineArgument,
            occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
        ) -> Result<Handle<ProductOperandSelection>, Diagnostic> {
            use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
            if argument.path.is_empty() || !argument.path.iter().any(|name| name.is_source_backed())
            {
                return Ok(Handle::invalid());
            }
            if argument.symbol.is_valid()
                && matches!(
                    self.source.symbols.get(argument.symbol).kind,
                    symbols::SymbolKind::Local
                        | symbols::SymbolKind::Parameter
                        | symbols::SymbolKind::TypeParameter
                        | symbols::SymbolKind::ConformanceParameter
                        | symbols::SymbolKind::MachineParameter
                        | symbols::SymbolKind::PropositionParameter
                        | symbols::SymbolKind::PropositionMachineParameter
                )
            {
                return Ok(Handle::invalid());
            }
            if !argument.symbol.is_valid()
                && argument.application.is_none()
                && argument.evidence_projection.is_none()
                && let [name] = argument.path.as_ref()
                && application_identity::const_value::boolean_literal_spelling(name.as_str())
                    .is_some()
            {
                return Ok(Handle::invalid());
            }
            let occurrence = argument.authored_selection.ok_or_else(|| {
                Diagnostic::error(
                    "original static input has no exact argument selection attachment",
                )
            })?;
            if !occurrences.contains(&occurrence) {
                return Err(Diagnostic::error(
                    "static input attachment belongs to another original call",
                ));
            }
            let selection = self
                .source
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or_else(|| {
                    Diagnostic::error("static input attachment has no current ledger row")
                })?;
            if !matches!(selection.kind(), Kind::StaticArgument | Kind::Conformance) {
                return Err(Diagnostic::error(
                    "static input attachment has another selection kind",
                ));
            }
            let selection = self.retain_coordinate(occurrence, false)?;
            self.inputs
                .last_mut()
                .expect("retained static input row")
                .resolved_target = argument.authored_selection_target;
            Ok(selection)
        }
        fn declaration(&self, symbol: SymbolHandle) -> Option<source_text::SourceSpan> {
            symbol
                .is_valid()
                .then(|| self.source.symbols.symbol_provenance_source_span(symbol))
                .flatten()
        }
        fn named(&self, name: &DiagnosticName, symbol: SymbolHandle) -> ProductOperandName {
            ProductOperandName {
                authored_selection: Handle::invalid(),
                text: name.as_str().to_owned(),
                source_span: name.source_span(),
                declaration: self.declaration(symbol),
                builtin_type: symbol
                    .is_valid()
                    .then(|| self.source.symbols.builtin_type_atom(symbol))
                    .flatten(),
                builtin_function: symbol
                    .is_valid()
                    .then(|| self.source.symbols.builtin_function_for_symbol(symbol))
                    .flatten(),
            }
        }
        fn name(
            &mut self,
            name: &DiagnosticName,
            symbol: SymbolHandle,
        ) -> Handle<ProductOperandName> {
            let value = self.named(name, symbol);
            self.graph.names.insert(value)
        }
        fn names(
            &mut self,
            names: &[DiagnosticName],
            last_symbol: SymbolHandle,
        ) -> HandleSpan<ProductOperandName> {
            let names = names
                .iter()
                .enumerate()
                .map(|(index, name)| {
                    self.named(
                        name,
                        if index + 1 == names.len() {
                            last_symbol
                        } else {
                            SymbolHandle::invalid()
                        },
                    )
                })
                .collect::<Vec<_>>();
            self.graph.names.insert_many(names)
        }
        fn operand(
            &mut self,
            argument: &source_expression::StaticMachineArgument,
            occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
            descriptor: bool,
        ) -> Result<Handle<ProductStaticOperand>, Diagnostic> {
            let path = self.names(&argument.path, argument.symbol);
            let structural_type = if argument.type_reference.is_valid() {
                self.ty_handle(argument.type_reference)?
            } else {
                Handle::invalid()
            };
            let application = if let Some(application) = &argument.application {
                let source = self.source;
                let lifetimes =
                    self.names(&application.lifetime_arguments, SymbolHandle::invalid());
                let arguments = application
                    .arguments
                    .iter()
                    .map(|argument| self.operand(argument, occurrences, false))
                    .collect::<Result<Vec<_>, _>>()?;
                let arguments = self.graph.static_arguments.insert_many(arguments);
                let member = if application.member.is_valid() {
                    let member = resolved_expressions(source)
                        .static_member(application.member)
                        .ok_or_else(|| {
                            Diagnostic::error("designated operand has a foreign member handle")
                        })?;
                    self.operand(member, occurrences, false)?
                } else {
                    Handle::invalid()
                };
                self.graph.applications.insert(ProductStaticApplication {
                    lifetimes,
                    arguments,
                    member,
                })
            } else {
                Handle::invalid()
            };
            let projection = argument.evidence_projection.as_ref().map(|projection| {
                (
                    self.name(&projection.term, SymbolHandle::invalid()),
                    self.name(&projection.member, SymbolHandle::invalid()),
                )
            });
            let authored_selection = if descriptor {
                Handle::invalid()
            } else {
                self.operand_selection(argument, occurrences)?
            };
            Ok(self.graph.operands.insert(ProductStaticOperand {
                authored_selection,
                path,
                application,
                structural_type,
                integer: argument.const_literal.clone(),
                projection,
                declaration: self.declaration(argument.symbol),
            }))
        }
        fn ty_handle(
            &mut self,
            handle: Handle<source_types::TypeReference>,
        ) -> Result<Handle<ProductOperandType>, Diagnostic> {
            let source = self.source;
            self.ty(source.child_type_reference(handle))
        }
        fn types(
            &mut self,
            span: HandleSpan<source_types::TypeReference>,
        ) -> Result<HandleSpan<Handle<ProductOperandType>>, Diagnostic> {
            let source = self.source;
            let values = source
                .child_type_references(span)
                .iter()
                .map(|reference| self.ty(reference))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(self.graph.type_arguments.insert_many(values))
        }
        fn ty(
            &mut self,
            reference: &source_types::TypeReference,
        ) -> Result<Handle<ProductOperandType>, Diagnostic> {
            use source_types::TypeReference as Source;
            let source = self.source;
            let value = match reference {
            Source::Unit => ProductOperandType::Unit,
            Source::Named { name, symbol, .. } => {
                ProductOperandType::Named(self.type_name(name, *symbol, crate::declaration_selection::AuthoredDeclarationSelectionKind::TypeReference)?)
            }
            Source::Generic(value) => ProductOperandType::Generic {
                name: self.type_name(&value.base_name, value.base_symbol, crate::declaration_selection::AuthoredDeclarationSelectionKind::TypeReference)?,
                lifetimes: self.names(&value.lifetime_arguments, SymbolHandle::invalid()),
                arguments: self.types(value.arguments)?,
            },
            Source::Reference(value) => ProductOperandType::Reference {
                referee: self.ty_handle(value.referee)?,
                access: value.access,
                lifetime: value
                    .lifetime
                    .as_ref()
                    .map(|name| self.name(name, SymbolHandle::invalid())),
            },
            Source::Slice(value) => ProductOperandType::Slice(self.ty_handle(value.element_type)?),
            Source::FixedArray(value) => ProductOperandType::Array {
                element: self.ty_handle(value.element_type)?,
                length: match &value.length {
                    source_types::FixedArrayLength::Literal(value) => {
                        ProductArrayLength::Literal(*value)
                    }
                    source_types::FixedArrayLength::Expression(value) => {
                        ProductArrayLength::Expression(self.ty_handle(*value)?)
                    }
                    source_types::FixedArrayLength::ConstParameter { symbol, name } => {
                        ProductArrayLength::Parameter(self.type_name(name, *symbol, crate::declaration_selection::AuthoredDeclarationSelectionKind::StaticPathSegment)?)
                    }
                    source_types::FixedArrayLength::ConstCall { machine, name } => {
                        ProductArrayLength::Call(self.type_name(name, *machine, crate::declaration_selection::AuthoredDeclarationSelectionKind::StaticPathSegment)?)
                    }
                },
            },
            Source::Constrained(value) => {
                let base = self.ty_handle(value.base_type)?;
                let constraints = type_constraints(source).span_or_empty(value.constraints).iter().map(|constraint| self.constraint(constraint)).collect::<Result<Vec<_>, _>>()?;
                ProductOperandType::Constrained {
                    base,
                    constraints: self.graph.constraints.insert_many(constraints),
                }
            }
            Source::ConstExpression(value) => {
                ProductOperandType::ConstExpression(self.expression(value.expression)?)
            }
            Source::Callable { .. } => {
                return Err(Diagnostic::error("captured Product static type cannot yet retain a complete scoped callable contract"));
            }
            Source::AliasUse { application, declaration_source, .. } => {
                let (declaration, name) = match application.as_ref() {
                    Source::Named { symbol, name, .. } => (*symbol, name),
                    Source::Generic(generic) => (generic.base_symbol, &generic.base_name),
                    _ => return Err(Diagnostic::error("captured Product alias lost its written type application")),
                };
                crate::types::type_reference::alias_uses::check_declaration(
                    source, declaration, *declaration_source, name.source_span(),
                )?;
                // Product formation checks the written arguments and substitutes the
                // selected alias's own expansion in its declaring scope.
                return self.ty(application);
            }
        };
            Ok(self.graph.types.insert(value))
        }
        fn constraint(
            &mut self,
            value: &source_types::TypeConstraint,
        ) -> Result<ProductOperandConstraint, Diagnostic> {
            Ok(match value {
                source_types::TypeConstraint::Named(name) => {
                    ProductOperandConstraint::Named(self.name(name, SymbolHandle::invalid()))
                }
                source_types::TypeConstraint::ArithmeticDomain(policy) => {
                    ProductOperandConstraint::Arithmetic(*policy)
                }
                source_types::TypeConstraint::Domain(value) => ProductOperandConstraint::Domain {
                    name: self.type_name(
                        &value.name,
                        SymbolHandle::invalid(),
                        crate::declaration_selection::AuthoredDeclarationSelectionKind::DomainMembership,
                    )?,
                    arguments: self.types(value.arguments)?,
                },
            })
        }
        fn expression_span(
            &mut self,
            span: HandleSpan<source_expression::ExpressionHandle>,
        ) -> Result<HandleSpan<Handle<ProductOperandExpression>>, Diagnostic> {
            let source = self.source;
            let values = resolved_expressions(source)
                .expression_handles(span)
                .iter()
                .map(|value| self.expression(*value))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(self.graph.expression_arguments.insert_many(values))
        }
        fn capture_subject(
            &mut self,
            capture: Handle<source_expression::MatchSubjectCapture>,
        ) -> Result<Handle<ProductMatchSubject>, Diagnostic> {
            if let Some((_, value)) = self
                .captures
                .iter()
                .find(|(original, _)| *original == capture)
            {
                return Ok(*value);
            }
            let subject = resolved_expressions(self.source)
                .match_subject(capture)
                .subject;
            let subject = self.expression(subject)?;
            let value = self
                .graph
                .match_subjects
                .insert(ProductMatchSubject { subject });
            self.captures.push((capture, value));
            Ok(value)
        }
        fn expression_selections(
            &mut self,
            expression: source_expression::ExpressionHandle,
        ) -> Result<HandleSpan<ProductOperandSelection>, Diagnostic> {
            let source = self.source;
            let ledger = source.authored_declaration_selections();
            let mut selections = Vec::new();
            for occurrence in
                resolved_expressions(source).authored_selection_occurrences(expression)
            {
                let selection = ledger.get(occurrence).ok_or_else(|| {
                    Diagnostic::error(
                        "designated source expression retains an unknown authored selection",
                    )
                    .with_source_span(source.tables.bodies.expressions.source_span(expression))
                })?;
                let retained = self
                    .typed
                    .authored_declaration_selections()
                    .get(occurrence)
                    .ok_or_else(|| {
                        Diagnostic::error("captured expression lost its typed selection occurrence")
                    })?;
                self.inputs
                    .push(crate::source_state::expression::BuildSelectionInput {
                        occurrence,
                        argument_ordinal: self.argument_ordinal,
                        resolved_target: retained
                            .target()
                            .as_resolved()
                            .map(|target| target.selected_symbol()),
                        target: retained.target(),
                    });
                selections.push(ProductOperandSelection {
                    source_span: selection.source_span(),
                    exposure: selection.exposure(),
                    kind: Some(selection.kind()),
                });
            }
            Ok(self.graph.selections.insert_many(selections))
        }

        fn expression(
            &mut self,
            expression: source_expression::ExpressionHandle,
        ) -> Result<Handle<ProductOperandExpression>, Diagnostic> {
            if !expression.is_valid() {
                return Ok(Handle::invalid());
            }
            if let Some((_, value)) = self
                .expressions
                .iter()
                .find(|(original, _)| *original == expression)
            {
                return Ok(*value);
            }
            let source = self.source;
            let span = source.tables.bodies.expressions.source_span(expression);
            if self.active.contains(&expression) {
                return Err(Diagnostic::error(
                    "designated static operand has a cyclic source expression",
                )
                .with_source_span(span));
            }
            self.active.push(expression);
            use source_expression::ExpressionNode as Source;
            let kind = match source.tables.bodies.expressions.expression(expression) {
                Source::Integer(value) => ProductExpressionKind::Integer(value.clone()),
                Source::Float(value) => ProductExpressionKind::Float(value.clone()),
                Source::UndeterminedNaN(value) => ProductExpressionKind::UndeterminedNaN(*value),
                Source::Boolean(value) => ProductExpressionKind::Boolean(*value),
                Source::String(value) => ProductExpressionKind::Text(value.to_vec()),
                Source::Name(value) => ProductExpressionKind::Name(self.names(
                    resolved_expressions(source).name_path_members(value.members),
                    value.symbol,
                )),
                Source::ArrayLiteral(values) => {
                    ProductExpressionKind::Array(self.expression_span(*values)?)
                }
                Source::Binary(value) => ProductExpressionKind::Binary {
                    left: self.expression(value.left)?,
                    operator: binary(value.operator),
                    right: self.expression(value.right)?,
                },
                Source::Unary(value) => ProductExpressionKind::Unary {
                    operand: self.expression(value.operand)?,
                    operator: match value.operator {
                        source_expression::UnaryOperator::BitwiseNot => {
                            ProductUnaryOperator::BitwiseNot
                        }
                        source_expression::UnaryOperator::Dereference => {
                            ProductUnaryOperator::Dereference
                        }
                        source_expression::UnaryOperator::LogicalNot => {
                            ProductUnaryOperator::LogicalNot
                        }
                    },
                },
                Source::Member(value) => ProductExpressionKind::Member {
                    receiver: self.expression(value.receiver)?,
                    member: self.name(&value.member, value.member_symbol),
                },
                Source::Indexed(value) => ProductExpressionKind::Indexed {
                    receiver: self.expression(value.collection)?,
                    index: self.expression(value.index)?,
                },
                Source::Borrow(value) => ProductExpressionKind::Borrow {
                    target: self.expression(value.target)?,
                    access: value.access,
                },
                Source::Atomic(value) => ProductExpressionKind::Atomic {
                    value: self.expression(value.value)?,
                    result: self.expression(value.result)?,
                    ordering: value.ordering,
                    result_custody: value.result_custody,
                },
                Source::Range(value) => ProductExpressionKind::Range {
                    start: self.expression(value.start)?,
                    end: self.expression(value.end)?,
                    inclusive: value.end_inclusive,
                },
                Source::Membership(value) => ProductExpressionKind::Membership {
                    value: self.expression(value.value)?,
                    domain: self.names(
                        resolved_expressions(source).name_path_members(value.domain),
                        value.domain_symbol,
                    ),
                    declaration: self.declaration(value.domain_symbol),
                    case_type: self.declaration(value.case_type_symbol),
                    case: self.declaration(value.case_symbol),
                },
                Source::ZeroValue(value) => {
                    ProductExpressionKind::ZeroValue(self.ty_handle(*value)?)
                }
                Source::TypeExpression(value) => {
                    ProductExpressionKind::TypeExpression(self.ty_handle(*value)?)
                }
                Source::Call(value) => {
                    let receiver = self.expression(value.receiver)?;
                    let target = self.name(&value.target, value.target_symbol);
                    let owner = if value.requirement_application.is_valid() {
                        self.ty_handle(value.requirement_application)?
                    } else {
                        Handle::invalid()
                    };
                    let static_arguments = value
                        .machine_arguments
                        .iter()
                        .map(|value| {
                            self.operand(
                                value,
                                &resolved_expressions(source)
                                    .authored_selection_occurrences(expression)
                                    .collect::<Vec<_>>(),
                                false,
                            )
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    let static_arguments =
                        self.graph.static_arguments.insert_many(static_arguments);
                    let arguments = self.expression_span(value.arguments)?;
                    let evidence = self.names(&value.evidence_arguments, SymbolHandle::invalid());
                    ProductExpressionKind::Call {
                        receiver,
                        target,
                        owner,
                        static_arguments,
                        arguments,
                        evidence,
                        acknowledgement: value.operational_acknowledgement,
                    }
                }
                Source::Cast(value) => ProductExpressionKind::Cast {
                    value: self.expression(value.value)?,
                    target: self.ty_handle(value.target_type)?,
                    policy: value.domain,
                    domain: self.names(
                        resolved_expressions(source).name_path_members(value.semantic_domain),
                        value.semantic_domain_symbol,
                    ),
                    domain_arguments: self.types(value.semantic_domain_arguments)?,
                    form: value.form,
                },
                Source::StructLiteral(value) => {
                    let name = self.name(&value.type_name, value.type_symbol);
                    let case = value
                        .case_name
                        .as_ref()
                        .map(|name| self.name(name, value.case_symbol.unwrap_or_default()));
                    let fields = resolved_expressions(source)
                        .struct_fields(value.fields)
                        .iter()
                        .map(|field| {
                            Ok(ProductOperandField {
                                name: self.name(&field.name, field.field_symbol),
                                value: self.expression(field.value)?,
                            })
                        })
                        .collect::<Result<Vec<_>, Diagnostic>>()?;
                    ProductExpressionKind::Record {
                        zero_omitted_fields: value.zero_omitted_fields,
                        name,
                        case,
                        fields: self.graph.fields.insert_many(fields),
                    }
                }
                Source::SavedSubject(value) => ProductExpressionKind::SavedSubject {
                    component: value.component,
                    capture: self.capture_subject(value.capture)?,
                    pattern_head: self.expression(value.pattern_head)?,
                },
                Source::Block(_) => {
                    return Err(Diagnostic::error(
                        "a block value cannot be a designated static operand",
                    )
                    .with_source_span(span));
                }
                Source::Match(value) => {
                    let table = resolved_expressions(source);
                    if table.match_captures(*value).is_empty() {
                        return Err(Diagnostic::error(
                            "a match without a subject cannot be a designated static operand",
                        )
                        .with_source_span(span));
                    }
                    let captures = table
                        .match_captures(*value)
                        .iter()
                        .map(|&capture| self.capture_subject(capture))
                        .collect::<Result<Vec<_>, _>>()?;
                    let subjects = self.graph.match_captures.insert_many(captures);
                    let arms = resolved_expressions(source)
                        .match_arms(value.arms)
                        .iter()
                        .map(|arm| {
                            let patterns = table
                                .match_patterns(arm.patterns)
                                .iter()
                                .map(|&pattern| self.pattern(pattern))
                                .collect::<Result<Vec<_>, _>>()?;
                            Ok(ProductMatchArm {
                                patterns: self.graph.match_patterns.insert_many(patterns),
                                guard: self.expression(arm.guard)?,
                                value: self.expression(arm.value)?,
                                source_span: arm.source_span,
                            })
                        })
                        .collect::<Result<Vec<_>, Diagnostic>>()?;
                    ProductExpressionKind::Match {
                        subjects,
                        arms: self.graph.match_arms.insert_many(arms),
                    }
                }
            };
            let authored_selections = self.expression_selections(expression)?;
            let value = self.graph.expressions.insert(ProductOperandExpression {
                source_span: span,
                authored_selections,
                kind,
            });
            self.active.pop();
            self.expressions.push((expression, value));
            Ok(value)
        }
        fn pattern(
            &mut self,
            pattern: source_expression::MatchPattern,
        ) -> Result<ProductMatchPattern, Diagnostic> {
            let source = self.source;
            Ok(match pattern {
                source_expression::MatchPattern::Wildcard => ProductMatchPattern::Wildcard,
                source_expression::MatchPattern::Value(value) => {
                    ProductMatchPattern::Value(self.expression(value)?)
                }
                source_expression::MatchPattern::Destructure(value)
                    if value.subject_binding.is_valid() =>
                {
                    ProductMatchPattern::Wildcard
                }
                source_expression::MatchPattern::Destructure(value) => {
                    let head = self.expression(value.head)?;
                    let fields = resolved_expressions(source)
                        .match_fields(value.fields)
                        .iter()
                        .map(|field| {
                            Ok(ProductMatchField {
                                component: field.component,
                                member: self.name(&field.member, field.field_symbol),
                                action: match &field.action {
                                    source_expression::MatchFieldAction::Bind(name) => {
                                        ProductMatchFieldAction::Bind(
                                            self.name(name, SymbolHandle::invalid()),
                                        )
                                    }
                                    source_expression::MatchFieldAction::Equal(value) => {
                                        ProductMatchFieldAction::Equal(self.expression(*value)?)
                                    }
                                    source_expression::MatchFieldAction::Waive => {
                                        ProductMatchFieldAction::Waive
                                    }
                                },
                            })
                        })
                        .collect::<Result<Vec<_>, Diagnostic>>()?;
                    let fields = self.graph.match_fields.insert_many(fields);
                    let selectors = resolved_expressions(source)
                        .match_proof_selectors(value.proof_selectors)
                        .iter()
                        .map(|selector| ProductProofSelector {
                            output: self.name(&selector.output_field, SymbolHandle::invalid()),
                            binding: self.name(&selector.binding, SymbolHandle::invalid()),
                        })
                        .collect::<Vec<_>>();
                    ProductMatchPattern::Destructure {
                        head,
                        fields,
                        has_rest: value.has_rest,
                        guard: self.expression(value.guard)?,
                        condition: self.expression(value.condition)?,
                        proof_selectors: self.graph.proof_selectors.insert_many(selectors),
                    }
                }
            })
        }
    }
    fn binary(value: source_expression::BinaryOperator) -> ProductBinaryOperator {
        use source_expression::BinaryOperator as Source;
        match value {
            Source::Add => ProductBinaryOperator::Add,
            Source::And => ProductBinaryOperator::And,
            Source::BitwiseAnd => ProductBinaryOperator::BitwiseAnd,
            Source::BitwiseOr => ProductBinaryOperator::BitwiseOr,
            Source::BitwiseXor => ProductBinaryOperator::BitwiseXor,
            Source::Divide => ProductBinaryOperator::Divide,
            Source::Equal => ProductBinaryOperator::Equal,
            Source::Greater => ProductBinaryOperator::Greater,
            Source::GreaterOrEqual => ProductBinaryOperator::GreaterOrEqual,
            Source::Less => ProductBinaryOperator::Less,
            Source::LessOrEqual => ProductBinaryOperator::LessOrEqual,
            Source::Modulo => ProductBinaryOperator::Modulo,
            Source::Multiply => ProductBinaryOperator::Multiply,
            Source::NotEqual => ProductBinaryOperator::NotEqual,
            Source::Or => ProductBinaryOperator::Or,
            Source::ShiftLeft => ProductBinaryOperator::ShiftLeft,
            Source::ShiftRight => ProductBinaryOperator::ShiftRight,
            Source::Subtract => ProductBinaryOperator::Subtract,
        }
    }
}

pub(crate) mod construction_destinations {
    use crate::expressions::operand_owners::CohortOperandOwners;
    use crate::source_state::TypedTrees;
    use crate::source_state::deferred_refusals::DeferredRequest;
    use crate::source_state::expression::{
        ExpressionHandle, ExpressionNode, StaticMachineArgument,
    };
    use crate::source_state::statement::{StatementNode, TransitionTargetNode};
    use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
    use crate::tables::{expression_table, expression_table_mut};
    use crate::types::typing_queries::selected_construction_field_type;
    use diagnostics::Diagnostic;
    use symbols::SymbolHandle;

    struct ConstructionCall {
        target: SymbolHandle,
        runtime_contract:
            Option<crate::source_state::callable_values::RuntimeCallableContractHandle>,
        static_arguments: Vec<StaticMachineArgument>,
        arguments: Vec<ExpressionHandle>,
    }

    #[cfg(test)]
    pub(crate) fn prepare(
        source: &crate::source_resolved::SymbolResolvedTrees,
        program: &mut TypedTrees,
        expression_frontier: usize,
        machine_frontier: usize,
        completed_machines: &[SymbolHandle],
    ) -> Result<Vec<TypeReferenceHandle>, Diagnostic> {
        let mut cohort =
            crate::lowerer::TypingCohort::for_machines(machine_frontier, completed_machines);
        cohort.typed_expressions = expression_frontier;
        let mut owners = CohortOperandOwners::full(program);
        prepare_in_cohort(source, program, &cohort, &mut owners, true)
    }

    pub(crate) fn prepare_in_cohort(
        source: &crate::source_resolved::SymbolResolvedTrees,
        program: &mut TypedTrees,
        cohort: &crate::lowerer::TypingCohort<'_>,
        owners: &mut CohortOperandOwners,
        final_pass: bool,
    ) -> Result<Vec<TypeReferenceHandle>, Diagnostic> {
        let mut completed = cohort
            .completed_machines
            .iter()
            .map(|symbol| crate::lowerer::symbol_key(*symbol))
            .collect::<Vec<_>>();
        completed.sort_unstable();
        prepare_inner(
            source,
            program,
            cohort,
            cohort.typed_expressions,
            cohort.typed_machines,
            &completed,
            owners,
            final_pass,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn prepare_inner(
        source: &crate::source_resolved::SymbolResolvedTrees,
        program: &mut TypedTrees,
        cohort: &crate::lowerer::TypingCohort<'_>,
        expression_frontier: usize,
        machine_frontier: usize,
        completed: &[(u32, u32)],
        owners: &mut CohortOperandOwners,
        final_pass: bool,
    ) -> Result<Vec<TypeReferenceHandle>, Diagnostic> {
        let mut destinations = Vec::<(ExpressionHandle, TypeReferenceHandle, SymbolHandle)>::new();
        let mut calls = Vec::new();
        let mut constructors = Vec::new();
        let mut result_calls = Vec::new();
        let mut inferred_locals = Vec::new();
        let mut unlanded = Vec::new();
        let mut pending_destinations = Vec::new();
        // Values this pass cannot land, each with the request its holder
        // carries instead (`defer_to_holders`).
        let mut deferred = Vec::<(ExpressionHandle, DeferredRequest)>::new();

        for (handle, expression) in program
            .expression_table
            .iter_expressions_from(expression_frontier + 1)
        {
            match expression {
                ExpressionNode::StructLiteral(_) => constructors.push(handle),
                ExpressionNode::Call(call) => {
                    result_calls.push(handle);
                    let arguments = program.expression_table.expression_handles(call.arguments);
                    if let Some(definition) = program
                        .mathematical_definitions()
                        .iter()
                        .find(|definition| definition.symbol == call.target_symbol)
                    {
                        let formals = program.mathematical_parameters(definition.parameters);
                        for (at, &argument) in arguments.iter().enumerate() {
                            if !needs_destination(program, argument) {
                                continue;
                            }
                            if definition.binders.is_empty()
                                && let Some(formal) = formals.get(at)
                                && program.mathematical_types.is_valid(formal.ty)
                                && let crate::source_state::mathematical::MathematicalType::Ordinary(
                                    ty,
                                ) = program.mathematical_type(formal.ty)
                                && program.contains_type_reference(*ty)
                            {
                                destinations.push((argument, *ty, definition.symbol));
                                continue;
                            }
                            // A mathematical call with a known result can be
                            // checked at the dependent formal by stage 05.
                            if !matches!(program.expression_table.expression(argument),
                                ExpressionNode::Call(actual)
                                if program.symbols.fixed_core_declaration_for_symbol(actual.target_symbol)
                                    == Some(symbols::FixedCoreDeclaration::Identity)
                                    || (program.symbols.symbols().nodes().is_valid(actual.target_symbol)
                                        && matches!(program.symbols.get(actual.target_symbol).kind,
                                            symbols::SymbolKind::MathematicalDefinition | symbols::SymbolKind::Proposition)))
                            {
                                deferred
                                    .push((argument, DeferredRequest::MathematicalCallDestination));
                            }
                        }
                        continue;
                    }
                    collect_call_destinations(
                        program,
                        call.target_symbol,
                        call.runtime_call.map(|binding| binding.contract),
                        &call.machine_arguments,
                        arguments,
                        &mut calls,
                    );
                }
                _ => {}
            }
        }

        for (ordinal, machine) in program.machines().iter().enumerate() {
            if ordinal < machine_frontier
                && completed
                    .binary_search(&crate::lowerer::symbol_key(machine.symbol))
                    .is_err()
            {
                continue;
            }
            for owned in program.machine_owned_data(machine) {
                if owned.initial_value.is_valid() && owned.type_reference.is_valid() {
                    destinations.push((owned.initial_value, owned.type_reference, machine.symbol));
                }
            }
            for state in program.machine_states(machine) {
                let state_result = state.statement_nodes.handles().last();
                for statement in program.body_statement_handles(state.statement_nodes) {
                    match program.statement_table.statement(statement) {
                        StatementNode::Assembly(_) => {}
                        StatementNode::LocalData(local)
                            if local.initial_value.is_valid()
                                && local.type_reference.is_valid() =>
                        {
                            destinations.push((
                                local.initial_value,
                                local.type_reference,
                                machine.symbol,
                            ));
                        }
                        StatementNode::LocalData(local)
                            if local.type_is_inferred
                                && local.initial_value.is_valid()
                                && local.role.has_ordinary_initializer() =>
                        {
                            inferred_locals.push((
                                statement,
                                machine.symbol,
                                state.symbol,
                                local.initial_value,
                            ));
                        }
                        StatementNode::Assignment(assignment) => {
                            if needs_destination(program, assignment.value) {
                                // One declared-place query supplies the exact
                                // constructor application. Bounds, access and
                                // establishment remain lowered judgments.
                                match assigned_place_type(program, state, assignment.target) {
                                    Some(receiving) => destinations.push((
                                        assignment.value,
                                        receiving,
                                        machine.symbol,
                                    )),
                                    None => {
                                        pending_destinations.push(assignment.value);
                                        // A cast can determine the type of a generated local
                                        // between passes. Only the final lookup can refuse it.
                                        if final_pass {
                                            unlanded.push((
                                                machine.symbol,
                                                program
                                                    .expression_table
                                                    .source_span(assignment.value),
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                        StatementNode::Call(call) => collect_call_destinations(
                            program,
                            call.target_symbol,
                            call.runtime_call.map(|binding| binding.contract),
                            &call.machine_arguments,
                            program.statement_table.expression_handles(call.arguments),
                            &mut calls,
                        ),
                        StatementNode::Expression(value)
                            if state.return_type.is_valid() && Some(statement) == state_result =>
                        {
                            destinations.push((*value, state.return_type, machine.symbol));
                        }
                        StatementNode::Transition(transition) => {
                            for target in transition.targets() {
                                match program.statement_table.transition_target(target) {
                                    TransitionTargetNode::Value(value)
                                        if state.return_type.is_valid() =>
                                    {
                                        destinations.push((
                                            *value,
                                            state.return_type,
                                            machine.symbol,
                                        ));
                                    }
                                    TransitionTargetNode::Named {
                                        path, arguments, ..
                                    } => {
                                        collect_call_destinations(
                                            program,
                                            path.symbol,
                                            None,
                                            &[],
                                            program.statement_table.expression_handles(*arguments),
                                            &mut calls,
                                        );
                                    }
                                    TransitionTargetNode::Value(_)
                                    | TransitionTargetNode::Terminal => {}
                                }
                            }
                        }
                        StatementNode::AssemblyFact(_)
                        | StatementNode::Expression(_)
                        | StatementNode::Evaluate { .. }
                        | StatementNode::LocalData(_) => {}
                    }
                }
            }
        }

        // Operator selection can supply an initializer's type only after all
        // declarations are available. Publish each result in statement order
        // so later locals can read the type of an earlier operand.
        for (handle, machine, owner, initializer) in inferred_locals {
            if let Some(reference) =
                crate::types::typing_queries::declared_expression_type(program, owner, initializer)
                && let StatementNode::LocalData(local) =
                    program.statement_table.statement_mut(handle)
            {
                local.type_reference = reference;
                owners.propagate_type_under(program, machine, reference);
            }
        }

        for (machine, source_span) in unlanded {
            program.record_deferred_refusal(
                machine,
                crate::source_state::deferred_refusals::DeferredRequest::AssignmentLiteralDestination,
                source_span,
            );
        }
        for call in calls {
            if !call.target.is_valid() && call.runtime_contract.is_none() {
                pending_destinations.extend(call.arguments);
                continue;
            }
            let binders = if let Some(contract) = call.runtime_contract {
                program
                    .state_signature_type_parameters(
                        &program.runtime_callable_contracts.get(contract).signature,
                    )
                    .to_vec()
            } else {
                program.declaration_type_parameters(call.target).to_vec()
            };
            if binders.len() != call.static_arguments.len() {
                continue;
            }
            let mut substitutions = Vec::with_capacity(binders.len());
            for (binder, argument) in binders.iter().zip(&call.static_arguments) {
                let actual = program
                    .static_operand_type_reference(argument)
                    .map_err(Diagnostic::error)?;
                substitutions.push((binder.symbol, actual));
            }
            let parameters = if let Some(contract) = call.runtime_contract {
                Some(
                    program.state_signature_parameters(
                        &program
                            .declared_callable_contract(contract)
                            .map_err(Diagnostic::error)?
                            .signature,
                    ),
                )
            } else {
                crate::types::typing_queries::call_target_parameters(program, call.target)?
            };
            let Some(parameters) = parameters else {
                if let Some(argument) = call
                    .arguments
                    .iter()
                    .find(|argument| needs_destination(program, **argument))
                {
                    deferred.push((*argument, DeferredRequest::CallParameterSelection));
                }
                continue;
            };
            let required: Vec<_> = parameters
                .iter()
                .map(|parameter| parameter.type_reference)
                .collect();
            for (argument, reference) in call.arguments.into_iter().zip(required) {
                if !needs_destination(program, argument) {
                    continue;
                }
                let reference = if !substitutions.is_empty() {
                    program
                        .apply_callable_type(reference, &substitutions, &[], call.target)
                        .map_err(Diagnostic::error)?
                } else if callee_owns_nominal_lifetimes(program, reference, call.target) {
                    let occurrence = program.type_reference_table.fresh_occurrence(reference);
                    program
                        .type_reference_table
                        .retain_operand_lifetime_owner(occurrence, call.target)
                        .map_err(Diagnostic::error)?;
                    occurrence
                } else {
                    reference
                };
                destinations.push((argument, reference, call.target));
            }
        }
        let (cast_destinations, unselected, mutated_expressions) = if !destinations.is_empty()
            || !constructors.is_empty()
            || !result_calls.is_empty()
        {
            owners.ensure(program, cohort);
            let mut receiving = DestinationPreparation::new(source, owners);
            receiving.mark_pending(program, &pending_destinations);
            for (value, destination, lifetime_owner) in destinations {
                receiving.land_one(program, value, destination, lifetime_owner)?;
            }
            // A child constructor may get its complete application from an
            // enclosing field. Land explicit receiving contexts first; querying
            // every child before its parent would discard that application.
            for value in constructors {
                let position = value.arena_index() as usize;
                if receiving
                    .contexts
                    .get(position)
                    .is_some_and(|contexts| !contexts.known.is_empty())
                {
                    continue;
                }
                let ExpressionNode::StructLiteral(literal) =
                    program.expression_table.expression(value).clone()
                else {
                    continue;
                };
                let known_application = [
                    program
                        .expression_table
                        .construction_required_type_reference(value),
                    program
                        .expression_table
                        .constructed_value_type_reference(value),
                    literal.application_type,
                ]
                .into_iter()
                .any(|reference| reference.is_valid());
                let monomorphic = program
                    .unique_data_definition_by_symbol(literal.type_symbol)
                    .is_some_and(|data| {
                        data.type_parameters.is_empty() && data.generic_instance.is_none()
                    });
                if !known_application && !monomorphic {
                    // Keep the unresolved constructor intact. The checked reader
                    // refuses it if demanded without an exact receiving tuple;
                    // its payload cannot infer a different application here.
                    continue;
                }
                let fields = program
                    .expression_table
                    .struct_fields(literal.fields)
                    .to_vec();
                for field in fields {
                    let Some(field_type) =
                        selected_field_type(program, value, &literal, field.field_symbol)
                    else {
                        receiving.unselected.push(value);
                        break;
                    };
                    receiving.land_one(program, field.value, field_type, literal.type_symbol)?;
                }
            }
            receiving.complete_unreceived_calls(program, &result_calls)?;
            (
                receiving.cast_destinations,
                receiving.unselected,
                receiving.mutated_expressions,
            )
        } else {
            (Vec::new(), Vec::new(), Vec::new())
        };
        owners.propagate_expressions(program, mutated_expressions);
        owners.sync_applications(program);
        deferred.extend(
            unselected
                .into_iter()
                .map(|constructor| (constructor, DeferredRequest::ConstructorFieldSelection)),
        );
        if final_pass {
            defer_to_holders(program, cohort, owners, deferred)?;
        }
        Ok(cast_destinations)
    }

    /// The type a constructor's field is built at, or `None` when typing does
    /// not select it. The usual reason is a constructor of generic data
    /// applied at arguments: its fields have the types of that application,
    /// which exists once the data is specialized, and typing specializes
    /// nothing.
    fn selected_field_type(
        program: &TypedTrees,
        constructor: ExpressionHandle,
        literal: &crate::source_state::expression::TableStructLiteral,
        field: SymbolHandle,
    ) -> Option<TypeReferenceHandle> {
        selected_construction_field_type(program, constructor, literal, field).ok()
    }

    /// Records each value this pass could not land on the declaration that
    /// holds it, under the request that names why. This pass sees the
    /// program with every bundled library, so a value in a declaration the
    /// program never reaches must not stop the program; the value keeps the
    /// form it was written with, and its declaration is refused where it is
    /// demanded. One that no declaration owns has no reader to raise it and
    /// refuses here.
    fn defer_to_holders(
        program: &mut TypedTrees,
        cohort: &crate::lowerer::TypingCohort<'_>,
        owners: &mut CohortOperandOwners,
        deferred: Vec<(ExpressionHandle, DeferredRequest)>,
    ) -> Result<(), Diagnostic> {
        if deferred.is_empty() {
            return Ok(());
        }
        owners.ensure(program, cohort);
        let mut rows = Vec::new();
        for (value, request) in deferred {
            let source_span = program.expression_table.source_span(value);
            let before = rows.len();
            rows.extend(
                owners
                    .expression_owners(value)
                    .filter(|owner| owner.is_valid())
                    .map(|owner| (owner, request, source_span)),
            );
            if rows.len() == before {
                return Err(Diagnostic::error(format!(
                    "no product route yet: a value outside every declaration, {}",
                    request.construct()
                ))
                .with_source_span(source_span));
            }
        }
        for (owner, request, source_span) in rows {
            program.record_deferred_refusal(owner, request, source_span);
        }
        Ok(())
    }

    fn assigned_place_type(
        program: &TypedTrees,
        state: &crate::source_state::state::State,
        target: ExpressionHandle,
    ) -> Option<TypeReferenceHandle> {
        let declared =
            crate::types::typing_queries::declared_place_type(program, state, target).ok()?;
        let mut carrier = declared;
        while let TypeReferenceNode::Constrained { base_type, .. } =
            program.type_reference_table.type_reference(carrier)
        {
            carrier = *base_type;
        }
        // A literal written through a reference binding is built at its
        // referent's type. A projected field instead replaces the value
        // stored there, including a reference descriptor. Slice views also
        // retain their descriptor type. This supplies only the constructor's
        // carrier; the assignment reader still checks write access and the
        // destination's complete qualification.
        let binding = matches!(program.expression_table.expression(target),
            ExpressionNode::Name(path)
                if program.expression_table.name_path_members(path.members).len() == 1);
        match program.type_reference_table.type_reference(carrier) {
            TypeReferenceNode::Reference { referee, .. }
                if binding
                    && !matches!(
                        program.type_reference_table.type_reference(
                            program
                                .type_reference_table
                                .unconstrained_type_reference(*referee)
                        ),
                        TypeReferenceNode::Slice { .. }
                    ) =>
            {
                Some(*referee)
            }
            _ => Some(declared),
        }
    }

    fn collect_call_destinations(
        program: &TypedTrees,
        target_symbol: SymbolHandle,
        runtime_contract: Option<
            crate::source_state::callable_values::RuntimeCallableContractHandle,
        >,
        static_arguments: &[StaticMachineArgument],
        arguments: &[ExpressionHandle],
        calls: &mut Vec<ConstructionCall>,
    ) {
        // Compiler operations have their own operand rules, not a declared
        // machine parameter list. Their typing and admission checks still
        // validate the operands; asking here would reject embed(old(value))
        // before those checks can interpret its nested call.
        if program
            .symbols
            .builtin_function_for_symbol(target_symbol)
            .is_some()
        {
            return;
        }
        if !arguments
            .iter()
            .any(|argument| needs_destination(program, *argument))
        {
            return;
        }
        calls.push(ConstructionCall {
            target: target_symbol,
            runtime_contract,
            static_arguments: static_arguments.to_vec(),
            arguments: arguments.to_vec(),
        });
    }

    fn needs_destination(program: &TypedTrees, value: ExpressionHandle) -> bool {
        value.is_valid()
            && match program.expression_table.expression(value) {
                ExpressionNode::Name(_) => {
                    crate::expressions::runtime_callables::named_value_needs_destination(
                        program, value,
                    )
                }
                ExpressionNode::MachineValue(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::String(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Match(_) => true,
                // A block delivers its final value.
                ExpressionNode::Block(block) => needs_destination(program, block.tail),
                ExpressionNode::Cast(cast) => cast.form.entry().is_some(),
                _ => false,
            }
    }

    /// An array literal's receiving carrier and element type. This is the
    /// common type-formation question for a possible call and a selected
    /// constructor destination; it does not land elements or prove domains.
    pub(crate) fn array_literal_destination(
        program: &TypedTrees,
        value: ExpressionHandle,
        mut destination: TypeReferenceHandle,
    ) -> Option<(TypeReferenceHandle, TypeReferenceHandle)> {
        if !program.expression_table.expression_is_valid(value)
            || !matches!(
                program.expression_table.expression(value),
                ExpressionNode::ArrayLiteral(_)
            )
        {
            return None;
        }
        for _ in 0..program.type_reference_table.type_reference_count() {
            if !program
                .type_reference_table
                .contains_type_reference(destination)
            {
                return None;
            }
            match program.type_reference_table.type_reference(destination) {
                TypeReferenceNode::Constrained { base_type, .. } => destination = *base_type,
                TypeReferenceNode::FixedArray { element_type, .. }
                | TypeReferenceNode::Slice { element_type } => {
                    return program
                        .type_reference_table
                        .contains_type_reference(*element_type)
                        .then_some((destination, *element_type));
                }
                _ => return None,
            }
        }
        None
    }

    #[derive(Default)]
    struct ReceivingContexts {
        pending: bool,
        known: Vec<(TypeReferenceHandle, SymbolHandle)>,
    }

    struct DestinationPreparation<'a> {
        calls: crate::declarations::constructor_applications::CallResultSelections<'a>,
        cast_destinations: Vec<TypeReferenceHandle>,
        contexts: Vec<ReceivingContexts>,
        unselected: Vec<ExpressionHandle>,
        mutated_expressions: Vec<ExpressionHandle>,
    }

    impl<'a> DestinationPreparation<'a> {
        fn new(
            source: &'a crate::source_resolved::SymbolResolvedTrees,
            owners: &'a crate::expressions::operand_owners::CohortOperandOwners,
        ) -> Self {
            Self {
                calls: crate::declarations::constructor_applications::CallResultSelections::new(
                    source, owners,
                ),
                cast_destinations: Vec::new(),
                contexts: Vec::new(),
                unselected: Vec::new(),
                mutated_expressions: Vec::new(),
            }
        }
        fn mark_pending(&mut self, program: &TypedTrees, roots: &[ExpressionHandle]) {
            use crate::source_state::references::{TypedReferences, visit_expression};
            struct Pending<'a> {
                program: &'a TypedTrees,
                contexts: &'a mut Vec<ReceivingContexts>,
                seen: Vec<bool>,
            }
            impl Extend<SymbolHandle> for Pending<'_> {
                fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, _: T) {}
            }
            impl TypedReferences for Pending<'_> {
                fn derived_declaration_references(&self) -> bool {
                    false
                }
                fn expression(&mut self, value: ExpressionHandle) -> bool {
                    let index = value.arena_index() as usize;
                    if self.seen.len() <= index {
                        self.seen.resize(index + 1, false);
                    }
                    if std::mem::replace(&mut self.seen[index], true) {
                        return false;
                    }
                    if self.program.expression_table.call_node(value).is_some() {
                        if self.contexts.len() <= index {
                            self.contexts
                                .resize_with(index + 1, ReceivingContexts::default);
                        }
                        self.contexts[index].pending = true;
                    }
                    true
                }
            }
            let mut pending = Pending {
                program,
                contexts: &mut self.contexts,
                seen: Vec::new(),
            };
            for root in roots {
                visit_expression(program, &mut pending, *root);
            }
        }

        fn complete_unreceived_calls(
            &mut self,
            program: &mut TypedTrees,
            calls: &[ExpressionHandle],
        ) -> Result<(), Diagnostic> {
            // An explicit receiving occurrence can be pending while a cast on
            // its place settles. It is not an absent context: only genuinely
            // unreceived calls may request the default empty domain set.
            for value in calls {
                if !self
                    .contexts
                    .get(value.arena_index() as usize)
                    .is_some_and(|contexts| contexts.pending || !contexts.known.is_empty())
                {
                    self.calls
                        .select(program, *value, None, &mut self.mutated_expressions)?;
                }
            }
            Ok(())
        }

        fn land_one(
            &mut self,
            program: &mut TypedTrees,
            value: ExpressionHandle,
            destination: TypeReferenceHandle,
            lifetime_owner: SymbolHandle,
        ) -> Result<bool, Diagnostic> {
            if !value.is_valid() || !destination.is_valid() {
                return Ok(false);
            }
            if !program.expression_table.expression_is_valid(value) {
                return Err(Diagnostic::error(
                    "constructor destination refers to a missing expression occurrence",
                ));
            }
            if !program
                .type_reference_table
                .contains_type_reference(destination)
            {
                return Err(Diagnostic::error(
                    "constructor destination refers to a missing receiving type occurrence",
                ));
            }
            // A receiving occurrence includes its complete type handle and lexical
            // region owner. Revisit a different context, but do not walk the same
            // descendants again through another root or the constructor census.
            let position = value.arena_index() as usize;
            if self
                .contexts
                .get(position)
                .is_some_and(|contexts| contexts.known.contains(&(destination, lifetime_owner)))
            {
                return Ok(true);
            }
            let landed = self.land_destination(program, value, destination, lifetime_owner)?;
            if landed {
                if self.contexts.len() <= position {
                    self.contexts
                        .resize_with(position + 1, ReceivingContexts::default);
                }
                self.contexts[position]
                    .known
                    .push((destination, lifetime_owner));
            }
            Ok(landed)
        }

        fn land_destination(
            &mut self,
            program: &mut TypedTrees,
            value: ExpressionHandle,
            destination: TypeReferenceHandle,
            mut lifetime_owner: SymbolHandle,
        ) -> Result<bool, Diagnostic> {
            if crate::expressions::runtime_callables::prepare_named_value(
                program,
                value,
                destination,
                lifetime_owner,
            )? {
                self.mutated_expressions.push(value);
                return Ok(true);
            }
            if program.expression_table.call_node(value).is_some() {
                self.calls.select(
                    program,
                    value,
                    Some(destination),
                    &mut self.mutated_expressions,
                )?;
                return Ok(true);
            }
            if let Some(dispatch) = program.expression_table.match_node(value) {
                let arms = program.expression_table.match_arms(dispatch.arms).to_vec();
                let mut landed = true;
                for arm in arms {
                    landed &= self.land_one(program, arm.value, destination, lifetime_owner)?;
                }
                return Ok(landed);
            }
            // An expected type supplies a literal's carrier, never its domains.
            // Retain the destination at the complete cast, not at its operand:
            // accounting still checks every written addition, keep and removal.
            if program
                .expression_table
                .cast_node(value)
                .is_some_and(|cast| cast.form.entry().is_some())
            {
                // Expression handles are dense. Keep lookup independent of the
                // number of casts in a compiler-sized source cohort.
                let index = value.arena_index() as usize;
                if self.cast_destinations.len() <= index {
                    self.cast_destinations
                        .resize(index + 1, TypeReferenceHandle::invalid());
                }
                self.cast_destinations[index] = destination;
                let (operand, before) =
                    crate::types::domain_cast_accounting::call_operand_destination(
                        self.calls.source(),
                        program,
                        value,
                        destination,
                    )?;
                return self.land_one(program, operand, before, lifetime_owner);
            }
            let mut carrier = destination;
            loop {
                let supplied = program.type_reference_table.operand_lifetime_owner(carrier);
                if supplied.is_valid() {
                    lifetime_owner = supplied;
                }
                match program.type_reference_table.type_reference(carrier) {
                    TypeReferenceNode::Constrained { base_type, .. } => carrier = *base_type,
                    _ => break,
                }
            }
            if let ExpressionNode::StructLiteral(literal) =
                program.expression_table.expression(value).clone()
            {
                // A value index is a type argument like a `const` one: this
                // type-only landing names the application, and construction
                // still owes the declaration's `requires` at it.
                let exact_template = matches!(program.type_reference_table.type_reference(carrier),
            TypeReferenceNode::Generic { base_symbol, .. } if *base_symbol == literal.type_symbol);
                if !exact_template
                    && program
                        .closed_data_constructor_definition(destination, literal.type_symbol)
                        .is_none()
                {
                    return Ok(false);
                }
                let prior = expression_table(program).construction_required_type_reference(value);
                let carrier = if (!prior.is_valid() || !literal.application_type.is_valid())
                    && lifetime_owner.is_valid()
                    && !program
                        .type_reference_table
                        .operand_lifetime_owner(carrier)
                        .is_valid()
                {
                    let occurrence = program.type_reference_table.fresh_occurrence(carrier);
                    program
                        .type_reference_table
                        .retain_operand_lifetime_owner(occurrence, lifetime_owner)
                        .map_err(Diagnostic::error)?;
                    occurrence
                } else {
                    carrier
                };
                // Normalization is complete before landing. Reuse its exact view;
                // only a fresh receiving occurrence needs another metadata row.
                if program.data_application_definition(carrier).is_none() {
                    typed_trees::data_applications::prepare(program, carrier)
                        .map_err(Diagnostic::error)?;
                }
                let mut mutated = false;
                if !prior.is_valid() {
                    expression_table_mut(program)
                        .set_construction_required_type_reference(value, carrier);
                    mutated = true;
                }
                if !literal.application_type.is_valid()
                    && let ExpressionNode::StructLiteral(retained) =
                        expression_table_mut(program).expression_mut(value)
                {
                    retained.application_type = carrier;
                    mutated = true;
                }
                if mutated {
                    self.mutated_expressions.push(value);
                }
                let fields = expression_table(program)
                    .struct_fields(literal.fields)
                    .to_vec();
                let mut landed = true;
                for field in fields {
                    let Some(field_type) =
                        selected_field_type(program, value, &literal, field.field_symbol)
                    else {
                        self.unselected.push(value);
                        return Ok(false);
                    };
                    landed &=
                        self.land_one(program, field.value, field_type, literal.type_symbol)?;
                }
                return Ok(landed);
            }
            if let Some((_, element_type)) = array_literal_destination(program, value, carrier) {
                let ExpressionNode::ArrayLiteral(elements) =
                    program.expression_table.expression(value)
                else {
                    unreachable!("array destination belongs to its literal")
                };
                let elements = expression_table(program)
                    .expression_handles(*elements)
                    .to_vec();
                let mut landed = true;
                for element in elements {
                    landed &= self.land_one(program, element, element_type, lifetime_owner)?;
                }
                return Ok(landed);
            }
            let was_string = matches!(
                program.expression_table.expression(value),
                ExpressionNode::String(_)
            );
            crate::types::typing_queries::land_owned_fixed_byte_literal(
                program,
                value,
                destination,
            )?;
            if was_string
                && !matches!(
                    program.expression_table.expression(value),
                    ExpressionNode::String(_)
                )
            {
                self.mutated_expressions.push(value);
            }
            Ok(true)
        }
    }

    fn callee_owns_nominal_lifetimes(
        program: &TypedTrees,
        reference: TypeReferenceHandle,
        callee: SymbolHandle,
    ) -> bool {
        if program
            .type_reference_table
            .operand_lifetime_owner(reference)
            .is_valid()
        {
            return false;
        }
        let TypeReferenceNode::Generic {
            lifetime_arguments, ..
        } = program.type_reference_table.type_reference(reference)
        else {
            return false;
        };
        !lifetime_arguments.is_empty()
            && lifetime_arguments.iter().all(|lifetime| {
                crate::source_state::type_identity::lifetime_parameter_identity(
                    program,
                    callee,
                    lifetime.as_str(),
                )
                .is_some()
            })
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn ordinary_named_call_arguments_need_no_constructor_signature() {
            use crate::source_state::expression::{TableCallExpression, TableNamePath};
            use crate::source_symbols::{SymbolTableBuilder, builtin_function_symbols};
            use symbols::{BuiltinFunction, SymbolKind, SymbolNameRef};

            let mut symbols = SymbolTableBuilder::default();
            let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            let declarations = symbols.insert_children(
                root,
                builtin_function_symbols().into_iter().chain([
                    (SymbolKind::Parameter, SymbolNameRef::Static("parameter")),
                    (SymbolKind::Local, SymbolNameRef::Static("local")),
                    (SymbolKind::Field, SymbolNameRef::Static("field")),
                    (SymbolKind::Machine, SymbolNameRef::Static("needs_type")),
                ]),
            );
            let contextual = declarations.handles().last().unwrap();
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..Default::default()
            };
            let intrinsic = program
                .symbols
                .builtin_function_symbol(BuiltinFunction::IntegerEmbed)
                .unwrap();
            let mut arguments = Vec::new();
            for (symbol, name) in declarations.handles().skip(BuiltinFunction::COUNT).zip([
                "parameter",
                "local",
                "field",
            ]) {
                let mut members = Default::default();
                program
                    .expression_table
                    .push_name_path_member(&mut members, name.into());
                let value = program
                    .expression_table
                    .insert(ExpressionNode::Name(TableNamePath {
                        members,
                        symbol,
                        head_symbol: symbol,
                        ..Default::default()
                    }));
                arguments.push(value);
                let operands = program.expression_table.insert_expression_handles([value]);
                program
                    .expression_table
                    .insert(ExpressionNode::Call(TableCallExpression {
                        target_symbol: intrinsic,
                        arguments: operands,
                        ..Default::default()
                    }));
            }
            prepare(
                &crate::source_resolved::SymbolResolvedTrees::default(),
                &mut program,
                0,
                0,
                &[],
            )
            .expect("ordinary values keep their identity without a constructor destination");
            for argument in arguments {
                assert!(matches!(
                    program.expression_table.expression(argument),
                    ExpressionNode::Name(_)
                ));
                assert!(
                    !program
                        .expression_table
                        .construction_required_type_reference(argument)
                        .is_valid()
                );
            }
            // A contextual production passed to an ordinary callable still
            // needs its authored telescope. Builtins use their own operand
            // rules, so they do not exercise a missing callable signature.
            let literal = program
                .expression_table
                .insert(ExpressionNode::String(b"value".to_vec().into()));
            let operands = program
                .expression_table
                .insert_expression_handles([literal]);
            program
                .expression_table
                .insert(ExpressionNode::Call(TableCallExpression {
                    target_symbol: contextual,
                    arguments: operands,
                    ..Default::default()
                }));
            let error = prepare(
                &crate::source_resolved::SymbolResolvedTrees::default(),
                &mut program,
                0,
                0,
                &[],
            )
            .unwrap_err();
            assert!(
                error.message.contains("selected call parameter types"),
                "{error:?}"
            );
        }

        #[test]
        fn a_named_machine_argument_keeps_its_exact_callable_destination() {
            use crate::source_state::{
                callable_values::RuntimeCallableContract,
                expression::{TableCallExpression, TableNamePath},
                machine::Machine,
                signature::{StateParameter, StateSignature},
                state::State,
            };
            use crate::source_symbols::SymbolTableBuilder;
            use symbols::{SymbolKind, SymbolNameRef};

            let mut symbols = SymbolTableBuilder::default();
            let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            let machines = symbols.insert_children(
                root,
                [
                    (SymbolKind::Machine, SymbolNameRef::Static("accept")),
                    (SymbolKind::Machine, SymbolNameRef::Static("selected")),
                ],
            );
            let (accept, selected) = (machines.handle_at(0), machines.handle_at(1));
            let accept_children = symbols.insert_children(
                accept,
                [
                    (SymbolKind::State, SymbolNameRef::Static("entry")),
                    (SymbolKind::State, SymbolNameRef::Static("contract")),
                ],
            );
            let selected_state = symbols
                .insert_children(
                    selected,
                    [(SymbolKind::State, SymbolNameRef::Static("entry"))],
                )
                .handle_at(0);
            let states = [accept_children.handle_at(0), selected_state];
            let contract_symbol = accept_children.handle_at(1);
            let parameter = symbols
                .insert_children(
                    states[0],
                    [(SymbolKind::Parameter, SymbolNameRef::Static("step"))],
                )
                .handle_at(0);
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..Default::default()
            };
            let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
            let contract = program
                .runtime_callable_contracts
                .insert(RuntimeCallableContract {
                    lexical_owner: accept,
                    signature: StateSignature {
                        symbol: contract_symbol,
                        name: "contract".into(),
                        return_type: unit,
                        ..Default::default()
                    },
                    ..Default::default()
                });
            let expected = program
                .type_reference_table
                .insert(TypeReferenceNode::Callable { contract });
            let parameters = program.state_parameters.insert_many([StateParameter {
                symbol: parameter,
                name: "step".into(),
                type_reference: expected,
                ..Default::default()
            }]);
            for (position, machine) in [accept, selected].into_iter().enumerate() {
                let state = program.machine_states.insert_many([State {
                    symbol: states[position],
                    name: "entry".into(),
                    parameters: if position == 0 {
                        parameters
                    } else {
                        Default::default()
                    },
                    return_type: unit,
                    ..Default::default()
                }]);
                program.push_machine(Machine {
                    symbol: machine,
                    name: if position == 0 {
                        "accept".into()
                    } else {
                        "selected".into()
                    },
                    states: state,
                    ..Default::default()
                });
            }
            let mut members = Default::default();
            program
                .expression_table
                .push_name_path_member(&mut members, "selected".into());
            let argument = program
                .expression_table
                .insert(ExpressionNode::Name(TableNamePath {
                    members,
                    symbol: selected,
                    head_symbol: selected,
                    ..Default::default()
                }));
            let operands = program
                .expression_table
                .insert_expression_handles([argument]);
            program
                .expression_table
                .insert(ExpressionNode::Call(TableCallExpression {
                    target_symbol: accept,
                    arguments: operands,
                    ..Default::default()
                }));
            prepare(
                &crate::source_resolved::SymbolResolvedTrees::default(),
                &mut program,
                0,
                0,
                &[],
            )
            .unwrap();
            let ExpressionNode::MachineValue(value) = program.expression_table.expression(argument)
            else {
                panic!("named code lost its contextual callable construction");
            };
            assert_eq!(value.type_reference, expected);
            assert_eq!(value.selected.symbol, states[1]);
            assert_eq!(
                program
                    .expression_table
                    .static_machine_application(value.application)
                    .registration_operation,
                selected
            );
            assert_eq!(
                program
                    .expression_table
                    .construction_required_type_reference(argument),
                expected
            );
            assert_eq!(
                program
                    .runtime_callable_contracts
                    .get(contract)
                    .signature
                    .symbol,
                contract_symbol
            );
        }

        #[test]
        fn assignment_receivers_preserve_declared_types_without_inventing_unknown_types() {
            use crate::source_state::{
                data::DataDefinition,
                expression::{TableNamePath, TableStructLiteral},
                machine::Machine,
                signature::StateParameter,
                state::State,
                statement::TableAssignment,
            };
            use crate::source_symbols::SymbolTableBuilder;
            use symbols::{SymbolKind, SymbolNameRef};

            let mut symbols = SymbolTableBuilder::default();
            let data = symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static("Record"));
            let owner = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("owner"));
            let state = symbols
                .insert_children(owner, [(SymbolKind::State, SymbolNameRef::Static("entry"))])
                .handles()
                .next()
                .unwrap();
            let formal = symbols
                .insert_children(
                    state,
                    [(SymbolKind::Parameter, SymbolNameRef::Static("target"))],
                )
                .handles()
                .next()
                .unwrap();
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..Default::default()
            };
            program.push_data_definition(DataDefinition {
                symbol: data,
                name: "Record".into(),
                ..Default::default()
            });
            let declared = program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: data,
                    name: "Record".into(),
                });
            program
                .type_reference_table
                .retain_operand_lifetime_owner(declared, state)
                .expect("the formal's declared type retains its actual state scope");
            let parameters = program.state_parameters.insert_many([StateParameter {
                symbol: formal,
                name: "target".into(),
                type_reference: declared,
                is_mutable: true,
                ..Default::default()
            }]);
            let mut names = Default::default();
            program
                .expression_table
                .push_name_path_member(&mut names, "target".into());
            let target = program
                .expression_table
                .insert(ExpressionNode::Name(TableNamePath {
                    members: names,
                    head_symbol: formal,
                    symbol: formal,
                    ..Default::default()
                }));
            let mut missing_names = Default::default();
            program
                .expression_table
                .push_name_path_member(&mut missing_names, "missing".into());
            let missing = program
                .expression_table
                .insert(ExpressionNode::Name(TableNamePath {
                    members: missing_names,
                    ..Default::default()
                }));
            let mut literal = || {
                program
                    .expression_table
                    .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                        type_symbol: data,
                        type_name: "Record".into(),
                        ..Default::default()
                    }))
            };
            let value = literal();
            let unknown_value = literal();
            let body = program.statement_table.insert_statements([
                StatementNode::Assignment(TableAssignment { target, value }),
                StatementNode::Assignment(TableAssignment {
                    target: missing,
                    value: unknown_value,
                }),
            ]);
            let states = program.machine_states.insert_many([State {
                symbol: state,
                name: "entry".into(),
                parameters,
                statement_nodes: body,
                ..Default::default()
            }]);
            program.push_machine(Machine {
                symbol: owner,
                name: "owner".into(),
                states,
                ..Default::default()
            });

            prepare(
                &crate::source_resolved::SymbolResolvedTrees::default(),
                &mut program,
                0,
                0,
                &[],
            )
            .expect("retaining source destinations grants no assignment verdict");
            let statements = program.statement_table.statements(body);
            let StatementNode::Assignment(known) = statements[0] else {
                panic!("known assignment changed kind");
            };
            let StatementNode::Assignment(unknown) = statements[1] else {
                panic!("unknown assignment changed kind");
            };
            assert_eq!((known.target, known.value), (target, value));
            assert_eq!(
                crate::types::typing_queries::declared_place_type(
                    &program,
                    &program.machine_states(&program.machines()[0])[0],
                    target
                )
                .unwrap(),
                declared
            );
            assert_eq!((unknown.target, unknown.value), (missing, unknown_value));
            assert!(
                !program
                    .expression_table
                    .construction_required_type_reference(unknown.value)
                    .is_valid(),
                "an unresolved destination must not invent its constructor application"
            );
            assert_eq!(
                program
                    .deferred_refusal(owner)
                    .map(|refusal| refusal.request),
                Some(crate::source_state::deferred_refusals::DeferredRequest::AssignmentLiteralDestination),
                "the unresolved destination remains its owner's unserved request"
            );
            let ExpressionNode::StructLiteral(literal) = program.expression_table.expression(value)
            else {
                panic!("source constructor changed kind");
            };
            assert_eq!(literal.application_type, declared);
            assert_eq!(
                program
                    .type_reference_table
                    .operand_lifetime_owner(literal.application_type),
                state,
                "constructor landing preserves the supplying formal's lifetime scope"
            );
            assert_eq!(
                program
                    .expression_table
                    .construction_required_type_reference(value),
                declared
            );
        }

        #[test]
        fn an_assigned_literal_lands_on_its_binding_or_refuses_its_own_machine() {
            use crate::source_state::deferred_refusals::DeferredRequest;
            use crate::source_state::expression::{TableNamePath, TableStructLiteral};
            use crate::source_state::machine::{Machine, MachineBodyStatus};
            use crate::source_state::statement::{TableAssignment, TableLocalData};
            use crate::source_state::{
                data::{DataDefinition, DataField, DataMember},
                state::State,
            };
            use crate::source_symbols::SymbolTableBuilder;
            use symbols::{SymbolKind, SymbolNameRef};

            let mut symbols = SymbolTableBuilder::default();
            let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            let declarations = symbols.insert_children(
                root,
                [
                    (SymbolKind::Data, SymbolNameRef::Static("Record")),
                    (SymbolKind::Machine, SymbolNameRef::Static("writer")),
                ],
            );
            let (data, writer) = (declarations.handle_at(0), declarations.handle_at(1));
            let field = symbols
                .insert_children(
                    data,
                    [(SymbolKind::Field, SymbolNameRef::Static("reference"))],
                )
                .handle_at(0);
            let inner = symbols.insert_children(
                writer,
                [
                    (SymbolKind::State, SymbolNameRef::Static("run")),
                    (SymbolKind::Local, SymbolNameRef::Static("owned")),
                    (SymbolKind::Local, SymbolNameRef::Static("borrowed")),
                ],
            );
            let [state, owned, borrowed] = [0, 1, 2].map(|position| inner.handle_at(position));
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..Default::default()
            };
            let record = program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: data,
                    name: "Record".into(),
                });
            let reference = program
                .type_reference_table
                .insert(TypeReferenceNode::Reference {
                    referee: record,
                    access: language_core::ReferenceAccess::Mutable,
                    lifetime: None,
                });
            let members = program
                .data_members
                .insert_many([DataMember::Field(DataField {
                    symbol: field,
                    name: "reference".into(),
                    type_reference: reference,
                    ..Default::default()
                })]);
            program.push_data_definition(DataDefinition {
                symbol: data,
                name: "Record".into(),
                members,
                ..Default::default()
            });
            let name = |program: &mut TypedTrees, symbol, spelled: &[&'static str]| {
                let mut members = Default::default();
                for member in spelled {
                    program.expression_table.push_name_path_member(
                        &mut members,
                        crate::source_state::name::Identifier::generated(*member),
                    );
                }
                program
                    .expression_table
                    .insert(ExpressionNode::Name(TableNamePath {
                        members,
                        symbol,
                        head_symbol: symbol,
                        ..Default::default()
                    }))
            };
            let literal = |program: &mut TypedTrees| {
                program
                    .expression_table
                    .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                        type_symbol: data,
                        type_name: "Record".into(),
                        ..Default::default()
                    }))
            };
            let local = |symbol, type_reference| {
                StatementNode::LocalData(TableLocalData {
                    symbol,
                    type_reference,
                    ..Default::default()
                })
            };
            let target = name(&mut program, owned, &["owned"]);
            let value = literal(&mut program);
            let statement_nodes = program.statement_table.insert_statements([
                local(owned, record),
                local(borrowed, reference),
                StatementNode::Assignment(TableAssignment { target, value }),
            ]);
            let states = program.machine_states.insert_many([State {
                symbol: state,
                statement_nodes,
                ..Default::default()
            }]);
            program.push_machine(Machine {
                symbol: writer,
                states,
                body_is_present: true,
                body_status: MachineBodyStatus::Complete,
                ..Default::default()
            });

            // Both the owned binding and the reference's referent receive a
            // Record. Landing retains the writer's lifetime scope on the
            // literal's own type occurrence.
            for place in [target, name(&mut program, borrowed, &["borrowed"])] {
                let mut landed = program.clone();
                let handle = statement_nodes.handles().last().unwrap();
                let StatementNode::Assignment(assignment) =
                    landed.statement_table.statement_mut(handle)
                else {
                    panic!("assignment")
                };
                assignment.target = place;
                prepare(
                    &crate::source_resolved::SymbolResolvedTrees::default(),
                    &mut landed,
                    0,
                    0,
                    &[],
                )
                .unwrap();
                assert!(landed.deferred_refusals.is_empty());
                let required = landed
                    .expression_table
                    .construction_required_type_reference(value);
                assert!(required.is_valid());
                assert_eq!(
                    landed.type_reference_table.type_reference(required),
                    landed.type_reference_table.type_reference(record)
                );
                assert_eq!(
                    landed.type_reference_table.operand_lifetime_owner(required),
                    writer
                );
            }

            // A field holding a reference receives that descriptor, rather
            // than a Record written through it. The plain binding above is
            // the operation that crosses the reference.
            let field = name(&mut program, owned, &["owned", "reference"]);
            assert_eq!(
                assigned_place_type(
                    &program,
                    &program.machine_states(&program.machines()[0])[0],
                    field
                ),
                Some(reference)
            );

            // An unknown field still has no receiving type. Refuse only
            // the declaration holding that assignment.
            let place = name(&mut program, owned, &["owned", "field"]);
            let mut unlanded = program.clone();
            let handle = statement_nodes.handles().last().unwrap();
            let StatementNode::Assignment(assignment) =
                unlanded.statement_table.statement_mut(handle)
            else {
                panic!("assignment")
            };
            assignment.target = place;
            prepare(
                &crate::source_resolved::SymbolResolvedTrees::default(),
                &mut unlanded,
                0,
                0,
                &[],
            )
            .unwrap();
            assert_eq!(
                unlanded
                    .deferred_refusal(writer)
                    .map(|refusal| refusal.request),
                Some(DeferredRequest::AssignmentLiteralDestination)
            );
            assert!(
                !unlanded
                    .expression_table
                    .construction_required_type_reference(value)
                    .is_valid()
            );
        }

        #[test]
        fn a_constructor_with_an_unselected_field_refuses_its_own_machine() {
            use crate::source_state::data::{DataDefinition, DataField, DataMember};
            use crate::source_state::deferred_refusals::DeferredRequest;
            use crate::source_state::expression::{TableStructLiteral, TableStructLiteralField};
            use crate::source_state::machine::{Machine, MachineBodyStatus};
            use crate::source_state::state::State;
            use crate::source_symbols::SymbolTableBuilder;
            use symbols::{SymbolKind, SymbolNameRef};

            let mut symbols = SymbolTableBuilder::default();
            let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            let declarations = symbols.insert_children(
                root,
                [
                    (SymbolKind::Data, SymbolNameRef::Static("Record")),
                    (SymbolKind::Data, SymbolNameRef::Static("Other")),
                    (SymbolKind::Machine, SymbolNameRef::Static("builder")),
                ],
            );
            let [record, other, builder] =
                [0, 1, 2].map(|position| declarations.handle_at(position));
            let [own_field, foreign_field] = [record, other].map(|data| {
                symbols
                    .insert_children(data, [(SymbolKind::Field, SymbolNameRef::Static("a"))])
                    .handle_at(0)
            });
            let state = symbols
                .insert_children(builder, [(SymbolKind::State, SymbolNameRef::Static("run"))])
                .handle_at(0);
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..Default::default()
            };
            for (symbol, name, field) in [
                (record, "Record", own_field),
                (other, "Other", foreign_field),
            ] {
                let members =
                    program
                        .tables
                        .data_members
                        .insert_many([DataMember::Field(DataField {
                            symbol: field,
                            name: "a".into(),
                            ..Default::default()
                        })]);
                program.push_data_definition(DataDefinition {
                    symbol,
                    name: name.into(),
                    members,
                    ..Default::default()
                });
            }
            let payload = program
                .expression_table
                .insert(ExpressionNode::Boolean(true));
            let constructor = |program: &mut TypedTrees, field_symbol| {
                let fields =
                    program
                        .expression_table
                        .insert_struct_fields([TableStructLiteralField {
                            name: "a".into(),
                            field_symbol,
                            value: payload,
                        }]);
                program
                    .expression_table
                    .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                        type_symbol: record,
                        type_name: "Record".into(),
                        fields,
                        ..Default::default()
                    }))
            };
            let build = |program: &TypedTrees, field_symbol| {
                let mut program = program.clone();
                let value = constructor(&mut program, field_symbol);
                let statement_nodes = program
                    .statement_table
                    .insert_statements([StatementNode::Expression(value)]);
                let states = program.machine_states.insert_many([State {
                    symbol: state,
                    statement_nodes,
                    ..Default::default()
                }]);
                program.push_machine(Machine {
                    symbol: builder,
                    states,
                    body_is_present: true,
                    body_status: MachineBodyStatus::Complete,
                    ..Default::default()
                });
                prepare(
                    &crate::source_resolved::SymbolResolvedTrees::default(),
                    &mut program,
                    0,
                    0,
                    &[],
                )
                .unwrap();
                program
            };
            // `Record { a: true }` names a field of the record it builds.
            assert!(build(&program, own_field).deferred_refusals.is_empty());
            // The twin names a field typing cannot place in that record. The
            // machine holding the constructor is refused, not the program.
            let refused = build(&program, foreign_field);
            assert_eq!(
                refused
                    .deferred_refusal(builder)
                    .map(|refusal| refusal.request),
                Some(DeferredRequest::ConstructorFieldSelection)
            );
            assert_eq!(refused.deferred_refusals.len(), 1);
        }

        #[test]
        fn a_call_typing_cannot_build_an_argument_for_refuses_its_own_machine() {
            use crate::source_state::expression::TableCallExpression;
            use crate::source_state::machine::{Machine, MachineBodyStatus};
            use crate::source_state::mathematical::MathematicalDefinition;
            use crate::source_state::state::State;
            use crate::source_symbols::SymbolTableBuilder;
            use symbols::{SymbolKind, SymbolNameRef};

            let mut symbols = SymbolTableBuilder::default();
            let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
            let declarations = symbols.insert_children(
                root,
                crate::source_symbols::builtin_type_symbols()
                    .into_iter()
                    .chain(crate::source_symbols::builtin_function_symbols())
                    .chain([
                        (SymbolKind::Machine, SymbolNameRef::Static("caller")),
                        (SymbolKind::Machine, SymbolNameRef::Static("callee")),
                        (SymbolKind::Machine, SymbolNameRef::Static("bystander")),
                        (
                            SymbolKind::MathematicalDefinition,
                            SymbolNameRef::Static("measure"),
                        ),
                        (SymbolKind::Module, SymbolNameRef::Static("foreign")),
                    ]),
            );
            let offset = symbols::BUILTIN_TYPE_COUNT + symbols::BuiltinFunction::COUNT;
            let [caller, callee, bystander, measure, foreign] = [0, 1, 2, 3, 4]
                .map(|position| declarations.handle_at(u32::try_from(offset + position).unwrap()));
            let same_spelling = symbols
                .insert_children(
                    foreign,
                    [(SymbolKind::Machine, SymbolNameRef::Static("embed"))],
                )
                .start();
            let [run, entry, idle] =
                [(caller, "run"), (callee, "entry"), (bystander, "idle")].map(|(machine, name)| {
                    symbols
                        .insert_children(
                            machine,
                            [(SymbolKind::State, SymbolNameRef::Static(name))],
                        )
                        .handle_at(0)
                });
            let mut base = TypedTrees {
                symbols: symbols.finish(),
                ..Default::default()
            };
            base.push_mathematical_definition(MathematicalDefinition {
                symbol: measure,
                ..Default::default()
            });
            let idle_states = base.machine_states.insert_many([State {
                symbol: idle,
                ..Default::default()
            }]);
            base.push_machine(Machine {
                symbol: bystander,
                states: idle_states,
                body_is_present: true,
                body_status: MachineBodyStatus::Complete,
                ..Default::default()
            });

            // `caller` evaluates `target(argument)`; `callee` has its entry
            // state only when `callee_has_state`.
            let build = |target: SymbolHandle, argument: ExpressionNode, callee_has_state| {
                let mut program = base.clone();
                let argument = program.expression_table.insert(argument);
                let arguments = program
                    .expression_table
                    .insert_expression_handles([argument]);
                let call =
                    program
                        .expression_table
                        .insert(ExpressionNode::Call(TableCallExpression {
                            runtime_call: None,
                            authored_call_selection: None,
                            authored_call_binding: None,
                            build_selection: Default::default(),
                            authored_machine_application: Default::default(),
                            exact_coercion_target: Default::default(),
                            requirement_application: Default::default(),
                            receiver: Default::default(),
                            target_symbol: target,
                            static_machine_parameter: Default::default(),
                            callback_result_relation: Default::default(),
                            target: Default::default(),
                            static_requirement_dispatch: None,
                            machine_arguments: Box::default(),
                            quotient_operation: None,
                            private_layout_operation: None,
                            installed_interrupt_operation: None,
                            layout_query: None,
                            native_code_layout: None,
                            arguments,
                            evidence_arguments: Box::default(),
                            operational_acknowledgement: Default::default(),
                        }));
                let statement_nodes = program
                    .statement_table
                    .insert_statements([StatementNode::Expression(call)]);
                let states = program.machine_states.insert_many([State {
                    symbol: run,
                    statement_nodes,
                    ..Default::default()
                }]);
                program.push_machine(Machine {
                    symbol: caller,
                    states,
                    body_is_present: true,
                    body_status: MachineBodyStatus::Complete,
                    ..Default::default()
                });
                let callee_states = if callee_has_state {
                    program.machine_states.insert_many([State {
                        symbol: entry,
                        ..Default::default()
                    }])
                } else {
                    Default::default()
                };
                program.push_machine(Machine {
                    symbol: callee,
                    states: callee_states,
                    body_is_present: true,
                    body_status: MachineBodyStatus::Complete,
                    ..Default::default()
                });
                prepare(
                    &crate::source_resolved::SymbolResolvedTrees::default(),
                    &mut program,
                    0,
                    0,
                    &[],
                )
                .expect("an unlanded argument refuses its declaration, not the program");
                program
            };
            let array = || ExpressionNode::ArrayLiteral(Default::default());
            // This pass does not invent a machine signature for a compiler
            // operation. Its own reader still decides operand type and arity;
            // an ordinary callee without a state remains refused below.
            let embed = base
                .symbols
                .builtin_function_symbol(symbols::BuiltinFunction::IntegerEmbed)
                .unwrap();
            assert!(build(embed, array(), false).deferred_refusals.is_empty());
            assert_eq!(
                build(same_spelling, array(), false)
                    .deferred_refusal(caller)
                    .map(|refusal| refusal.request),
                Some(DeferredRequest::CallParameterSelection),
                "a same-spelled ordinary declaration still needs its actual parameters",
            );

            // The callee's entry state selects its parameters: nothing is
            // deferred. The twin's callee has no state to select them from,
            // so the machine holding the call carries the refusal and no
            // other declaration does.
            assert!(build(callee, array(), true).deferred_refusals.is_empty());
            let unselected = build(callee, array(), false);
            assert_eq!(
                unselected
                    .deferred_refusal(caller)
                    .map(|refusal| refusal.request),
                Some(DeferredRequest::CallParameterSelection)
            );
            assert_eq!(unselected.deferred_refusals.len(), 1);
            assert!(unselected.deferred_refusal(bystander).is_none());

            // A mathematical call with a scalar argument needs no receiving
            // type; the twin passes an array literal, which no pass builds
            // at a mathematical parameter.
            assert!(
                build(measure, ExpressionNode::Boolean(true), true)
                    .deferred_refusals
                    .is_empty()
            );
            let mathematical = build(measure, array(), true);
            assert_eq!(
                mathematical
                    .deferred_refusal(caller)
                    .map(|refusal| refusal.request),
                Some(DeferredRequest::MathematicalCallDestination)
            );
            assert_eq!(mathematical.deferred_refusals.len(), 1);
        }

        #[test]
        fn pending_call_result_context_waits_for_the_actual_receiving_type() {
            use crate::source_state::deferred_refusals::DeferredRequest;
            let mut program = crate::qualified_operator_home_tests::checked(&[
                ("kit/only.omg", "public machine only() -> u32 in Saturating { 0u32 }"),
                ("client.omg", "use kit/only.omg as kit; machine pending() { let selected: u32 in Saturating = |kit|::only(); }"),
            ]).unwrap();
            let (value, target) = program
                .expression_table
                .expression_entries()
                .find_map(|(value, node)| {
                    let ExpressionNode::Call(call) = node else {
                        return None;
                    };
                    call.target
                        .as_str()
                        .ends_with("only")
                        .then_some((value, call.target_symbol))
                })
                .unwrap();
            let machine = program.machine_by_own_or_state_symbol(target).unwrap();
            let expected = program.machine_states(machine)[0].return_type;
            let owner = program
                .machines()
                .iter()
                .find(|machine| machine.name.as_str() == "pending")
                .unwrap()
                .symbol;
            let source = crate::source_resolved::SymbolResolvedTrees::default();
            assert_eq!(
                program.normalized_result_dispatch_set(expected).identity(),
                "arithmetic:Saturating"
            );
            let mut absent = program.clone();
            let absent_owners =
                crate::expressions::operand_owners::CohortOperandOwners::full(&absent);
            let mut absent_context = DestinationPreparation::new(&source, &absent_owners);
            absent_context
                .complete_unreceived_calls(&mut absent, &[value])
                .unwrap();
            assert!(
                absent
                    .deferred_refusals
                    .iter()
                    .any(|row| row.request == DeferredRequest::CallResultDomainMismatch),
                "call {:?}; selected {:?}; owners {:?}",
                program.expression_table.call_node(value),
                program.symbols.get(target),
                crate::source_state::references::collect_program_operand_owners(&program)
                    .expression_owners(value)
                    .collect::<Vec<_>>()
            );
            let owners = crate::expressions::operand_owners::CohortOperandOwners::full(&program);
            let mut receiving = DestinationPreparation::new(&source, &owners);
            receiving.mark_pending(&program, &[value]);
            receiving
                .complete_unreceived_calls(&mut program, &[value])
                .unwrap();
            receiving
                .land_one(&mut program, value, expected, owner)
                .unwrap();
            assert!(
                !program
                    .deferred_refusals
                    .iter()
                    .any(|row| row.request == DeferredRequest::CallResultDomainMismatch)
            );
        }

        #[test]
        fn deferred_destinations_do_not_complete_or_hide_expression_identity() {
            use crate::source_state::{data::DataDefinition, expression::TableStructLiteral};
            use crate::source_symbols::SymbolTableBuilder;
            use symbols::{SymbolKind, SymbolNameRef};

            let mut symbols = SymbolTableBuilder::default();
            let data = symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static("Record"));
            let owner = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("owner"));
            let mut program = TypedTrees {
                symbols: symbols.finish(),
                ..Default::default()
            };
            program.push_data_definition(DataDefinition {
                symbol: data,
                name: "Record".into(),
                ..Default::default()
            });
            let value = program
                .expression_table
                .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                    type_symbol: data,
                    type_name: "Record".into(),
                    ..Default::default()
                }));
            let unrelated = program.type_reference_table.insert(TypeReferenceNode::Unit);
            let exact = program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: data,
                    name: "Record".into(),
                });
            let source = crate::source_resolved::SymbolResolvedTrees::default();
            let owners = crate::expressions::operand_owners::CohortOperandOwners::full(&program);
            let mut receiving = DestinationPreparation::new(&source, &owners);
            assert!(
                !receiving
                    .land_one(&mut program, value, unrelated, owner,)
                    .unwrap()
            );
            assert!(
                receiving.contexts.is_empty(),
                "a deferred constructor stays eligible for the census"
            );
            assert!(
                receiving
                    .land_one(&mut program, value, exact, owner,)
                    .unwrap()
            );
            assert!(
                receiving
                    .land_one(&mut program, value, exact, owner,)
                    .unwrap()
            );
            assert_eq!(
                receiving.contexts[value.arena_index() as usize].known,
                [(exact, owner)]
            );
            assert!(
                receiving
                    .land_one(&mut program, value, exact, data,)
                    .unwrap()
            );
            assert_eq!(
                receiving.contexts[value.arena_index() as usize].known,
                [(exact, owner), (exact, data)]
            );

            let stale = ExpressionHandle::from_parts(value.arena_index(), value.generation() + 1);
            let error = receiving
                .land_one(&mut program, stale, exact, owner)
                .unwrap_err();
            assert!(
                error.message.contains("missing expression occurrence"),
                "{error:?}"
            );
            let stale_type =
                TypeReferenceHandle::from_parts(exact.arena_index(), exact.generation() + 1);
            let error = receiving
                .land_one(&mut program, value, stale_type, owner)
                .unwrap_err();
            assert!(
                error.message.contains("missing receiving type occurrence"),
                "{error:?}"
            );
        }
    }
}

pub(crate) mod installed_interrupts {
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure as SelectionExposure;
    use crate::expressions::expression::lower_static_machine_argument;
    use crate::source_resolved as resolved;
    use crate::source_state::expression::InstalledInterruptOperationRequest;
    use diagnostics::Diagnostic;
    use language_core::sealed_intrinsics::SealedIntrinsic;
    use language_core::static_interrupts::StaticInterruptOperation;
    use symbols::SymbolKind;

    pub(crate) fn lower_request(
        program: Option<&resolved::SymbolResolvedTrees>,
        target_trees: &mut crate::source_state::TypedTrees,
        exposure: Option<SelectionExposure>,
        occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
        target_symbol: symbols::SymbolHandle,
        machine_arguments: &[resolved::expression::StaticMachineArgument],
    ) -> Result<Option<InstalledInterruptOperationRequest>, Diagnostic> {
        let Some(program) = program else {
            return Ok(None);
        };
        if !program.symbols.symbols().nodes().is_valid(target_symbol) {
            return Ok(None);
        }
        let target = program.symbols.get(target_symbol);
        let owner_symbol = match target.kind {
            SymbolKind::Machine => target_symbol,
            SymbolKind::State => target.parent,
            _ => return Ok(None),
        };
        let Some(owner) = program.machines.unique_by_symbol(owner_symbol) else {
            return Ok(None);
        };
        if program
            .symbols
            .sealed_declaration(owner.symbol, owner.name.as_str())
            != Some(SealedIntrinsic::StaticInterrupt(
                StaticInterruptOperation::Install,
            ))
        {
            return Ok(None);
        }
        if target.kind == SymbolKind::State
            && program
                .machine_state_handles(owner.states)
                .first()
                .map(|entry| program.machine_state(*entry).symbol)
                != Some(target_symbol)
        {
            return Err(Diagnostic::error(
                "interrupt installation lost its exact declaration's entry",
            ));
        }
        let [registrar, timer_slot, ..] = machine_arguments else {
            return Err(Diagnostic::error(
                "interrupt installation needs its exact registrar application and timer slot",
            ));
        };
        if registrar.const_literal.is_some() || registrar.evidence_projection.is_some() {
            return Err(Diagnostic::error(
                "interrupt installation requires a registrar declaration, not a value or evidence projection",
            ));
        }
        let mut continuation = registrar;
        while let Some(application) = &continuation.application
            && application.member.is_valid()
        {
            continuation = crate::tables::resolved_expressions(program)
                .static_member(application.member)
                .ok_or_else(|| {
                    Diagnostic::error("interrupt registrar member has no owning resolved record")
                })?;
        }
        let registrar_selection = if let Some((first, last)) =
            continuation.path.first().zip(continuation.path.last())
        {
            let span = source_text::SourceSpan::new(
                first.source_span().source_id,
                source_text::Span::new(first.source_span().span.start, last.source_span().span.end),
            );
            let mut matches = occurrences.iter().copied().filter(|occurrence| {
            program.authored_declaration_selections().get(*occurrence).is_some_and(|selection| {
                selection.source_span() == span
                    && selection.kind() == crate::declaration_selection::AuthoredDeclarationSelectionKind::StaticArgument
            })
        });
            let selected = matches.next();
            if matches.next().is_some() || (first.is_source_backed() && selected.is_none()) {
                return Err(Diagnostic::error(
                    "interrupt registrar lost its unique authored requirement selection",
                )
                .with_source_span(span));
            }
            selected
        } else {
            None
        };
        let selected = registrar
            .signature_free_requirement
            .ok_or_else(|| {
                Diagnostic::error(
                    "interrupt registrar lost its prepared signature-free requirement selection",
                )
            })?
            .map_err(|reason| {
                Diagnostic::error(format!(
                    "interrupt installation registrar declaration cannot be selected: {reason:?}"
                ))
            })?;
        let registrar_trait = selected.trait_definition;
        let mut registrar =
            lower_static_machine_argument(Some(program), target_trees, exposure, registrar)?;
        let mut member_handle = registrar
            .application
            .as_ref()
            .map(|application| application.member)
            .unwrap_or_default();
        if !member_handle.is_valid() {
            registrar.symbol = selected.requirement;
        } else {
            registrar.symbol = selected.trait_definition;
            loop {
                let member = target_trees
                    .expression_table
                    .static_member_mut(member_handle)
                    .ok_or_else(|| {
                        Diagnostic::error("interrupt registrar member has no owning typed record")
                    })?;
                let next = member
                    .application
                    .as_ref()
                    .map(|application| application.member)
                    .unwrap_or_default();
                if !next.is_valid() {
                    member.symbol = selected.requirement;
                    break;
                }
                member_handle = next;
            }
        }
        if !timer_slot.symbol.is_valid()
            || program.symbols.get(timer_slot.symbol).kind != SymbolKind::Conformance
            || timer_slot.const_literal.is_some()
            || timer_slot.evidence_projection.is_some()
        {
            return Err(Diagnostic::error(
                "interrupt installation must identify one exact private callback slot conformance",
            ));
        }
        Ok(Some(InstalledInterruptOperationRequest {
            prepared: None,
            registrar_selection,
            registrar_trait,
            registrar,
            timer_slot: lower_static_machine_argument(
                Some(program),
                target_trees,
                exposure,
                timer_slot,
            )?,
        }))
    }
}

pub(crate) mod product_queries {
    use crate::lowerer::name::lower_name;
    use crate::source_resolved::SymbolResolvedTrees;
    use crate::source_state::expression::{
        ExpressionHandle, ExpressionNode, TableCallExpression, TableNamePath,
    };
    use crate::source_symbols::is_build_protocol;
    use diagnostics::Diagnostic;
    use symbols::SymbolHandle;

    /// An unresolved declaration path in a Build query belongs to Product,
    /// not to the Build's runtime values. Keep its original source coordinate
    /// until the existing Product query owner can select it with that author.
    pub(crate) fn description_request(
        source: &SymbolResolvedTrees,
        target: SymbolHandle,
        qualifier: Option<SymbolHandle>,
        operand: Option<&crate::source_resolved::expression::ExpressionNode>,
        members: &[crate::source_resolved::name::DiagnosticName],
        span: source_text::SourceSpan,
    ) -> Option<crate::source_state::expression::BuildSelectionRequest> {
        use crate::declaration_selection::BuildOperation;
        use crate::declaration_selection::BuildSelectionRequest;
        use crate::declaration_selection::ProductDeclarationOperand;
        use crate::declaration_selection::ProductDeclarationRequest;
        use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
        if source.symbols.source_file(span)?.dependency_scope
            != source_provenance::DependencyScope::Build
        {
            return None;
        }
        let declaration = match source.symbols.get(target).kind {
            symbols::SymbolKind::State => source.symbols.get(target).parent,
            symbols::SymbolKind::Machine => target,
            _ => return None,
        };
        if qualifier.is_some_and(|qualifier| qualifier != source.symbols.symbol_module(declaration))
        {
            return None;
        }
        let operation = match source.symbols.core_vocabulary(declaration)? {
            CoreVocabulary::Reflection(ReflectionDeclaration::Parameter) => {
                BuildOperation::ParameterDescription
            }
            CoreVocabulary::Reflection(ReflectionDeclaration::Field) => {
                BuildOperation::FieldDescription
            }
            _ => return None,
        };
        let crate::source_resolved::expression::ExpressionNode::Name(path) = operand? else {
            return None;
        };
        // A resolved Build declaration keeps ordinary reflection. Neither a
        // value expression nor an applied operand is reinterpreted as a path.
        if path.symbol.is_valid()
            || path.head_symbol.is_valid()
            || path.static_application.is_valid()
            || path.reserved_result_of.is_valid()
            || members.is_empty()
        {
            return None;
        }
        use crate::source_symbols::JoinedPath;
        let source_span = source_text::SourceSpan::new(
            members.first()?.source_span().source_id,
            source_text::Span::new(
                members.first()?.source_span().span.start,
                members.last()?.source_span().span.end,
            ),
        );
        Some(BuildSelectionRequest::Declaration(std::sync::Arc::new(
            ProductDeclarationRequest {
                source_span: span,
                operation,
                operands: vec![ProductDeclarationOperand {
                    path: members.joined_path(),
                    source_span,
                    application: None,
                }]
                .into_boxed_slice(),
            },
        )))
    }

    pub(crate) struct ProductQueryOperation {
        pub namespace: SymbolHandle,
        pub target: SymbolHandle,
    }

    pub(crate) fn operation(
        source: &SymbolResolvedTrees,
        target: SymbolHandle,
        qualifier: Option<SymbolHandle>,
    ) -> Option<ProductQueryOperation> {
        // Static normalization removes a module qualifier, not the selected
        // declaration or authored occurrence. Use that declaration's real
        // owner so a query is rewritten at its caller, never executed in the
        // toolchain wrapper's package. A value receiver grants no such route.
        let declaration = match source.symbols.get(target).kind {
            symbols::SymbolKind::State => source.symbols.get(target).parent,
            symbols::SymbolKind::Machine => target,
            _ => return None,
        };
        let namespace = source.symbols.symbol_module(declaration);
        if qualifier.is_some_and(|qualifier| qualifier != namespace || !qualifier.is_valid())
            || !source.symbols.is_build_prelude_symbol(namespace)
            || source.symbols.get(namespace).kind != symbols::SymbolKind::Module
            || !source.symbols.is_build_prelude_symbol(declaration)
        {
            return None;
        }
        let name = source.symbols.name(declaration);
        let name = match (source.symbols.name(namespace), name) {
            ("BuildDeclarations", "entry" | "schema" | "provider") => name,
            ("ProductTypeSchema", "path") => "schema_path",
            ("ProductProviderRef", "path") => "provider_path",
            _ => return None,
        };
        let protocol = source.traits.iter().find(|definition| {
            definition.is_boundary
                && is_build_protocol(&source.symbols, definition.symbol, "BuildProductOperations")
        })?;
        source
            .trait_machine_signatures(protocol.machines)
            .iter()
            .find(|signature| signature.name.as_str() == name)
            .map(|signature| ProductQueryOperation {
                namespace: protocol.symbol,
                target: signature.symbol,
            })
    }

    pub(crate) fn lower(
        source: &SymbolResolvedTrees,
        target: &mut crate::source_state::TypedTrees,
        operation: ProductQueryOperation,
        arguments: Vec<ExpressionHandle>,
        span: source_text::SourceSpan,
        acknowledgement: language_core::CallOperationalAcknowledgement,
    ) -> Result<ExpressionHandle, Diagnostic> {
        let protocol = source
            .traits
            .iter()
            .find(|definition| definition.symbol == operation.namespace)
            .ok_or_else(|| {
                Diagnostic::error("Product query lost its toolchain protocol")
                    .with_source_span(span)
            })?;
        let signature = source
            .trait_machine_signatures(protocol.machines)
            .iter()
            .find(|signature| signature.symbol == operation.target)
            .ok_or_else(|| {
                Diagnostic::error("Product query lost its exact operation").with_source_span(span)
            })?;
        let table = &mut target.expression_table;
        let mut members = Default::default();
        let mut symbols = Default::default();
        table.push_name_path_member(&mut members, lower_name(&protocol.name));
        table.push_name_path_member_symbol(&mut symbols, protocol.symbol);
        let receiver = table.insert(ExpressionNode::Name(TableNamePath::new(
            members,
            symbols,
            protocol.symbol,
            protocol.symbol,
        )));
        let arguments = table.insert_expression_handles(arguments);
        let expression = table.insert(ExpressionNode::Call(TableCallExpression {
            runtime_call: None,
            authored_call_selection: None,
            authored_call_binding: None,
            authored_machine_application: Default::default(),
            exact_coercion_target: Default::default(),
            requirement_application: Default::default(),
            receiver,
            target_symbol: operation.target,
            static_machine_parameter: Default::default(),
            callback_result_relation: Default::default(),
            target: lower_name(&signature.name),
            static_requirement_dispatch: None,
            machine_arguments: Box::default(),
            quotient_operation: None,
            private_layout_operation: None,
            installed_interrupt_operation: None,
            layout_query: None,
            native_code_layout: None,
            build_selection: Default::default(),
            arguments,
            evidence_arguments: Box::default(),
            operational_acknowledgement: acknowledgement,
        }));
        table.set_source_span(expression, span);
        Ok(expression)
    }
}

pub(crate) mod product_selections {
    use crate::declaration_selection;
    use crate::declaration_selection::BuildOperation;
    use crate::declaration_selection::BuildSelectionRequest;
    use crate::declaration_selection::ProductDeclarationOperand;
    use crate::declaration_selection::ProductDeclarationRequest;
    use crate::declaration_selection::ProductOperandRole;
    use crate::expressions::expression::lower_static_machine_argument;
    use crate::source_symbols::JoinedPath;
    use diagnostics::Diagnostic;

    pub(crate) struct Request {
        pub request: crate::source_state::expression::BuildSelectionRequest,
        pub inputs: Vec<crate::source_state::expression::BuildSelectionInput>,
    }

    /*
        `builder.tests.group<Requirement>()` is the testing facet's spelling of
        a designated Build registration (wiki/spec/build/testing.md). It shares
        the one designated-operand carrier with `Build::<operation><…>(builder)`:
        the `tests` facet becomes the one explicit argument and the Build
        prelude module the namespace, so typing, checking, execution and admission
        never see a second receiver-shaped route. A resolved user method keeps
        ordinary resolution; only the unresolved toolchain spelling with no
        ordinary arguments takes this route. The evaluator authenticates the
        activation's original tests facet when the registration executes and
        returns the checked mutable reference to that group's configuration.
    */
    pub(crate) fn test_group_facet(
        source: &crate::source_resolved::SymbolResolvedTrees,
        expressions: &crate::source_resolved::expression::ExpressionTable,
        receiver: crate::source_resolved::expression::ExpressionHandle,
        target: symbols::SymbolHandle,
        name: &str,
        ordinary_count: usize,
    ) -> Option<symbols::SymbolHandle> {
        use crate::source_resolved::expression::ExpressionNode;
        if !BuildOperation::from_call_target(name).is_some_and(BuildOperation::uses_tests_facet)
            || target.is_valid()
            || ordinary_count != 0
            || !receiver.is_valid()
        {
            return None;
        }
        let facet = match expressions.expression(receiver) {
            ExpressionNode::Member(member) => {
                member.case_variant.is_none() && member.member.as_str() == "tests"
            }
            ExpressionNode::Name(path) => {
                path.members.count() >= 2
                    && expressions
                        .name_path_members(path.members)
                        .last()
                        .is_some_and(|member| member.as_str() == "tests")
            }
            _ => false,
        };
        if !facet {
            return None;
        }
        source
            .symbols
            .find_top_level_by_name_and_kinds_from_source_matching(
                "Build",
                &[symbols::SymbolKind::Module],
                expressions.source_span(receiver),
                |namespace| source.symbols.is_build_prelude_symbol(namespace),
            )
    }

    pub(crate) fn request(
        source: &crate::source_resolved::SymbolResolvedTrees,
        typed: &mut crate::source_state::TypedTrees,
        exposure: Option<declaration_selection::AuthoredDeclarationSelectionExposure>,
        occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
        namespace: symbols::SymbolHandle,
        target: symbols::SymbolHandle,
        name: &str,
        operands: &[crate::source_resolved::expression::StaticMachineArgument],
        ordinary_count: usize,
        evidence_count: usize,
        span: source_text::SourceSpan,
    ) -> Result<Option<Request>, Diagnostic> {
        // The Build prelude's operations live in its module `Build`, and
        // static normalization folds a module qualifier into the written
        // name. A designated operation has no declaration for that name to
        // resolve to, so its call arrives as `Build::bind_native` with no namespace
        // symbol at all. Read the qualifier back as the prelude module it
        // names, the same lookup the testing facet uses; any other qualifier
        // names no Build operation and stays an ordinary unresolved call.
        let (namespace, name) = match name.rsplit_once("::") {
            Some((qualifier, operation)) if !namespace.is_valid() && !target.is_valid() => (
                source
                    .symbols
                    .find_top_level_by_name_and_kinds_from_source_matching(
                        qualifier,
                        &[symbols::SymbolKind::Module],
                        span,
                        |namespace| source.symbols.is_build_prelude_symbol(namespace),
                    )
                    .unwrap_or_else(symbols::SymbolHandle::invalid),
                operation,
            ),
            _ => (namespace, name),
        };
        if target.is_valid() && source.symbols.is_build_prelude_symbol(target) {
            use crate::declaration_selection::EnumExclusionRequest;
            use crate::declaration_selection::ExclusionVocabulary;
            // The call resolved into the prelude, so the prelude machine it
            // calls names the operation. A call resolves to its callee's
            // entry state, whose parent is that machine. The written name
            // keeps its `Build::` qualifier here (only an unresolved call has
            // it folded away above), so matching the text never recognised
            // `Build::exclude_crash`: the Build ran it as the empty prelude
            // body and the Product never saw the exclusion.
            let callee = match source.symbols.get(target).kind {
                symbols::SymbolKind::State => source.symbols.get(target).parent,
                _ => target,
            };
            let vocabulary = match source.symbols.name(callee) {
                "exclude_crash" => Some(ExclusionVocabulary::CrashCause),
                "exclude_physical_authority" => Some(ExclusionVocabulary::PhysicalAuthorityClass),
                _ => None,
            };
            if let Some(vocabulary) = vocabulary {
                if ordinary_count != 2 || evidence_count != 0 || !operands.is_empty() {
                    return Err(Diagnostic::error(
                    "behavior exclusion requires its mutable Build and one evaluated enum value",
                )
                .with_source_span(span));
                }
                return Ok(Some(Request {
                    request: BuildSelectionRequest::Exclusion(EnumExclusionRequest {
                        source_span: span,
                        vocabulary,
                    }),
                    inputs: Vec::new(),
                }));
            }
        }
        let Some(operation) = BuildOperation::from_call_target(name)
            .filter(|operation| operation.has_designated_operands())
        else {
            return Ok(None);
        };
        if target.is_valid()
            || !namespace.is_valid()
            || !source.symbols.is_build_prelude_symbol(namespace)
            || source.symbols.get(namespace).kind != symbols::SymbolKind::Module
            || source.symbols.name(namespace) != "Build"
        {
            return Ok(None);
        }
        let operand_count_valid = if operation == BuildOperation::ProviderReadiness {
            operands.len() == 2
        } else {
            operation.product_operand_count_valid(operands.len())
        };
        if !operand_count_valid
            || evidence_count != 0
            || if operation == BuildOperation::NativeBinding {
                ordinary_count != 3
            } else if operation == BuildOperation::ProviderSelection {
                !(1..=3).contains(&ordinary_count)
            } else {
                ordinary_count != 1
            }
        {
            return Err(Diagnostic::error(format!(
            "{} requires {} and {}",
            operation.authored_spelling(),
            match operation {
                BuildOperation::NativeBinding => "one exact requirement operand",
                BuildOperation::EnableUnsafe | BuildOperation::ServiceExclusion
                | BuildOperation::ServiceAudit
                | BuildOperation::BoundaryAcceptance => "one bare declaration operand",
                BuildOperation::TestGroupRegistration => "one exact trait machine requirement and an optional adapter machine",
                BuildOperation::WireCompatibilityRequest =>
                    "four schema declaration operands and compatibility facts",
                _ => "two bare declaration operands",
            },
            if operation == BuildOperation::NativeBinding {
                "its explicit mutable Build, catalog target and owned native locator arguments"
            } else if operation == BuildOperation::ProviderSelection {
                "its mutable Build, optionally followed by a target or composition mode, or a target and an issued group or composition mode"
            } else {
                "its explicit mutable Build argument"
            },
        ))
        .with_source_span(span));
        }
        let requirement = if matches!(
            operation,
            BuildOperation::ProviderReadiness | BuildOperation::ServiceDescription | BuildOperation::EnableUnsafe
        ) {
            let operand =
                lower_static_machine_argument(Some(source), typed, exposure, &operands[0])?;
            let reference = typed
                .static_operand_type_reference(&operand)
                .map_err(|reason| Diagnostic::error(reason).with_source_span(span))?;
            let requirement = typed.type_reference_table.type_symbol(reference);
            if !source
                .traits
                .iter()
                .any(|definition| definition.symbol == requirement && definition.is_boundary)
            {
                return Err(Diagnostic::error("Build selection requires an exact boundary service in the supplied Build sources")
                .with_source_span(span));
            }
            Some(reference)
        } else {
            None
        };
        let mut inputs = Vec::new();
        for (position, operand) in operands.iter().enumerate() {
            if let Some(occurrence) = operand.authored_selection {
                if !occurrences.contains(&occurrence) {
                    return Err(Diagnostic::error(
                        "Build static input belongs to another original call",
                    )
                    .with_source_span(span));
                }
                let selection = typed
                    .authored_declaration_selections()
                    .get(occurrence)
                    .ok_or_else(|| {
                        Diagnostic::error("Build input retains an unknown authored selection")
                            .with_source_span(span)
                    })?;
                if selection.top_level_static_argument_position() != Some(position) {
                    return Err(Diagnostic::error(
                        "Build input selection has another original argument position",
                    )
                    .with_source_span(span));
                }
                inputs.push(crate::source_state::expression::BuildSelectionInput {
                    occurrence,
                    argument_ordinal: u32::try_from(position).map_err(|_| {
                        Diagnostic::error("Build static argument position exceeds u32")
                    })?,
                    resolved_target: operand.authored_selection_target,
                    target: selection.target(),
                });
            } else if operand.symbol.is_valid()
                && !matches!(
                    source.symbols.get(operand.symbol).kind,
                    symbols::SymbolKind::Local
                        | symbols::SymbolKind::Parameter
                        | symbols::SymbolKind::TypeParameter
                        | symbols::SymbolKind::ConformanceParameter
                        | symbols::SymbolKind::MachineParameter
                        | symbols::SymbolKind::PropositionParameter
                        | symbols::SymbolKind::PropositionMachineParameter
                )
                && operand.path.iter().any(|name| name.is_source_backed())
            {
                return Err(Diagnostic::error(
                    "Build declaration input has no exact authored argument attachment",
                )
                .with_source_span(span));
            }
        }
        let first_designated = usize::from(requirement.is_some());
        let operands = operands.iter().enumerate().skip(first_designated).map(|(original_position, operand)| {
        let position = original_position - first_designated;
        let nominal_application = operand.application.is_some() && (matches!(operation.product_operand_role(position), Some(ProductOperandRole::BoundarySubject | ProductOperandRole::Provider | ProductOperandRole::RootGrantSubject | ProductOperandRole::TestRequirement)) || operation == BuildOperation::NativeBinding);
        if operand.type_reference.is_valid() || (operand.application.is_some() && !nominal_application)
            || operand.const_literal.is_some() || operand.evidence_projection.is_some()
            || operand.path.is_empty() {
            return Err(Diagnostic::error("Build selection operands must name bare declarations, not applied types, conformance applications, values or projections")
                .with_source_span(span));
        }
        let first = operand.path.first().expect("nonempty path checked").source_span();
        let last = operand.path.last().expect("nonempty path checked").source_span();
        if first.source_id != last.source_id || first.span.start >= last.span.end {
            return Err(Diagnostic::error("Product operand has no single authored source coordinate")
                .with_source_span(span));
        }
        let application = if nominal_application {
            let captured = crate::expressions::capture_product_operands::capture(
                source, typed, exposure, occurrences, operand,
                u32::try_from(original_position).map_err(|_| Diagnostic::error("Build static argument position exceeds u32"))?,
            )?;
            inputs.extend(captured.inputs);
            Some(std::sync::Arc::new(captured.graph))
        } else {
            None
        };
        let leading = source_text::SourceSpan::new(first.source_id, source_text::Span::new(first.span.start, last.span.end));
        let source_span = application.as_ref().map_or(leading, |graph| graph.authored_operand_span(leading));
        let mut path = operand.path.joined_path();
        if operation.product_operand_role(position) == Some(ProductOperandRole::TestRequirement)
            && let Some(graph) = application.as_deref()
        {
            let root = graph.operands.get(graph.root);
            let member = graph.applications.get(root.application).member;
            if !graph.operands.is_valid(member) {
                return Err(Diagnostic::error("an applied test group must name a member of its concrete trait application")
                    .with_source_span(source_span));
            }
            let member = graph.operands.get(member);
            let [name] = graph.names.span_or_empty(member.path) else {
                return Err(Diagnostic::error("a test group application must select one trait machine requirement")
                    .with_source_span(source_span));
            };
            if member.application.is_valid() || member.structural_type.is_valid()
                || member.integer.is_some() || member.projection.is_some()
            {
                return Err(Diagnostic::error("an applied test group must name a concrete trait machine requirement")
                    .with_source_span(source_span));
            }
            path.push_str("::");
            path.push_str(&name.text);
        }
        Ok(ProductDeclarationOperand { application, path, source_span })
    }).collect::<Result<Vec<_>, Diagnostic>>()?.into_boxed_slice();
        inputs.sort_by_key(|input| (input.argument_ordinal, input.occurrence.ordinal()));
        for pair in inputs.windows(2) {
            if pair[0].argument_ordinal == pair[1].argument_ordinal
                && pair[0].occurrence == pair[1].occurrence
                && pair[0].target != pair[1].target
            {
                return Err(Diagnostic::error(
                    "Build input occurrence changes its exact ledger target",
                )
                .with_source_span(span));
            }
        }
        inputs.dedup();
        let request = if let Some(requirement) = requirement
            && matches!(operation, BuildOperation::ServiceDescription | BuildOperation::EnableUnsafe)
        {
            use crate::declaration_selection::BuildServiceOperation;
            use language_core::core_vocabulary::CoreVocabulary;
            let use_service = if operation == BuildOperation::EnableUnsafe {
                let symbol = typed.type_reference_table.type_symbol(requirement);
                let Some(CoreVocabulary::UnsafeAtom(atom)) = source.symbols.core_vocabulary(symbol) else {
                    return Err(Diagnostic::error(
                        "Build::enable_unsafe requires a specific Unsafe atom declared by core",
                    ).with_source_span(span));
                };
                BuildServiceOperation::EnableUnsafe(atom)
            } else {
                BuildServiceOperation::Describe
            };
            BuildSelectionRequest::Service {
                operation: use_service,
                source_span: span,
                requirement,
            }
        } else if let Some(requirement) = requirement {
            BuildSelectionRequest::ProviderReadiness(
                declaration_selection::ProviderReadinessRequest {
                    source_span: span,
                    requirement,
                    backing: operands[0].clone(),
                },
            )
        } else {
            BuildSelectionRequest::Declaration(std::sync::Arc::new(ProductDeclarationRequest {
                source_span: span,
                operation,
                operands,
            }))
        };
        Ok(Some(Request { request, inputs }))
    }
}

pub(crate) mod qualification_casts {
    use crate::declaration_selection::AuthoredDeclarationSelectionKind;
    use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding;
    use crate::declaration_selection::AuthoredDeclarationSelectionTarget;
    use crate::expressions::operand_owners::CohortOperandOwners;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::ExpressionNode;
    use crate::source_state::types::{
        DomainConstraint, TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode,
    };
    use crate::tables::expression_table;
    use crate::types::type_reference::domain_constraints::normalize_domain_constraints_for_type;
    use diagnostics::Diagnostic;
    use symbols::SymbolHandle;

    pub(crate) fn normalize_qualification_casts_in_cohort(
        source: &crate::source_resolved::SymbolResolvedTrees,
        program: &mut TypedTrees,
        cohort: &crate::lowerer::TypingCohort<'_>,
        owners: &mut CohortOperandOwners,
        cast_destinations: &[TypeReferenceHandle],
    ) -> Result<(), Diagnostic> {
        let expression_frontier = cohort.typed_expressions;
        let sites = expression_table(program)
            .iter_expressions_from(expression_frontier + 1)
            .filter_map(|(handle, expression)| {
                let ExpressionNode::Cast(_) = expression else {
                    return None;
                };
                Some(handle)
            })
            .collect::<Vec<_>>();
        // A value cast's declared target supplies its result type before an
        // enclosing operator or domain-entry run reads that operand. Checking
        // the conversion itself still belongs to the lowered-form checker.
        for handle in &sites {
            let cast = *program.expression_table.cast_node(*handle).unwrap();
            if !cast.semantic_domain.is_empty() || cast.form.entry().is_some() {
                continue;
            }
            let result = if cast.domain == numerics::arithmetic::ArithmeticDomain::Exact {
                Some(cast.target_type)
            } else if let TypeReferenceNode::Named { symbol, .. } = program
                .type_reference_table
                .type_reference(cast.target_type)
            {
                program
                    .type_reference_table
                    .find_arithmetic_result_type_reference(*symbol, cast.domain)
            } else {
                program
                    .type_reference_table
                    .find_policy_qualified_type_reference(cast.target_type, cast.domain)
            };
            let result = result.unwrap_or_default();
            if let ExpressionNode::Cast(target) = program.expression_table.expression_mut(*handle) {
                target.result_type = result;
            }
            if result.is_valid() {
                owners.propagate_expression(program, *handle);
            }
        }
        crate::expressions::expression_meanings::prepare_in_cohort(
            source,
            program,
            cohort,
            owners,
            cast_destinations,
        )?;
        let mut updates = Vec::with_capacity(sites.len());
        let mut types = crate::types::typing_queries::DeclaredExpressionTypes::default();
        let mut mutated_casts = Vec::new();

        for handle in sites {
            let cast = *program.expression_table.cast_node(handle).unwrap();
            if cast.form == language_core::CastForm::Value && cast.semantic_domain.is_empty() {
                owners.ensure(program, cohort);
                let mut carriers = owners
                    .expression_owners(handle)
                    .map(|owner| types.get(program, owner, cast.value));
                if let Some(Some(carrier)) = carriers.next()
                    && carriers.all(|other| other == Some(carrier))
                    && let ExpressionNode::Cast(row) =
                        program.expression_table.expression_mut(handle)
                {
                    row.operand_type = carrier;
                    mutated_casts.push(handle);
                }
            }
            // A run typing deferred to its declaration has no types to settle.
            if cast.form.entry().is_some() && !cast.result_type.is_valid() {
                continue;
            }
            // Policy entries were accounted together; ordinary value casts
            // already retain the result of their declared target above.
            if cast.semantic_domain.is_empty() {
                continue;
            }
            let matching_occurrences = expression_table(program)
                .authored_selection_occurrences(handle)
                .filter(|occurrence| {
                    program
                        .authored_declaration_selections()
                        .get(*occurrence)
                        .is_some_and(|selection| {
                            selection.kind() == AuthoredDeclarationSelectionKind::DomainMembership
                        })
                })
                .collect::<Vec<_>>();
            let [authored_occurrence] = matching_occurrences.as_slice() else {
                return Err(Diagnostic::error(format!(
                    "semantic qualification cast retains {} authored domain-selection occurrences; expected exactly one",
                    matching_occurrences.len(),
                )));
            };
            let authored_occurrence = *authored_occurrence;
            let Some(authored_selection) = program
                .authored_declaration_selections()
                .get(authored_occurrence)
            else {
                return Err(Diagnostic::error(
                    "semantic qualification cast retains an unknown authored domain-selection occurrence",
                ));
            };
            if authored_selection.source_span().span.start
                >= authored_selection.source_span().span.end
                || !matches!(
                    authored_selection.target(),
                    AuthoredDeclarationSelectionTarget::LateBound(
                        AuthoredDeclarationSelectionLateBinding::CheckedDomainMembership
                    ) | AuthoredDeclarationSelectionTarget::Resolved(_)
                )
            {
                return Err(
                Diagnostic::error(
                    "semantic qualification cast authored domain custody is empty or has the wrong binding family",
                )
                .with_source_span(authored_selection.source_span()),
            );
            }
            if cast.form.entry().is_some() {
                // Accounting selected this entry against both sides of the cast.
                // In particular, its result can have removed the domain's carrier
                // qualifications. Finalize the original selection at its source.
                updates.push((
                    handle,
                    authored_occurrence,
                    cast.semantic_domain_symbol,
                    cast.semantic_domain_id,
                ));
                continue;
            }
            let name = expression_table(program).name_path_string(cast.semantic_domain);
            let arguments = program
                .type_reference_table
                .type_reference_handles(cast.semantic_domain_arguments)
                .to_vec();
            let carrier = cast.target_type;
            let matches =
                crate::types::type_reference::domain_constraints::select_domain_candidates(
                    source,
                    program,
                    carrier,
                    &name,
                    Some(authored_selection.source_span()),
                    SymbolHandle::invalid(),
                    &arguments,
                );
            let [domain] = matches.as_slice() else {
                updates.push((
                    handle,
                    authored_occurrence,
                    SymbolHandle::invalid(),
                    semantic_vocabulary::SemanticDomainId::NULL,
                ));
                continue;
            };
            let index_parameters = crate::source_state::domain::index_parameters(program, domain);
            if arguments.len() != index_parameters.len() {
                return Err(Diagnostic::error(format!(
                    "domain family `{}` requires {} closed index argument(s), but {} were supplied by `as ... in {name}`",
                    domain.name,
                    index_parameters.len(),
                    arguments.len(),
                )));
            }
            let (semantic_id, supplied) =
                crate::types::type_reference::selected_domain_application(
                    program,
                    domain.symbol,
                    carrier,
                    cast.semantic_domain_arguments,
                )?;
            if let ExpressionNode::Cast(selected) = program.expression_table.expression_mut(handle)
            {
                selected.semantic_domain_arguments = supplied;
            }
            mutated_casts.push(handle);
            updates.push((handle, authored_occurrence, domain.symbol, semantic_id));
        }

        let mut selections = program.authored_declaration_selections().clone();
        for (_, authored_occurrence, domain, _) in &updates {
            if !domain.is_valid() {
                continue;
            }
            if let Some(resolved) = selections
                .get(*authored_occurrence)
                .and_then(|selection| selection.target().as_resolved().copied())
            {
                if resolved.selected_symbol() != *domain {
                    return Err(Diagnostic::error(
                        "copied qualification cast changes its authored domain declaration",
                    ));
                }
                continue;
            }
            selections
                .finalize_late_bound(
                    *authored_occurrence,
                    AuthoredDeclarationSelectionLateBinding::CheckedDomainMembership,
                    *domain,
                )
                .map_err(|error| {
                    Diagnostic::error(format!(
                        "failed to finalize semantic qualification-cast domain custody: {error:?}",
                    ))
                })?;
        }
        program.retain_authored_declaration_selections(selections);

        for (handle, _, domain, semantic_id) in updates {
            let Some(authored) = program.expression_table.cast_node(handle) else {
                continue;
            };
            let authored = *authored;
            if authored.form.entry().is_some() {
                continue;
            }
            let result_type = if let Some(declaration) = program.domain_definition(domain) {
                let qualification = DomainConstraint {
                    name: declaration.name.clone(),
                    symbol: domain,
                    arguments: program
                        .type_reference_table
                        .type_reference_handles(authored.semantic_domain_arguments)
                        .to_vec(),
                    ..DomainConstraint::default()
                };
                let constraints = program
                    .type_reference_table
                    .insert_constraints([TypeConstraintNode::Domain(qualification)]);
                let result = program
                    .type_reference_table
                    .insert(TypeReferenceNode::Constrained {
                        base_type: authored.target_type,
                        constraints,
                    });
                normalize_domain_constraints_for_type(source, program, result)?;
                result
            } else {
                TypeReferenceHandle::invalid()
            };
            let ExpressionNode::Cast(cast) = program.expression_table.expression_mut(handle) else {
                continue;
            };
            cast.semantic_domain_symbol = domain;
            cast.semantic_domain_id = semantic_id;
            cast.result_type = result_type;
            if cast.form.is_recast() && result_type.is_valid() {
                cast.target_type = result_type;
            }
            if result_type.is_valid() {
                mutated_casts.push(handle);
            }
        }
        owners.propagate_expressions(program, mutated_casts);
        owners.sync_applications(program);
        Ok(())
    }
}
