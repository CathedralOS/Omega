#[cfg(test)]
use super::{
    DeclarationSelection, visit_alias, visit_const, visit_data, visit_declarations, visit_machine,
    visit_trait,
};
use super::{StaticArgumentCall, TypeOccurrence, TypeOccurrences, TypedReferences, visit_program};
use crate::source_state::{TypedTrees, expression::ExpressionHandle, types::TypeReferenceHandle};
use symbols::SymbolHandle;
#[cfg(test)]
use symbols::SymbolKind;

pub(crate) mod call_applications {
    use crate::source_state::{
        TypedTrees, expression::ExpressionNode, expression::StaticMachineArgument,
    };
    use symbols::SymbolHandle;

    impl TypedTrees {
        pub fn retain_static_argument_contexts(&mut self) -> Result<(), &'static str> {
            use crate::source_state::expression::ExpressionHandle;
            use crate::source_state::references::{TypedReferences, visit_program};

            struct SourceCalls<'a> {
                program: &'a TypedTrees,
                owner: SymbolHandle,
                outer: Vec<SymbolHandle>,
                visited: crate::source_state::references::ScopedOccurrences<ExpressionNode>,
                expressions: Vec<(ExpressionHandle, SymbolHandle)>,
            }
            impl Extend<SymbolHandle> for SourceCalls<'_> {
                fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, _: T) {}
            }
            impl TypedReferences for SourceCalls<'_> {
                fn collects_symbols(&self) -> bool {
                    false
                }
                fn derived_declaration_references(&self) -> bool {
                    false
                }
                fn declaration(&mut self, owner: SymbolHandle) -> bool {
                    self.owner = owner;
                    self.outer.clear();
                    true
                }
                fn enter_lexical_scope(&mut self, owner: SymbolHandle) {
                    self.outer.push(self.owner);
                    if owner.is_valid() {
                        self.owner = owner;
                    }
                }
                fn leave_lexical_scope(&mut self) {
                    if let Some(owner) = self.outer.pop() {
                        self.owner = owner;
                    }
                }
                fn expression(&mut self, expression: ExpressionHandle) -> bool {
                    if !self.visited.insert(self.owner, expression) {
                        return false;
                    }
                    if self
                        .program
                        .expression_table
                        .call_node(expression)
                        .is_some()
                    {
                        self.expressions.push((expression, self.owner));
                    }
                    true
                }
            }
            let mut roots = SourceCalls {
                program: self,
                owner: SymbolHandle::invalid(),
                outer: Vec::new(),
                visited: crate::source_state::references::ScopedOccurrences::with_slot_capacity(
                    self.expression_table.expression_count(),
                ),
                expressions: Vec::new(),
            };
            visit_program(self, &mut roots);
            let mut previous_owner = None;
            for (expression, owner) in roots.expressions {
                if previous_owner != Some(owner) {
                    self.begin_declaration_output();
                    previous_owner = Some(owner);
                }
                self.retain_call_static_argument_context_in_owner(expression, owner)?;
            }
            let statement_calls = self
                .machines()
                .iter()
                .flat_map(|machine| {
                    self.machine_states(machine).iter().flat_map(|state| {
                        self.body_statement_handles(state.statement_nodes)
                            .filter_map(|handle| {
                                self.statement_call_needs_static_argument_context(handle)
                                    .then_some((handle, machine.symbol))
                            })
                    })
                })
                .collect::<Vec<_>>();
            let mut previous_owner = None;
            for (handle, owner) in statement_calls {
                if previous_owner != Some(owner) {
                    self.begin_declaration_output();
                    previous_owner = Some(owner);
                }
                self.retain_statement_call_static_argument_context_in_owner(handle, owner)?;
            }
            Ok(())
        }

        /// Whether a statement call needs a retained source application context
        /// (its target, static arguments, and lexical owner).
        pub fn statement_call_needs_static_argument_context(
            &self,
            handle: crate::source_state::statement::StatementHandle,
        ) -> bool {
            let Some(call) = self.statement_table.statement(handle).as_call() else {
                return false;
            };
            call.authored_machine_application.is_valid()
                || !call.machine_arguments.is_empty()
                || has_region_telescope(self, call.target_symbol)
                || implementation_namespace(self, call.receiver_symbol)
                || (call.runtime_call.is_none()
                    && call.installed_interrupt_operation.is_none()
                    && call.static_requirement_dispatch.is_none()
                    && self.trait_machine_signature(call.target_symbol).is_some())
                || (!call.static_machine_parameter.is_valid()
                    && call.static_requirement_dispatch.is_none()
                    && direct_declaration(self, call.target_symbol).is_some())
        }

        /// Gives the statement call at `handle` the same retained source
        /// application context that `retain_static_argument_contexts` builds,
        /// scoped to that single statement and its lexical owner `owner`.
        pub fn retain_statement_call_static_argument_context(
            &mut self,
            handle: crate::source_state::statement::StatementHandle,
            owner: SymbolHandle,
        ) -> Result<(), &'static str> {
            self.begin_declaration_output();
            self.retain_statement_call_static_argument_context_in_owner(handle, owner)
        }

        fn retain_statement_call_static_argument_context_in_owner(
            &mut self,
            handle: crate::source_state::statement::StatementHandle,
            owner: SymbolHandle,
        ) -> Result<(), &'static str> {
            let Some(mut call) = self.statement_table.statement(handle).as_call().cloned() else {
                return Ok(());
            };
            if let Some((_, query)) =
                crate::source_state::reflection::construction::selected_declaration_query(
                    self,
                    call.target_symbol,
                )
            {
                let arguments = self
                    .statement_table
                    .expression_handles(call.arguments)
                    .to_vec();
                self.retain_description_operand_sources(&arguments, owner, query)?;
            }
            let original_arguments = call.machine_arguments.clone();
            self.retain_static_operand_sources(&mut call.machine_arguments, owner)?;
            let declaration = (!call.static_machine_parameter.is_valid()
                && call.static_requirement_dispatch.is_none())
            .then(|| direct_declaration(self, call.target_symbol))
            .flatten();
            let application = if call.authored_machine_application.is_valid() {
                call.authored_machine_application
            } else {
                self.expression_table.retain_static_machine_application(
                    call.target_symbol,
                    call.target.clone(),
                    &call.machine_arguments,
                )
            };
            self.retain_application_source_context(application, owner, declaration);
            self.retain_application_operand_sources(
                application,
                &original_arguments,
                &call.machine_arguments,
            )?;
            let arguments = call.machine_arguments;
            let destination = self
                .statement_table
                .statement(handle)
                .as_call()
                .expect("retaining a source application does not replace its call");
            if destination.authored_machine_application == application
                && destination.machine_arguments == arguments
            {
                return Ok(());
            }
            let Some(call) = self.statement_table.call_mut(handle) else {
                unreachable!("retaining a source application does not replace its call");
            };
            call.authored_machine_application = application;
            call.machine_arguments = arguments;
            Ok(())
        }

        /// Gives the call at `expression` the source application an
        /// authored call has: its target, its static arguments and the
        /// declaration `owner` whose names those arguments use.
        ///
        /// The program-wide pass also revisits retained calls during a
        /// continuation. It rechecks their sources without rewriting rows
        /// whose prepared context is unchanged. Later call producers use
        /// the same operation for calls they introduce.
        pub fn retain_call_static_argument_context(
            &mut self,
            expression: crate::source_state::expression::ExpressionHandle,
            owner: SymbolHandle,
        ) -> Result<(), &'static str> {
            self.begin_declaration_output();
            self.retain_call_static_argument_context_in_owner(expression, owner)
        }

        fn retain_call_static_argument_context_in_owner(
            &mut self,
            expression: crate::source_state::expression::ExpressionHandle,
            owner: SymbolHandle,
        ) -> Result<(), &'static str> {
            let Some(mut call) = self.expression_table.call_node(expression).cloned() else {
                return Ok(());
            };
            if let Some((_, query)) =
                crate::source_state::reflection::construction::selected_declaration_query(
                    self,
                    call.target_symbol,
                )
            {
                let arguments = self
                    .expression_table
                    .expression_handles(call.arguments)
                    .to_vec();
                self.retain_description_operand_sources(&arguments, owner, query)?;
            }
            let original_arguments = call.machine_arguments.clone();
            self.retain_static_operand_sources(&mut call.machine_arguments, owner)?;
            // An ordinary call still has a source application when its
            // static tuple is empty. Result evidence and selected requirement
            // members need that exact declaration and lexical owner too.
            let declaration = (!call.static_machine_parameter.is_valid()
                && !call.requirement_application.is_valid()
                && call.static_requirement_dispatch.is_none())
            .then(|| direct_declaration(self, call.target_symbol))
            .flatten();
            if call.authored_machine_application.is_valid() {
                let application = call.authored_machine_application;
                self.retain_application_source_context(application, owner, declaration);
                self.retain_application_operand_sources(
                    application,
                    &original_arguments,
                    &call.machine_arguments,
                )?;
                if self
                    .expression_table
                    .call_node(expression)
                    .expect("retaining operand sources does not replace its call")
                    .machine_arguments
                    != call.machine_arguments
                {
                    let ExpressionNode::Call(destination) =
                        self.expression_table.expression_mut(expression)
                    else {
                        unreachable!("retaining operand sources does not replace its call");
                    };
                    destination.machine_arguments = call.machine_arguments;
                }
                return Ok(());
            }
            let namespace = self
                .expression_table
                .name_path_node(call.receiver)
                .map_or_else(SymbolHandle::invalid, |path| path.symbol);
            if call.machine_arguments.is_empty()
                && !has_region_telescope(self, call.target_symbol)
                && !implementation_namespace(self, namespace)
                && !(call.selects_only_nominal_route()
                    && self.trait_machine_signature(call.target_symbol).is_some())
                && declaration.is_none()
            {
                return Ok(());
            }
            let application = self.expression_table.retain_static_machine_application(
                call.target_symbol,
                call.target,
                &call.machine_arguments,
            );
            self.retain_application_source_context(application, owner, declaration);
            self.retain_application_operand_sources(
                application,
                &original_arguments,
                &call.machine_arguments,
            )?;
            let arguments = call.machine_arguments;
            let ExpressionNode::Call(call) = self.expression_table.expression_mut(expression)
            else {
                unreachable!("retaining a source application does not replace its call");
            };
            call.authored_machine_application = application;
            call.machine_arguments = arguments;
            Ok(())
        }

        fn retain_application_source_context(
            &mut self,
            application: crate::source_state::static_applications::StaticMachineApplicationHandle,
            owner: SymbolHandle,
            declaration: Option<SymbolHandle>,
        ) {
            let retained = self
                .expression_table
                .static_machine_application(application);
            let set_owner = !retained.lexical_owner.is_valid() && owner.is_valid();
            let set_declaration = !retained.binding_declaration.is_valid() && declaration.is_some();
            if set_owner || set_declaration {
                let retained = self
                    .expression_table
                    .static_machine_application_mut(application);
                if set_owner {
                    retained.lexical_owner = owner;
                }
                if set_declaration {
                    retained.binding_declaration =
                        declaration.expect("missing declaration was prepared");
                }
            }
        }

        // A selected member keeps its supplying type as well as its member
        // path. Capture that type here, before the ordinary data-application
        // owner prepares substituted fields; a later reader cannot infer
        // Cell<u32> from the shared declaration symbol Cell::value.
        fn retain_description_operand_sources(
            &mut self,
            arguments: &[crate::source_state::expression::ExpressionHandle],
            owner: SymbolHandle,
            query: language_core::core_vocabulary::ReflectionDeclaration,
        ) -> Result<(), &'static str> {
            for expression in arguments {
                // Preserve a type used as a declaration operand in the same
                // type-reference arena as a written type application. Generic
                // substitution can then close the operand before lowering.
                if query == language_core::core_vocabulary::ReflectionDeclaration::Fields
                    && let Ok(mut selected) = self.declaration_operand_from_expression(*expression)
                    && self.symbols.symbols().nodes().is_valid(selected.symbol)
                    && (self.symbols.builtin_type_atom(selected.symbol).is_some()
                        || matches!(
                            self.symbols.get(selected.symbol).kind,
                            symbols::SymbolKind::Data
                                | symbols::SymbolKind::TypeAlias
                                | symbols::SymbolKind::TypeParameter
                        ))
                    && selected
                        .application
                        .as_ref()
                        .is_none_or(|application| !application.member.is_valid())
                {
                    if selected.path.is_empty() {
                        selected.path =
                            Box::from([crate::source_state::name::Identifier::generated(
                                self.symbols.name(selected.symbol),
                            )]);
                    }
                    let reference =
                        self.static_operand_type_reference_in_scope(&selected, owner)?;
                    *self.expression_table.expression_mut(*expression) =
                        ExpressionNode::TypeExpression(reference);
                    continue;
                }
                if let Ok(mut selected) = self.declaration_operand_from_expression(*expression)
                    && self.symbols.symbols().nodes().is_valid(selected.symbol)
                    && matches!(
                        self.symbols.get(selected.symbol).kind,
                        symbols::SymbolKind::Machine | symbols::SymbolKind::State
                    )
                    && self.trait_machine_signature(selected.symbol).is_none()
                {
                    if selected.path.is_empty() {
                        selected.path =
                            Box::from([crate::source_state::name::Identifier::generated(
                                self.symbols.name(selected.symbol),
                            )]);
                    }
                    selected.type_reference = self
                        .prepare_callable_operand_application(&selected, owner)
                        .map(|(reference, _)| reference)
                        .unwrap_or_else(|_| {
                            crate::source_state::types::TypeReferenceHandle::invalid()
                        });
                    if selected.type_reference.is_valid()
                        && matches!(
                            self.expression_table.expression(*expression),
                            ExpressionNode::TypeExpression(_)
                        )
                    {
                        let replacement = ExpressionNode::TypeExpression(selected.type_reference);
                        if self.expression_table.expression(*expression) != &replacement {
                            *self.expression_table.expression_mut(*expression) = replacement;
                        }
                    } else {
                        let symbol = selected.symbol;
                        let previous = self.expression_table.name_path_node(*expression).copied();
                        let selection = previous
                            .filter(|path| {
                                self.expression_table.static_member(path.static_application)
                                    == Some(&selected)
                            })
                            .map(|path| path.static_application)
                            .unwrap_or_else(|| {
                                self.expression_table.insert_static_member(selected)
                            });
                        let mut path = previous.unwrap_or_default();
                        path.symbol = symbol;
                        path.head_symbol = symbol;
                        path.static_application = selection;
                        let replacement = ExpressionNode::Name(path);
                        if self.expression_table.expression(*expression) != &replacement {
                            *self.expression_table.expression_mut(*expression) = replacement;
                        }
                    }
                    continue;
                }
                let Some(path) = self.expression_table.name_path_node(*expression) else {
                    continue;
                };
                if !path.static_application.is_valid() {
                    continue;
                }
                let mut next = path.static_application;
                let mut visited = Vec::new();
                while next.is_valid() {
                    if visited.contains(&next) {
                        return Err("declaration operand has a cyclic member path");
                    }
                    visited.push(next);
                    let mut selected = self
                        .expression_table
                        .static_member(next)
                        .cloned()
                        .ok_or("declaration operand lost its retained member path")?;
                    let member = selected
                        .application
                        .as_ref()
                        .map_or_else(arena::Handle::invalid, |application| application.member);
                    if member.is_valid()
                        && self.symbols.symbols().nodes().is_valid(selected.symbol)
                        && matches!(
                            self.symbols.get(selected.symbol).kind,
                            symbols::SymbolKind::Data | symbols::SymbolKind::TypeAlias
                        )
                    {
                        let application = selected
                            .application
                            .as_mut()
                            .expect("member has an application");
                        application.member = arena::Handle::invalid();
                        self.retain_static_operand_sources(&mut application.arguments, owner)?;
                        if !selected.type_reference.is_valid() {
                            selected.type_reference =
                                self.static_operand_type_reference_in_scope(&selected, owner)?;
                        } else {
                            if !self
                                .type_reference_table
                                .contains_type_reference(selected.type_reference)
                            {
                                return Err("declaration operand has a stale supplying type");
                            }
                            if !self
                                .type_reference_table
                                .operand_lifetime_owner(selected.type_reference)
                                .is_valid()
                            {
                                self.type_reference_table.retain_operand_lifetime_owner(
                                    selected.type_reference,
                                    owner,
                                )?;
                            }
                        }
                        selected
                            .application
                            .as_mut()
                            .expect("source application remains retained")
                            .member = member;
                        if self.expression_table.static_member(next) != Some(&selected) {
                            *self
                                .expression_table
                                .static_member_mut(next)
                                .ok_or("declaration operand lost its prepared member path")? =
                                selected;
                        }
                    }
                    next = member;
                }
            }
            Ok(())
        }

        fn retain_static_operand_sources(
            &mut self,
            arguments: &mut [StaticMachineArgument],
            owner: SymbolHandle,
        ) -> Result<bool, &'static str> {
            // An unresolved child defers its enclosing application until
            // this same context pass runs after ordinary resolution.
            let mut complete = true;
            for argument in arguments {
                if argument.type_reference.is_valid() {
                    // A supplied Type already has its representation, but still
                    // needs its original scope before a call is copied.
                    self.type_reference_table
                        .retain_operand_lifetime_owner(argument.type_reference, owner)?;
                    continue;
                }
                if argument.evidence_projection.is_some()
                    || argument
                        .application
                        .as_ref()
                        .is_some_and(|application| application.member.is_valid())
                {
                    complete = false;
                    continue;
                }
                if let Some(application) = &mut argument.application
                    && !self.retain_static_operand_sources(&mut application.arguments, owner)?
                {
                    complete = false;
                    continue;
                }
                let names_type = self.symbols.symbols().nodes().is_valid(argument.symbol)
                    && (matches!(
                        self.symbols.get(argument.symbol).kind,
                        symbols::SymbolKind::BuiltinType
                            | symbols::SymbolKind::Data
                            | symbols::SymbolKind::TypeAlias
                    ) || self
                        .data_type_parameter_by_symbol(argument.symbol)
                        .is_some_and(|parameter| {
                            parameter.kind == crate::source_state::data::TypeParameterKind::Type
                        }));
                if names_type || argument.names_implementation(&self.symbols) {
                    if self.symbols.get(argument.symbol).kind == symbols::SymbolKind::Conformance {
                        let Some(declaration) = self.conformance_by_symbol(argument.symbol) else {
                            complete = false;
                            continue;
                        };
                        let application = argument.application.as_deref();
                        if self.conformance_type_parameters(declaration).len()
                            != application.map_or(0, |application| application.arguments.len())
                            || declaration.lifetime_parameters.len()
                                != application
                                    .map_or(0, |application| application.lifetime_arguments.len())
                        {
                            complete = false;
                            continue;
                        }
                    }
                    // Named types need the same retained source application as
                    // implementations. A later query cannot reconstruct one
                    // from its spelling after the call has been copied.
                    argument.type_reference =
                        self.static_operand_type_reference_in_scope(argument, owner)?;
                } else if !argument.symbol.is_valid()
                    && argument.const_literal.is_none()
                    && crate::source_state::static_const_argument_spelling(self, argument).is_none()
                {
                    complete = false;
                }
            }
            Ok(complete)
        }

        fn retain_application_operand_sources(
            &mut self,
            application: crate::source_state::static_applications::StaticMachineApplicationHandle,
            original: &[StaticMachineArgument],
            supplied: &[StaticMachineArgument],
        ) -> Result<(), &'static str> {
            use crate::source_state::static_applications::StaticMachineBindingValue;

            let owner = self.static_machine_application(application).lexical_owner;
            let has_arguments = !self
                .static_machine_application_arguments(application)
                .is_empty();
            if has_arguments {
                let mut arguments = self
                    .static_machine_application_arguments(application)
                    .to_vec();
                if arguments == original {
                    arguments.clone_from_slice(supplied);
                } else {
                    self.retain_static_operand_sources(&mut arguments, owner)?;
                }
                if self.static_machine_application_arguments(application) != arguments {
                    self.expression_table
                        .static_machine_application_arguments_mut(application)
                        .clone_from_slice(&arguments);
                }
                let declaration = self
                    .static_machine_application(application)
                    .binding_declaration;
                if self.machine_by_symbol(declaration).is_some() {
                    let selected = StaticMachineArgument {
                        symbol: declaration,
                        path: Box::from([self
                            .static_machine_application(application)
                            .target
                            .clone()]),
                        application: Some(Box::new(
                            crate::source_state::expression::StaticSymbolApplication {
                                member: arena::Handle::invalid(),
                                lifetime_arguments: self
                                    .static_machine_application_lifetimes(application)
                                    .iter()
                                    .map(|binding| binding.argument.clone())
                                    .collect(),
                                arguments: arguments.into_boxed_slice(),
                            },
                        )),
                        ..StaticMachineArgument::default()
                    };
                    // Formation is shared with declaration operands. Unsupported
                    // applications remain requests of their ordinary consumer.
                    if let Ok((_, bindings)) =
                        self.prepare_callable_operand_application(&selected, owner)
                    {
                        self.expression_table
                            .set_static_machine_application_bindings(application, &bindings);
                    }
                }
            }
            if !self
                .static_machine_application_bindings(application)
                .is_empty()
            {
                let mut bindings = self
                    .static_machine_application_bindings(application)
                    .to_vec();
                for binding in &mut bindings {
                    match &mut binding.value {
                        StaticMachineBindingValue::Type(reference)
                        | StaticMachineBindingValue::Const(reference) => {
                            if reference.is_valid() {
                                self.type_reference_table
                                    .retain_operand_lifetime_owner(*reference, owner)?;
                            }
                        }
                        StaticMachineBindingValue::Machine(argument)
                        | StaticMachineBindingValue::Proof(argument)
                        | StaticMachineBindingValue::Conformance(argument) => {
                            self.retain_static_operand_sources(
                                std::slice::from_mut(argument),
                                owner,
                            )?;
                        }
                        _ => {}
                    }
                }
                if bindings != self.static_machine_application_bindings(application) {
                    self.expression_table
                        .set_static_machine_application_bindings(application, &bindings);
                }
            }
            Ok(())
        }
    }

    fn direct_declaration(program: &TypedTrees, target: SymbolHandle) -> Option<SymbolHandle> {
        program
            .machine_by_symbol(target)
            .or_else(|| program.machine_holding_state(target))
            .map(|machine| machine.symbol)
    }

    fn implementation_namespace(program: &TypedTrees, symbol: SymbolHandle) -> bool {
        symbol.is_valid()
            && (program.conformance_by_symbol(symbol).is_some()
                || program.symbols.get(symbol).kind == symbols::SymbolKind::ConformanceParameter)
    }

    fn has_region_telescope(program: &TypedTrees, target: SymbolHandle) -> bool {
        program
            .machine_by_symbol(target)
            .or_else(|| program.machine_holding_state(target))
            .is_some_and(|machine| !machine.lifetime_parameters.is_empty())
    }
}

#[cfg(test)]
use super::{ExpressionNode, TypeReferenceNode, conformance_occurrence_tests};

pub fn collect_authored_program_type_occurrences(program: &TypedTrees) -> Vec<TypeOccurrence> {
    let mut source = AuthoredTypeOccurrences(TypeOccurrences::default());
    visit_program(program, &mut source);
    source.0.types
}

#[cfg(test)]
pub fn authored_type_occurrences(
    program: &TypedTrees,
    owners: &[SymbolHandle],
) -> Vec<TypeOccurrence> {
    if owners.is_empty() {
        return Vec::new();
    }
    let mut requested = crate::storage::HandleSet::<symbols::Symbol>::new();
    let mut ancestors = Vec::new();
    let mut descriptions = Vec::new();
    let mut description_owners = crate::storage::HandleSet::<symbols::Symbol>::new();
    let mut scope = Vec::new();
    for &owner in owners {
        if !owner.is_valid() || requested.contains(&owner) {
            continue;
        }
        scope.clear();
        let mut current = owner;
        while current.is_valid() && !scope.contains(&current) {
            scope.push(current);
            current = program.symbols.get(current).parent;
        }
        let mut selected = None;
        let mut ambiguous = false;
        for &ancestor in &scope {
            match lexical_description(program, ancestor) {
                Ok(Some(description)) => {
                    selected = Some((ancestor, description));
                    break;
                }
                Ok(None) => {}
                Err(()) => {
                    ambiguous = true;
                    break;
                }
            }
        }
        if ambiguous {
            continue;
        }
        requested.insert(owner);
        ancestors.extend_from_slice(&scope);
        if let Some((symbol, description)) = selected
            && description_owners.insert(symbol)
        {
            descriptions.push(description);
        }
    }
    if requested.is_empty() {
        return Vec::new();
    }
    let mut source = AuthoredTypeOccurrences(TypeOccurrences {
        selection: DeclarationSelection::from_symbols(ancestors),
        ..TypeOccurrences::default()
    });
    visit_declarations(program, &mut source);
    for description in descriptions {
        match description {
            SourceDescription::Machine(machine) => visit_machine(program, &mut source, machine),
            SourceDescription::Data(definition)
                if program
                    .data_definition_by_symbol(definition.symbol)
                    .is_none()
                    && source.declaration(definition.symbol) =>
            {
                visit_data(program, &mut source, definition, None);
            }
            SourceDescription::Trait(definition)
                if program
                    .trait_definition_by_symbol(definition.symbol)
                    .is_none()
                    && source.declaration(definition.symbol) =>
            {
                visit_trait(program, &mut source, definition, None);
            }
            SourceDescription::Const(definition)
                if program
                    .const_declaration_by_symbol(definition.symbol)
                    .is_none()
                    && source.declaration(definition.symbol) =>
            {
                visit_const(program, &mut source, definition, None);
            }
            SourceDescription::Alias(definition)
                if program
                    .type_aliases()
                    .iter()
                    .all(|alias| alias.symbol != definition.symbol)
                    && source.declaration(definition.symbol) =>
            {
                visit_alias(program, &mut source, definition);
            }
            _ => {}
        }
    }
    source
        .0
        .types
        .into_iter()
        .filter(|occurrence| requested.contains(&occurrence.lexical_owner))
        .collect()
}

#[cfg(test)]
enum SourceDescription<'program> {
    Machine(&'program crate::source_state::machine::Machine),
    Data(&'program crate::source_state::data::DataDefinition),
    Trait(&'program crate::source_state::trait_definition::TraitDefinition),
    Const(&'program crate::source_state::constant::ConstDeclaration),
    Alias(&'program crate::source_state::type_aliases::TypeAliasDefinition),
}

#[cfg(test)]
fn lexical_description(
    program: &TypedTrees,
    symbol: SymbolHandle,
) -> Result<Option<SourceDescription<'_>>, ()> {
    macro_rules! header {
        ($current:expr, $table:ident, $variant:ident) => {
            consistent_header(
                $current,
                program
                    .tables
                    .$table
                    .iter()
                    .map(|(_, declaration)| declaration)
                    .filter(|declaration| declaration.symbol == symbol),
                PartialEq::eq,
            )
            .map(|description| description.map(SourceDescription::$variant))
        };
    }
    match program.symbols.get(symbol).kind {
        SymbolKind::Machine => header!(
            program.machine_declaration_for_lexical_scope(symbol),
            machines,
            Machine
        ),
        SymbolKind::Data => header!(
            program.data_definition_by_symbol(symbol),
            data_definitions,
            Data
        ),
        SymbolKind::Trait => header!(program.trait_definition_by_symbol(symbol), traits, Trait),
        SymbolKind::TypeAlias => header!(
            program
                .type_aliases()
                .iter()
                .find(|alias| alias.symbol == symbol),
            type_aliases,
            Alias
        ),
        SymbolKind::Const => consistent_header(
            program.const_declaration_by_symbol(symbol),
            program
                .tables
                .const_declarations
                .iter()
                .map(|(_, declaration)| declaration)
                .filter(|declaration| declaration.symbol == symbol),
            |left, right| {
                left.symbol == right.symbol
                    && left.is_public == right.is_public
                    && left.declared_type == right.declared_type
                    && left.initializer_source_span == right.initializer_source_span
                    && left.authored_initializer == right.authored_initializer
            },
        )
        .map(|description| description.map(SourceDescription::Const)),
        _ => Ok(None),
    }
}

#[cfg(test)]
fn consistent_header<'program, Declaration: 'program>(
    current: Option<&'program Declaration>,
    mut copies: impl Iterator<Item = &'program Declaration>,
    agrees: impl Fn(&Declaration, &Declaration) -> bool,
) -> Result<Option<&'program Declaration>, ()> {
    if current.is_some() {
        return Ok(current);
    }
    let Some(description) = copies.next() else {
        return Ok(None);
    };
    if copies.all(|copy| agrees(copy, description)) {
        Ok(Some(description))
    } else {
        Err(())
    }
}

struct AuthoredTypeOccurrences(TypeOccurrences);

impl Extend<SymbolHandle> for AuthoredTypeOccurrences {
    fn extend<Symbols: IntoIterator<Item = SymbolHandle>>(&mut self, _: Symbols) {}
}

impl TypedReferences for AuthoredTypeOccurrences {
    fn derived_declaration_references(&self) -> bool {
        false
    }
    fn declaration(&mut self, symbol: SymbolHandle) -> bool {
        self.0.declaration(symbol)
    }
    fn enter_lexical_scope(&mut self, owner: SymbolHandle) {
        self.0.enter_lexical_scope(owner);
    }
    fn leave_lexical_scope(&mut self) {
        self.0.leave_lexical_scope();
    }
    fn call_arguments(&mut self, program: &TypedTrees, call: StaticArgumentCall<'_>) -> bool {
        self.0.call_arguments(program, call)
    }
    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        self.0.type_reference(reference)
    }
    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        self.0.expression(expression)
    }
    fn mathematical_type(
        &mut self,
        reference: crate::source_state::mathematical::MathematicalTypeHandle,
    ) -> bool {
        self.0.mathematical_type(reference)
    }
}

#[cfg(test)]
mod authored_type_occurrence_tests {
    use super::*;

    fn contains(program: &TypedTrees, owner: SymbolHandle, reference: TypeReferenceHandle) -> bool {
        authored_type_occurrences(program, &[owner]).contains(&TypeOccurrence {
            lexical_owner: owner,
            reference,
        })
    }

    #[test]
    fn authored_call_actuals_and_cast_targets_exclude_computed_expression_types() {
        use crate::source_state::expression::{
            BinaryOperator, StaticMachineArgument, TableBinaryExpression, TableCastExpression,
        };
        let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
        let owner = symbols.insert_root(
            symbols::SymbolKind::Machine,
            symbols::SymbolNameRef::Static("owner"),
        );
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let mut ty = |name: &str| {
            program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: SymbolHandle::invalid(),
                    name: crate::source_state::name::Identifier::from(name),
                })
        };
        let authored_call = ty("AuthoredCallArgument");
        let authored_cast = ty("AuthoredCastTarget");
        let computed = ty("ComputedTypeOnly");
        let (call, _) = super::conformance_occurrence_tests::occurrence_call(&mut program, owner);
        let application = program.expression_table.retain_static_machine_application(
            SymbolHandle::invalid(),
            Default::default(),
            &[StaticMachineArgument {
                type_reference: authored_call,
                ..Default::default()
            }],
        );
        program
            .expression_table
            .static_machine_application_mut(application)
            .lexical_owner = owner;
        if let ExpressionNode::Call(call) = program.expression_table.expression_mut(call) {
            call.machine_arguments = Box::new([]);
            call.authored_machine_application = application;
        }
        let leaf = program
            .expression_table
            .insert(ExpressionNode::Boolean(true));
        let binary =
            program
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                    left: leaf,
                    right: leaf,
                    operator: BinaryOperator::Add,
                }));
        let cast = program
            .expression_table
            .insert(ExpressionNode::Cast(TableCastExpression {
                value: leaf,
                target_type: authored_cast,
                operand_type: Default::default(),
                recast_storage_type: Default::default(),
                result_type: computed,
                target_label: Default::default(),
                domain: numerics::arithmetic::ArithmeticDomain::Exact,
                semantic_domain: Default::default(),
                semantic_domain_arguments: Default::default(),
                semantic_domain_symbol: SymbolHandle::invalid(),
                semantic_domain_id: semantic_vocabulary::SemanticDomainId::NULL,
                form: language_core::cast_form::CastForm::Value,
            }));
        let elements = program
            .expression_table
            .insert_expression_handles([call, binary, cast]);
        let expression = program
            .expression_table
            .insert(ExpressionNode::ArrayLiteral(elements));
        let mut machine = crate::source_state::machine::Machine {
            symbol: owner,
            ..Default::default()
        };
        program.push_machine_owned_data(
            &mut machine,
            crate::source_state::machine::OwnedData {
                initial_value: expression,
                ..Default::default()
            },
        );
        program.push_machine(machine);
        for projected in [false, true] {
            if projected {
                program.roots.machines = Default::default();
            }
            assert!(contains(&program, owner, authored_call));
            assert!(contains(&program, owner, authored_cast));
            assert!(!contains(&program, owner, computed));
            let current = collect_authored_program_type_occurrences(&program);
            assert_eq!(
                current.contains(&TypeOccurrence {
                    lexical_owner: owner,
                    reference: authored_call
                }),
                !projected,
            );
            assert_eq!(
                current.contains(&TypeOccurrence {
                    lexical_owner: owner,
                    reference: authored_cast
                }),
                !projected,
            );
            assert!(
                !current
                    .iter()
                    .any(|occurrence| occurrence.reference == computed)
            );
        }
    }

    #[test]
    fn source_occurrences_survive_projection_without_derived_self_attestation() {
        let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
        let owner = symbols.insert_root(
            symbols::SymbolKind::Machine,
            symbols::SymbolNameRef::Static("source"),
        );
        let signature = symbols
            .insert_children(
                owner,
                [(
                    symbols::SymbolKind::Machine,
                    symbols::SymbolNameRef::Static("callback"),
                )],
            )
            .handle_at(0);
        let constant = symbols.insert_root(
            symbols::SymbolKind::Const,
            symbols::SymbolNameRef::Static("constant"),
        );
        let missing = symbols.insert_root(
            symbols::SymbolKind::Machine,
            symbols::SymbolNameRef::Static("missing"),
        );
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let reference = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let forged = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: SymbolHandle::invalid(),
                name: crate::source_state::name::Identifier::from("sidecar_only"),
            });
        let mut machine = crate::source_state::machine::Machine {
            symbol: owner,
            ..Default::default()
        };
        program.push_machine_owned_data(
            &mut machine,
            crate::source_state::machine::OwnedData {
                type_reference: reference,
                ..Default::default()
            },
        );
        machine.type_parameters =
            program
                .data_type_parameters
                .insert_many([crate::source_state::data::TypeParameter {
                    kind: crate::source_state::data::TypeParameterKind::Machine {
                        contract: crate::source_state::data::MachineParameterContract::Structural(
                            Box::new(crate::source_state::signature::StateSignature {
                                symbol: signature,
                                return_type: reference,
                                ..Default::default()
                            }),
                        ),
                    },
                    ..Default::default()
                }]);
        program.push_machine(machine.clone());
        program.push_const_declaration(crate::source_state::constant::ConstDeclaration {
            symbol: constant,
            declared_type: reference,
            ..Default::default()
        });
        program.data_implementation_applications.insert(
            crate::source_state::DataImplementationApplication {
                lexical_owner: owner,
                source_application: forged,
                ..Default::default()
            },
        );
        assert!(contains(&program, owner, reference));
        assert!(contains(&program, signature, reference));
        assert!(contains(&program, constant, reference));
        let batch = authored_type_occurrences(&program, &[owner, signature, owner]);
        assert_eq!(batch.len(), 2);
        assert!(batch.contains(&TypeOccurrence {
            lexical_owner: owner,
            reference
        }));
        assert!(batch.contains(&TypeOccurrence {
            lexical_owner: signature,
            reference
        }));
        assert!(!contains(&program, owner, forged));
        let current = collect_authored_program_type_occurrences(&program);
        for lexical_owner in [owner, signature, constant] {
            assert!(current.contains(&TypeOccurrence {
                lexical_owner,
                reference
            }));
        }
        assert!(
            !current
                .iter()
                .any(|occurrence| occurrence.reference == forged)
        );
        assert!(!contains(&program, missing, reference));
        assert!(!contains(
            &program,
            owner,
            TypeReferenceHandle::from_parts(reference.arena_index(), reference.generation() + 1),
        ));

        program.roots.machines = Default::default();
        assert!(program.machine_by_symbol(owner).is_none());
        assert!(
            collect_authored_program_type_occurrences(&program)
                == vec![TypeOccurrence {
                    lexical_owner: constant,
                    reference,
                }]
        );
        assert!(contains(&program, owner, reference));
        assert!(contains(&program, signature, reference));
        assert!(!contains(&program, owner, forged));
        assert!(program.machine_by_symbol(owner).is_none());
        let duplicate = program.tables.machines.insert(machine);
        assert!(contains(&program, owner, reference));
        program
            .tables
            .machines
            .get_mut(duplicate)
            .lifetime_parameters
            .push(crate::source_state::name::Identifier::from("conflicting"));
        assert!(!contains(&program, owner, reference));
        assert!(!contains(&program, signature, reference));
        assert!(
            authored_type_occurrences(&program, &[owner, signature, constant])
                == vec![TypeOccurrence {
                    lexical_owner: constant,
                    reference
                }]
        );
        let declaration = program
            .const_declaration_by_symbol(constant)
            .unwrap()
            .clone();
        program.roots.const_declarations = Default::default();
        assert!(contains(&program, constant, reference));
        let mut copy = declaration;
        copy.materialized_initializer = program
            .expression_table
            .insert(ExpressionNode::Boolean(true));
        let duplicate = program.tables.const_declarations.insert(copy);
        assert!(contains(&program, constant, reference));
        program
            .tables
            .const_declarations
            .get_mut(duplicate)
            .declared_type = forged;
        assert!(!contains(&program, constant, reference));
        assert!(!contains(&program, constant, forged));
    }
}
