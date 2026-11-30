/*
We track typed symbol, declaration, and call-application reference occurrences
(`references`) across `TypedTrees`.
*/

use crate::source_state::expression::BuildSelectionRequest;
use crate::source_state::machine::Machine;
use crate::source_state::mathematical::MathematicalTypeHandle;
use crate::source_state::static_applications::StaticMachineApplicationHandle;
use crate::source_state::{
    TypedTrees,
    domain::ProofFact,
    expression::{
        ExpressionHandle, ExpressionNode, StaticMachineArgument, TableCallExpression,
        TableMatchArm, TableNamePath,
    },
    machine::TraitConformance,
    proposition::{PropositionApplication, PropositionBinderArgumentKind, PropositionFormula},
    signature::{AuthoredInvocationTarget, SignatureContract},
    statement::{StatementHandle, StatementNode, StatementRootRole, TransitionTargetNode},
    types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode},
};
use symbols::SymbolHandle;

/// Semantic inputs of a type, including contracts carried by machine values.
/// Physical containment walks deliberately do not use this inventory.
#[derive(Default)]
pub struct TypeReferenceInputs {
    pub types: Vec<TypeReferenceHandle>,
    pub expressions: Vec<ExpressionHandle>,
    pub symbols: Vec<SymbolHandle>,
    contracts: Vec<crate::source_state::callable_values::RuntimeCallableContractHandle>,
    expand_types: bool,
}

impl Extend<SymbolHandle> for TypeReferenceInputs {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        for symbol in symbols {
            if symbol.is_valid() && !self.symbols.contains(&symbol) {
                self.symbols.push(symbol);
            }
        }
    }
}

impl TypedReferences for TypeReferenceInputs {
    fn derived_declaration_references(&self) -> bool {
        false
    }
    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        if self.types.contains(&reference) {
            return false;
        }
        self.types.push(reference);
        self.expand_types
    }
    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        if self.expressions.contains(&expression) {
            return false;
        }
        self.expressions.push(expression);
        true
    }
    fn callable_contract(
        &mut self,
        contract: crate::source_state::callable_values::RuntimeCallableContractHandle,
    ) -> bool {
        if self.contracts.contains(&contract) {
            return false;
        }
        self.contracts.push(contract);
        true
    }
}

pub fn type_reference_inputs(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
) -> TypeReferenceInputs {
    let mut inputs = TypeReferenceInputs {
        expand_types: true,
        ..Default::default()
    };
    visit_type_reference(program, &mut inputs, reference);
    inputs
}

pub fn signature_type_inputs(
    program: &TypedTrees,
    signature: &crate::source_state::signature::StateSignature,
) -> TypeReferenceInputs {
    let mut inputs = TypeReferenceInputs::default();
    visit_signature(program, &mut inputs, signature);
    inputs
}

pub(crate) mod source_occurrences {
    use super::{
        DeclarationSelection, HashSet, StaticArgumentCall, TypeOccurrence, TypeOccurrences,
        TypedReferences, visit_alias, visit_const, visit_data, visit_declarations, visit_machine,
        visit_program, visit_trait,
    };
    use crate::source_state::{
        TypedTrees, expression::ExpressionHandle, types::TypeReferenceHandle,
    };
    use symbols::{SymbolHandle, SymbolKind};

    pub(crate) mod call_applications {
        use crate::source_state::{
            TypedTrees, expression::ExpressionNode, expression::StaticMachineArgument,
        };
        use symbols::SymbolHandle;

        impl TypedTrees {
            pub fn retain_static_argument_contexts(&mut self) -> Result<(), &'static str> {
                use crate::source_state::expression::ExpressionHandle;
                use crate::source_state::references::{TypedReferences, visit_program};
                use crate::source_state::statement::StatementNode;

                struct SourceCalls<'a> {
                    program: &'a TypedTrees,
                    owner: SymbolHandle,
                    outer: Vec<SymbolHandle>,
                    visited: std::collections::HashSet<(SymbolHandle, ExpressionHandle)>,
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
                        if !self.visited.insert((self.owner, expression)) {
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
                    visited: Default::default(),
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
                                    let call = self.statement_table.statement(handle).as_call()?;
                                    (call.authored_machine_application.is_valid()
                                        || !call.machine_arguments.is_empty()
                                        || has_region_telescope(self, call.target_symbol)
                                        || implementation_namespace(self, call.receiver_symbol)
                                        || (call.runtime_call.is_none()
                                            && call.installed_interrupt_operation.is_none()
                                            && call.static_requirement_dispatch.is_none()
                                            && self
                                                .trait_machine_signature(call.target_symbol)
                                                .is_some())
                                        || (!call.static_machine_parameter.is_valid()
                                            && call.static_requirement_dispatch.is_none()
                                            && direct_declaration(self, call.target_symbol)
                                                .is_some()))
                                    .then(|| (handle, machine.symbol, call.clone()))
                                })
                        })
                    })
                    .collect::<Vec<_>>();
                let mut previous_owner = None;
                for (handle, owner, mut call) in statement_calls {
                    if previous_owner != Some(owner) {
                        self.begin_declaration_output();
                        previous_owner = Some(owner);
                    }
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
                        continue;
                    }
                    let StatementNode::Call(call) = self.statement_table.statement_mut(handle)
                    else {
                        unreachable!("retaining a source application does not replace its call");
                    };
                    call.authored_machine_application = application;
                    call.machine_arguments = arguments;
                }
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
                let set_declaration =
                    !retained.binding_declaration.is_valid() && declaration.is_some();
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
                        && let Ok(mut selected) =
                            self.declaration_operand_from_expression(*expression)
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
                            let replacement =
                                ExpressionNode::TypeExpression(selected.type_reference);
                            if self.expression_table.expression(*expression) != &replacement {
                                *self.expression_table.expression_mut(*expression) = replacement;
                            }
                        } else {
                            let symbol = selected.symbol;
                            let previous =
                                self.expression_table.name_path_node(*expression).copied();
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
                        if self.symbols.get(argument.symbol).kind
                            == symbols::SymbolKind::Conformance
                        {
                            let Some(declaration) = self.conformance_by_symbol(argument.symbol)
                            else {
                                complete = false;
                                continue;
                            };
                            let application = argument.application.as_deref();
                            if self.conformance_type_parameters(declaration).len()
                                != application.map_or(0, |application| application.arguments.len())
                                || declaration.lifetime_parameters.len()
                                    != application.map_or(0, |application| {
                                        application.lifetime_arguments.len()
                                    })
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
                        && crate::source_state::static_const_argument_spelling(self, argument)
                            .is_none()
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
                if !arguments.is_empty() && self.machine_by_symbol(declaration).is_some() {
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
                                arguments: arguments.clone().into_boxed_slice(),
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
                let original = self.static_machine_application_bindings(application);
                let mut bindings = original.to_vec();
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
                    || program.symbols.get(symbol).kind
                        == symbols::SymbolKind::ConformanceParameter)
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

    pub fn authored_type_occurrences(
        program: &TypedTrees,
        owners: &[SymbolHandle],
    ) -> Vec<TypeOccurrence> {
        let mut requested = HashSet::default();
        let mut ancestors = HashSet::default();
        let mut descriptions = Vec::new();
        let mut description_owners = HashSet::default();
        for &owner in owners {
            if !owner.is_valid() || requested.contains(&owner) {
                continue;
            }
            let mut scope = Vec::new();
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
            ancestors.extend(scope);
            if let Some((symbol, description)) = selected
                && description_owners.insert(symbol)
            {
                descriptions.push(description);
            }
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

    enum SourceDescription<'program> {
        Machine(&'program crate::source_state::machine::Machine),
        Data(&'program crate::source_state::data::DataDefinition),
        Trait(&'program crate::source_state::trait_definition::TraitDefinition),
        Const(&'program crate::source_state::constant::ConstDeclaration),
        Alias(&'program crate::source_state::type_aliases::TypeAliasDefinition),
    }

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

        fn contains(
            program: &TypedTrees,
            owner: SymbolHandle,
            reference: TypeReferenceHandle,
        ) -> bool {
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
            let (call, _) =
                super::conformance_occurrence_tests::occurrence_call(&mut program, owner);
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
            machine.type_parameters = program.data_type_parameters.insert_many([
                crate::source_state::data::TypeParameter {
                    kind: crate::source_state::data::TypeParameterKind::Machine {
                        contract: crate::source_state::data::MachineParameterContract::Structural(
                            crate::source_state::signature::StateSignature {
                                symbol: signature,
                                return_type: reference,
                                ..Default::default()
                            },
                        ),
                    },
                    ..Default::default()
                },
            ]);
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
                TypeReferenceHandle::from_parts(
                    reference.arena_index(),
                    reference.generation() + 1
                ),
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
}
pub use source_occurrences::{
    authored_type_occurrences, collect_authored_program_type_occurrences,
};

type HashSet<T> = std::collections::HashSet<T, arena::BuildIndexHasher>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum StaticArgumentRole {
    ValueDependency,
    DeclarationDescription,
}

#[derive(Clone, Copy)]
pub enum StaticArgumentCall<'call> {
    Expression(ExpressionHandle, &'call TableCallExpression),
    Statement(&'call crate::source_state::statement::TableCall),
}

impl<'call> StaticArgumentCall<'call> {
    pub fn applications(&self) -> impl Iterator<Item = StaticMachineApplicationHandle> + use<> {
        [self.application()]
            .into_iter()
            .filter(|application| application.is_valid())
    }

    pub fn application(&self) -> StaticMachineApplicationHandle {
        match self {
            Self::Expression(_, call) => call.authored_machine_application,
            Self::Statement(call) => call.authored_machine_application,
        }
    }

    pub fn registration_operation(&self, program: &TypedTrees) -> SymbolHandle {
        let application = self.application();
        if application.is_valid() {
            return program
                .static_machine_application(application)
                .registration_operation;
        }
        match self {
            Self::Expression(_, call) => call.target_symbol,
            Self::Statement(call) => call.target_symbol,
        }
    }

    pub fn lexical_owner(&self, program: &TypedTrees) -> SymbolHandle {
        let application = self.application();
        if application.is_valid() {
            program
                .static_machine_application(application)
                .lexical_owner
        } else {
            SymbolHandle::invalid()
        }
    }

    pub fn arguments(&self, program: &'call TypedTrees) -> &'call [StaticMachineArgument] {
        let application = self.application();
        if application.is_valid() {
            return program.static_machine_application_arguments(application);
        }
        match self {
            Self::Expression(_, call) => &call.machine_arguments,
            Self::Statement(call) => &call.machine_arguments,
        }
    }
}

pub type StaticArgumentClassifier = fn(&TypedTrees, StaticArgumentCall<'_>) -> StaticArgumentRole;

pub trait TypedReferences: Extend<SymbolHandle> {
    /// A static record parameter selects the requirement signatures of its
    /// declared schema even before the caller supplies a concrete record.
    fn static_parameter_type(&mut self, _program: &TypedTrees, _reference: TypeReferenceHandle) {}

    fn callable_use(&mut self, _: SymbolHandle) {}
    fn code_selection(&mut self, symbol: SymbolHandle) {
        self.extend([symbol]);
    }
    fn machine_value_dependencies(
        &mut self,
        program: &TypedTrees,
        value: &crate::source_state::callable_values::MachineValue,
    ) where
        Self: Sized,
    {
        visit_machine_value_dependencies(program, &mut CodeSelectionReferences(self), value);
    }
    fn callable_signature(&mut self, _: &crate::source_state::signature::StateSignature) {}
    /// A nominal binder selects a requirement and supplies its trait arguments.
    /// Some visitors also walk the materialized signature at that selection.
    fn expands_nominal_callback_binders(&self) -> bool {
        true
    }
    /// Inspect the concrete member operands required by an application occurrence.
    fn applied_data_members(&mut self, _: &TypedTrees, _: TypeReferenceHandle) {}
    /// Whether to visit this exact source view, before reporting or walking it.
    fn callable_signature_contents(
        &mut self,
        _: &crate::source_state::signature::StateSignature,
    ) -> bool {
        true
    }
    fn callable_contract(
        &mut self,
        _: crate::source_state::callable_values::RuntimeCallableContractHandle,
    ) -> bool {
        true
    }
    fn enter_lexical_scope(&mut self, _: SymbolHandle) {}
    fn leave_lexical_scope(&mut self) {}
    fn authored_selection(
        &mut self,
        _: crate::source_state::AuthoredDeclarationSelectionOccurrenceId,
    ) {
    }
    /// A type or domain declaration retained in an already-formed Product selection.
    fn product_type_input(
        &mut self,
        _: crate::source_state::types::ProductTypeInput,
        symbol: SymbolHandle,
    ) {
        self.extend([symbol]);
    }
    /// The head of an application formed by an exact Product operand.
    fn product_application_head(
        &mut self,
        _: StaticMachineApplicationHandle,
        declaration: SymbolHandle,
    ) {
        self.formation_owner(declaration);
    }
    /// The forming declaration supplies the application's lexical context. It
    /// remains reachable metadata, not an authored selection by its later user.
    fn static_application(
        &mut self,
        _: StaticMachineApplicationHandle,
        formation_owner: SymbolHandle,
    ) {
        self.formation_owner(formation_owner);
    }
    /// An application keeps the declaration that supplied its lexical scope.
    /// Retaining that origin does not invoke or select the declaration.
    fn formation_owner(&mut self, owner: SymbolHandle) {
        self.declaration_description_dependency(owner);
    }
    fn declaration_description_dependency(&mut self, _: SymbolHandle) {}
    fn layout_realization_dependency(&mut self, symbol: SymbolHandle) {
        self.extend([symbol]);
    }
    fn derived_declaration_references(&self) -> bool {
        true
    }
    /// Whether this form reads the symbols the walk passes to `extend`. A
    /// form that ignores them lets the walk skip name lookups whose only
    /// result is such a symbol; every other edge is visited as before.
    fn collects_symbols(&self) -> bool {
        true
    }
    /// A semantic data declaration publishes every selected storage layout.
    /// Reading the declaration does not itself use all its representations.
    fn published_data_layouts(&self) -> bool {
        self.derived_declaration_references()
    }
    /// A carried type belongs to the typed program. Inferring it never names
    /// its declaration in the receiver's source.
    fn inferred_type_references(&self) -> bool {
        self.derived_declaration_references()
    }
    fn declaration(&mut self, _: SymbolHandle) -> bool {
        true
    }
    /// Whether this form reads the machine's implementation. Its signature,
    /// contracts and type metadata remain visible when only the header is read.
    fn machine_body(&mut self, _: &Machine) -> bool {
        true
    }
    fn expression(&mut self, _: ExpressionHandle) -> bool {
        true
    }
    fn leave_expression(&mut self, _: ExpressionHandle) {}
    fn statement_handle(&mut self, _: StatementHandle) {}
    fn statement(&mut self, _: &StatementNode) -> bool {
        true
    }
    /// A specialized body visits the guard, result and arguments that it read
    /// for this transition after resolving its static type conditions.
    fn statement_expression(&mut self, _: StatementRootRole) -> bool {
        true
    }
    fn described_type(
        &mut self,
        program: &TypedTrees,
        reference: TypeReferenceHandle,
        _: SymbolHandle,
    ) where
        Self: Sized,
    {
        visit_type_reference(program, self, reference);
    }

    fn call_operand(
        &mut self,
        program: &TypedTrees,
        _: StaticArgumentCall<'_>,
        operand: ExpressionHandle,
    ) where
        Self: Sized,
    {
        visit_expression(program, self, operand);
    }
    fn call_arguments(&mut self, _: &TypedTrees, _: StaticArgumentCall<'_>) -> bool {
        true
    }
    fn type_reference(&mut self, _: TypeReferenceHandle) -> bool {
        true
    }
    fn visit_proof_operands(&self) -> bool {
        true
    }
    fn type_alias_application(
        &mut self,
        _: &TypedTrees,
        _: &crate::source_state::type_aliases::TypeAliasApplication,
    ) -> bool {
        true
    }
    fn type_expression(&mut self, _: ExpressionHandle) -> bool {
        true
    }
    fn proof_fact(&mut self, _: arena::Handle<ProofFact>) -> bool {
        true
    }
    fn mathematical_type(&mut self, _: MathematicalTypeHandle) -> bool {
        true
    }
}

// Constructing a descriptor retains code and all of its static dependencies.
// Visiting those dependencies must not turn construction into an invocation.
struct CodeSelectionReferences<'visit, References>(&'visit mut References);

impl<References: TypedReferences> Extend<SymbolHandle> for CodeSelectionReferences<'_, References> {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        self.0.extend(symbols);
    }
}

impl<References: TypedReferences> TypedReferences for CodeSelectionReferences<'_, References> {
    fn callable_use(&mut self, symbol: SymbolHandle) {
        self.0.code_selection(symbol);
    }
    fn code_selection(&mut self, symbol: SymbolHandle) {
        self.0.code_selection(symbol);
    }
    fn machine_value_dependencies(
        &mut self,
        program: &TypedTrees,
        value: &crate::source_state::callable_values::MachineValue,
    ) {
        // Nested selections already have this reference role. Reuse the visitor
        // so recursive type/expression walks do not create another Rust wrapper
        // type at every level, while every dependency remains code selection.
        visit_machine_value_dependencies(program, self, value);
    }
    fn callable_signature(&mut self, signature: &crate::source_state::signature::StateSignature) {
        self.0.callable_signature(signature);
    }
    fn expands_nominal_callback_binders(&self) -> bool {
        self.0.expands_nominal_callback_binders()
    }
    fn callable_signature_contents(
        &mut self,
        signature: &crate::source_state::signature::StateSignature,
    ) -> bool {
        self.0.callable_signature_contents(signature)
    }
    fn callable_contract(
        &mut self,
        contract: crate::source_state::callable_values::RuntimeCallableContractHandle,
    ) -> bool {
        self.0.callable_contract(contract)
    }
    fn enter_lexical_scope(&mut self, owner: SymbolHandle) {
        self.0.enter_lexical_scope(owner);
    }
    fn leave_lexical_scope(&mut self) {
        self.0.leave_lexical_scope();
    }
    fn authored_selection(
        &mut self,
        occurrence: crate::source_state::AuthoredDeclarationSelectionOccurrenceId,
    ) {
        self.0.authored_selection(occurrence);
    }
    fn product_type_input(
        &mut self,
        input: crate::source_state::types::ProductTypeInput,
        symbol: SymbolHandle,
    ) {
        self.0.product_type_input(input, symbol);
    }
    fn product_application_head(
        &mut self,
        application: StaticMachineApplicationHandle,
        declaration: SymbolHandle,
    ) {
        self.0.product_application_head(application, declaration);
    }
    fn static_application(
        &mut self,
        application: StaticMachineApplicationHandle,
        formation_owner: SymbolHandle,
    ) {
        self.0.static_application(application, formation_owner);
    }
    fn formation_owner(&mut self, owner: SymbolHandle) {
        self.0.formation_owner(owner);
    }
    fn declaration_description_dependency(&mut self, symbol: SymbolHandle) {
        self.0.declaration_description_dependency(symbol);
    }
    fn layout_realization_dependency(&mut self, symbol: SymbolHandle) {
        self.0.layout_realization_dependency(symbol);
    }
    fn derived_declaration_references(&self) -> bool {
        self.0.derived_declaration_references()
    }
    fn published_data_layouts(&self) -> bool {
        self.0.published_data_layouts()
    }
    fn inferred_type_references(&self) -> bool {
        self.0.inferred_type_references()
    }
    fn declaration(&mut self, symbol: SymbolHandle) -> bool {
        self.0.declaration(symbol)
    }
    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        self.0.expression(expression)
    }
    fn leave_expression(&mut self, expression: ExpressionHandle) {
        self.0.leave_expression(expression);
    }
    fn statement_handle(&mut self, statement: StatementHandle) {
        self.0.statement_handle(statement);
    }
    fn statement(&mut self, statement: &StatementNode) -> bool {
        self.0.statement(statement)
    }
    fn statement_expression(&mut self, role: StatementRootRole) -> bool {
        self.0.statement_expression(role)
    }
    fn call_arguments(&mut self, program: &TypedTrees, call: StaticArgumentCall<'_>) -> bool {
        self.0.call_arguments(program, call)
    }
    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        self.0.type_reference(reference)
    }
    fn type_alias_application(
        &mut self,
        program: &TypedTrees,
        application: &crate::source_state::type_aliases::TypeAliasApplication,
    ) -> bool {
        self.0.type_alias_application(program, application)
    }
    fn type_expression(&mut self, expression: ExpressionHandle) -> bool {
        self.0.type_expression(expression)
    }
    fn proof_fact(&mut self, fact: arena::Handle<ProofFact>) -> bool {
        self.0.proof_fact(fact)
    }
    fn mathematical_type(&mut self, reference: MathematicalTypeHandle) -> bool {
        self.0.mathematical_type(reference)
    }
}

fn visit_machine_value_dependencies(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    value: &crate::source_state::callable_values::MachineValue,
) {
    // A direct machine value has no conformance row. When either coordinate
    // is supplied, emit both so capture still rejects a missing or stale mate.
    if (value.conformance, value.requirement) != (SymbolHandle::invalid(), SymbolHandle::invalid())
    {
        retained.extend([value.conformance, value.requirement]);
    }
    visit_type_reference(program, retained, value.type_reference);
    visit_static_argument(program, retained, &value.selected);
    visit_static_machine_bindings(program, retained, value.application);
}

pub struct ProgramReferences {
    pub declarations: Vec<SymbolHandle>,
    pub symbols: HashSet<SymbolHandle>,
    pub callable_uses: HashSet<SymbolHandle>,
    pub descriptor_symbols: HashSet<SymbolHandle>,
    pub expressions: HashSet<ExpressionHandle>,
    pub statements: HashSet<StatementHandle>,
    pub type_references: Vec<TypeReferenceHandle>,
    pub proof_facts: Vec<arena::Handle<ProofFact>>,
    pub authored_selection_occurrences:
        HashSet<crate::source_state::AuthoredDeclarationSelectionOccurrenceId>,
}
#[derive(Default)]
struct ReferenceCollector {
    selection: DeclarationSelection,
    declarations: Vec<SymbolHandle>,
    symbols: HashSet<SymbolHandle>,
    callable_uses: HashSet<SymbolHandle>,
    descriptor_symbols: HashSet<SymbolHandle>,
    classify_static_arguments: Option<StaticArgumentClassifier>,
    skip_proof_operands: bool,
    skip_published_data_layouts: bool,
    statements: HashSet<StatementHandle>,
    expressions: HashSet<ExpressionHandle>,
    track_new_expressions: bool,
    new_expressions: HashSet<ExpressionHandle>,
    types: HashSet<TypeReferenceHandle>,
    describing_alias_arguments: bool,
    alias_argument_types: HashSet<TypeReferenceHandle>,
    alias_argument_expressions: HashSet<ExpressionHandle>,
    facts: HashSet<arena::Handle<ProofFact>>,
    mathematical_types: HashSet<MathematicalTypeHandle>,
    authored_selection_occurrences:
        HashSet<crate::source_state::AuthoredDeclarationSelectionOccurrenceId>,
}
impl Extend<SymbolHandle> for ReferenceCollector {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        self.symbols.extend(symbols);
    }
}
impl TypedReferences for ReferenceCollector {
    fn published_data_layouts(&self) -> bool {
        !self.skip_published_data_layouts
    }
    fn visit_proof_operands(&self) -> bool {
        !self.skip_proof_operands
    }

    fn type_alias_application(
        &mut self,
        program: &TypedTrees,
        application: &crate::source_state::type_aliases::TypeAliasApplication,
    ) -> bool {
        if self.describing_alias_arguments {
            return true;
        }
        let mut description = ReferenceCollector {
            describing_alias_arguments: true,
            skip_proof_operands: self.skip_proof_operands,
            skip_published_data_layouts: self.skip_published_data_layouts,
            ..ReferenceCollector::default()
        };
        description.declaration_description_dependency(application.supplied_operand_owner);
        visit_type_reference(program, &mut description, application.application);
        let description = finish_references(description);
        self.descriptor_symbols.extend(description.symbols);
        self.descriptor_symbols
            .extend(description.descriptor_symbols);
        self.authored_selection_occurrences
            .extend(description.authored_selection_occurrences);
        self.alias_argument_types
            .extend(description.type_references);
        self.alias_argument_expressions
            .extend(description.expressions);
        false
    }
    fn statement_handle(&mut self, handle: StatementHandle) {
        self.statements.insert(handle);
    }
    fn callable_use(&mut self, symbol: SymbolHandle) {
        if symbol.is_valid() {
            self.callable_uses.insert(symbol);
        }
    }
    fn declaration_description_dependency(&mut self, symbol: SymbolHandle) {
        if symbol.is_valid() {
            self.descriptor_symbols.insert(symbol);
        }
    }
    fn call_arguments(&mut self, program: &TypedTrees, call: StaticArgumentCall<'_>) -> bool {
        if !self.classify_static_arguments.is_some_and(|classify| {
            classify(program, call) == StaticArgumentRole::DeclarationDescription
        }) {
            return true;
        }
        let mut description = ReferenceCollector::default();
        for argument in call.arguments(program) {
            visit_static_argument(program, &mut description, argument);
        }
        visit_static_machine_bindings(program, &mut description, call.application());
        self.descriptor_symbols.extend(description.symbols);
        self.authored_selection_occurrences
            .extend(description.authored_selection_occurrences);
        false
    }
    fn authored_selection(
        &mut self,
        occurrence: crate::source_state::AuthoredDeclarationSelectionOccurrenceId,
    ) {
        self.authored_selection_occurrences.insert(occurrence);
    }
    fn declaration(&mut self, symbol: SymbolHandle) -> bool {
        if !self.selection.contains(symbol) {
            return false;
        }
        self.declarations.push(symbol);
        true
    }
    fn expression(&mut self, handle: ExpressionHandle) -> bool {
        let inserted = self.expressions.insert(handle);
        if inserted && self.track_new_expressions {
            self.new_expressions.insert(handle);
        }
        inserted
    }
    fn type_reference(&mut self, handle: TypeReferenceHandle) -> bool {
        self.types.insert(handle)
    }
    fn proof_fact(&mut self, handle: arena::Handle<ProofFact>) -> bool {
        self.facts.insert(handle)
    }
    fn mathematical_type(&mut self, handle: MathematicalTypeHandle) -> bool {
        self.mathematical_types.insert(handle)
    }
}
pub fn collect_type_symbol_dependencies(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
) -> Vec<SymbolHandle> {
    let mut references = ReferenceCollector::default();
    visit_type_reference(program, &mut references, reference);
    let mut symbols = references.symbols.into_iter().collect::<Vec<_>>();
    symbols.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
    symbols
}

pub fn collect_program_references(program: &TypedTrees) -> ProgramReferences {
    collect_selected_program_references(program, &DeclarationSelection::default())
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct TypeOccurrence {
    pub lexical_owner: SymbolHandle,
    pub reference: TypeReferenceHandle,
}

pub fn collect_program_type_occurrences(program: &TypedTrees) -> Vec<TypeOccurrence> {
    collect_selected_program_type_occurrences(program, &DeclarationSelection::default())
}

pub fn collect_selected_program_type_occurrences(
    program: &TypedTrees,
    selection: &DeclarationSelection,
) -> Vec<TypeOccurrence> {
    type_occurrences_in(program, selection).types
}

/// The ordinary storage occurrences and the source and target types of
/// checked storage recasts. Both use the same lexical-owner walk.
pub fn collect_layout_type_occurrences(
    program: &TypedTrees,
) -> (Vec<TypeOccurrence>, Vec<TypeOccurrence>) {
    let occurrences = type_occurrences_in(program, &DeclarationSelection::default());
    let mut recasts = Vec::new();
    for occurrence in &occurrences.seen_expressions.rows {
        let ExpressionNode::Cast(cast) = program.expression_table.expression(occurrence.reference)
        else {
            continue;
        };
        if !cast.form.is_recast() {
            continue;
        }
        let root = cast.recast_storage_type;
        let source = program.contains_type_reference(root).then(|| {
            let reference = program
                .type_reference_table
                .unconstrained_type_reference(root);
            match program.type_reference_node(reference) {
                TypeReferenceNode::Reference { referee, .. } => *referee,
                _ => reference,
            }
        });
        for reference in source.into_iter().chain(std::iter::once(cast.target_type)) {
            if program.contains_type_reference(reference) {
                recasts.push(TypeOccurrence {
                    lexical_owner: occurrence.owner,
                    reference,
                });
            }
        }
    }
    (occurrences.types, recasts)
}

fn type_occurrences_in(program: &TypedTrees, selection: &DeclarationSelection) -> TypeOccurrences {
    let mut occurrences = TypeOccurrences {
        selection: selection.clone(),
        ..TypeOccurrences::default()
    };
    visit_program(program, &mut occurrences);
    // These source-nominated arguments may be retained separately from a
    // machine body. Their types still belong to the exact selecting owner.
    for argument in program.designated_static_type_arguments() {
        if selection.contains(argument.owner) {
            let previous = occurrences.owner;
            occurrences.owner = argument.owner;
            visit_type_reference(program, &mut occurrences, argument.reference);
            occurrences.owner = previous;
        }
    }
    occurrences
}

pub struct ProgramOperandOwners {
    types: ScopedOccurrences<TypeReferenceNode>,
    expressions: ScopedOccurrences<ExpressionNode>,
}

impl ProgramOperandOwners {
    pub fn type_owners(
        &self,
        reference: TypeReferenceHandle,
    ) -> impl Iterator<Item = SymbolHandle> + '_ {
        self.types.owners(reference)
    }

    pub fn expression_owners(
        &self,
        expression: ExpressionHandle,
    ) -> impl Iterator<Item = SymbolHandle> + '_ {
        self.expressions.owners(expression)
    }

    /// Re-walk the outgoing edges of `expression` under every owner that
    /// already reaches it, recording newly attached types and subexpressions.
    pub fn propagate_expression(&mut self, program: &TypedTrees, expression: ExpressionHandle) {
        self.propagate_expressions(program, [expression]);
    }

    /// Re-walk the outgoing edges of each expression in `expressions` under
    /// every owner that already reaches it, reusing one scratch buffer.
    pub fn propagate_expressions(
        &mut self,
        program: &TypedTrees,
        expressions: impl IntoIterator<Item = ExpressionHandle>,
    ) {
        let mut owners = Vec::new();
        let mut propagator = OperandOwnerPropagator::new(self);
        for expression in expressions {
            if !expression.is_valid() || !program.expression_table.expression_is_valid(expression) {
                continue;
            }
            owners.clear();
            owners.extend(propagator.owners.expressions.owners(expression));
            for &owner in &owners {
                propagator.reset(owner);
                visit_expression_children(program, &mut propagator, expression);
            }
        }
    }

    /// Re-walk the outgoing edges of `reference` (including any newly retained
    /// applied data view) under every owner that already reaches it.
    pub fn propagate_type_reference(
        &mut self,
        program: &TypedTrees,
        reference: TypeReferenceHandle,
    ) {
        if !reference.is_valid()
            || !program
                .type_reference_table
                .contains_type_reference(reference)
        {
            return;
        }
        let owners = self.types.owners(reference).collect::<Vec<_>>();
        if owners.is_empty() {
            return;
        }
        let mut propagator = OperandOwnerPropagator::new(self);
        for owner in owners {
            propagator.reset(owner);
            visit_type_reference_children(program, &mut propagator, reference, None);
        }
    }

    /// Visit a newly attached type reference under `owner`.
    pub fn propagate_type_under(
        &mut self,
        program: &TypedTrees,
        owner: SymbolHandle,
        reference: TypeReferenceHandle,
    ) {
        if !owner.is_valid() || !reference.is_valid() {
            return;
        }
        let mut propagator = OperandOwnerPropagator::new(self);
        propagator.reset(owner);
        visit_type_reference(program, &mut propagator, reference);
    }

    /// Visit a newly created or updated statement under `owner`.
    pub fn propagate_statement_under(
        &mut self,
        program: &TypedTrees,
        owner: SymbolHandle,
        statement: &StatementNode,
    ) {
        if !owner.is_valid() {
            return;
        }
        let mut propagator = OperandOwnerPropagator::new(self);
        propagator.reset(owner);
        visit_statement(program, &mut propagator, statement);
    }

    /// Visit an updated proof fact under each declaration that owns it.
    pub fn propagate_proof_fact_under(
        &mut self,
        program: &TypedTrees,
        owners: impl IntoIterator<Item = SymbolHandle>,
        fact: &ProofFact,
    ) {
        let mut propagator = OperandOwnerPropagator::new(self);
        for owner in owners {
            if !owner.is_valid() {
                continue;
            }
            propagator.reset(owner);
            visit_proof_fact(program, &mut propagator, fact);
        }
    }

    /// Propagate applied data views and applied domain applications appended
    /// since `first_data_definition` and `first_domain_application`.
    pub fn propagate_new_applications(
        &mut self,
        program: &TypedTrees,
        selection: &DeclarationSelection,
        first_data_definition: usize,
        first_domain_application: usize,
    ) {
        let mut owners = Vec::new();
        let mut propagator = OperandOwnerPropagator::new(self);
        for (_, definition) in program
            .tables
            .data_definitions
            .iter_from(first_data_definition)
        {
            let Some(reference) = definition.generic_instance else {
                continue;
            };
            if !reference.is_valid()
                || !program
                    .type_reference_table
                    .contains_type_reference(reference)
            {
                continue;
            }
            owners.clear();
            owners.extend(propagator.owners.types.owners(reference));
            for &owner in &owners {
                propagator.reset(owner);
                visit_type_reference_children(program, &mut propagator, reference, None);
            }
        }
        let mut position = first_domain_application;
        while let Some(application) = program.applied_domain_applications.get(position) {
            position += 1;
            if selection.contains(application.declaration) {
                propagator.reset(application.declaration);
                visit_applied_domain_application(program, &mut propagator, application);
            }
        }
    }
}

/*
    Incremental counterpart to `TypeOccurrences { operand_owners_only: true }`.
    Both walks share the same `TypedReferences` traversal and applied-data hook,
    writing directly into one `ProgramOperandOwners` table.
*/
struct OperandOwnerPropagator<'owners> {
    owners: &'owners mut ProgramOperandOwners,
    owner: SymbolHandle,
    outer_owners: Vec<SymbolHandle>,
    seen_mathematical_types: ScopedOccurrences<crate::source_state::mathematical::MathematicalType>,
}

impl<'owners> OperandOwnerPropagator<'owners> {
    fn new(owners: &'owners mut ProgramOperandOwners) -> Self {
        Self {
            owners,
            owner: SymbolHandle::invalid(),
            outer_owners: Vec::new(),
            seen_mathematical_types: ScopedOccurrences::default(),
        }
    }

    fn reset(&mut self, owner: SymbolHandle) {
        self.owner = owner;
        self.outer_owners.clear();
    }
}

impl Extend<SymbolHandle> for OperandOwnerPropagator<'_> {
    fn extend<Symbols: IntoIterator<Item = SymbolHandle>>(&mut self, _: Symbols) {}
}

impl TypedReferences for OperandOwnerPropagator<'_> {
    fn applied_data_members(&mut self, program: &TypedTrees, reference: TypeReferenceHandle) {
        visit_applied_data_members(program, self, reference);
    }

    fn collects_symbols(&self) -> bool {
        false
    }

    fn enter_lexical_scope(&mut self, owner: SymbolHandle) {
        self.outer_owners.push(self.owner);
        if owner.is_valid() {
            self.owner = owner;
        }
    }

    fn leave_lexical_scope(&mut self) {
        if let Some(owner) = self.outer_owners.pop() {
            self.owner = owner;
        }
    }

    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        self.owners.types.insert(self.owner, reference)
    }

    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        self.owners.expressions.insert(self.owner, expression)
    }

    fn mathematical_type(&mut self, reference: MathematicalTypeHandle) -> bool {
        self.seen_mathematical_types.insert(self.owner, reference)
    }
}

fn visit_applied_data_members(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    reference: TypeReferenceHandle,
) {
    if let Some(data) = program.data_application_definition(reference) {
        for field in program.data_member_fields(program.data_members(data)) {
            visit_type_reference(program, retained, field.type_reference);
        }
    }
}

/// Each lexical owner that visited an exact arena handle, in first-visit order.
/// Most slots have one owner. A flat table chains additional owners and
/// generations at the same slot without allocating a vector per slot.
pub struct ScopedOccurrences<Element> {
    // Per arena slot: one plus the index of the slot's first row; 0 is empty.
    heads: Vec<usize>,
    rows: Vec<ScopedOccurrenceRow<Element>>,
}

struct ScopedOccurrenceRow<Element> {
    owner: SymbolHandle,
    reference: arena::Handle<Element>,
    // One plus the index of the slot's next row; 0 ends the chain.
    next: usize,
}

impl<Element> Default for ScopedOccurrences<Element> {
    fn default() -> Self {
        Self {
            heads: Vec::new(),
            rows: Vec::new(),
        }
    }
}

impl<Element> ScopedOccurrences<Element> {
    /*
        Size the tables for a walk over `slots` arena slots. Most slots get
        one owner, so this avoids regrowing (and copying) both tables while a
        whole-program walk runs. It is only a capacity hint.
    */
    fn with_slot_capacity(slots: usize) -> Self {
        Self {
            heads: Vec::with_capacity(slots + 1),
            rows: Vec::with_capacity(slots),
        }
    }

    /*
        A run of the parallel owner walk touches only some slots. A zeroed
        allocation leaves untouched pages to the allocator, where growing the
        heads one insert at a time would write every slot below the highest.
    */
    fn with_zeroed_slots(slots: usize) -> Self {
        Self {
            heads: vec![0; slots + 1],
            rows: Vec::new(),
        }
    }

    /// Insert each run's rows in run order, dropping repeated pairs.
    fn replay<'rows>(
        slots: usize,
        runs: impl Iterator<Item = &'rows Vec<ScopedOccurrenceRow<Element>>>,
    ) -> Self
    where
        Element: 'rows,
    {
        let mut table = Self::with_slot_capacity(slots);
        for rows in runs {
            for row in rows {
                table.insert(row.owner, row.reference);
            }
        }
        table
    }

    /// Record `owner` for `reference`; false when that pair was already seen.
    pub fn insert(&mut self, owner: SymbolHandle, reference: arena::Handle<Element>) -> bool {
        let slot = reference.arena_index() as usize;
        if self.heads.len() <= slot {
            self.heads.resize(slot + 1, 0);
        }
        let mut last = None;
        let mut link = self.heads[slot];
        while let Some(row) = link.checked_sub(1) {
            let retained = &self.rows[row];
            if retained.owner == owner && retained.reference == reference {
                return false;
            }
            last = Some(row);
            link = retained.next;
        }
        self.rows.push(ScopedOccurrenceRow {
            owner,
            reference,
            next: 0,
        });
        let appended = self.rows.len();
        match last {
            Some(row) => self.rows[row].next = appended,
            None => self.heads[slot] = appended,
        }
        true
    }

    fn owners(&self, reference: arena::Handle<Element>) -> impl Iterator<Item = SymbolHandle> + '_ {
        let mut link = self
            .heads
            .get(reference.arena_index() as usize)
            .copied()
            .unwrap_or(0);
        std::iter::from_fn(move || {
            while let Some(row) = link.checked_sub(1) {
                let retained = &self.rows[row];
                link = retained.next;
                if retained.reference == reference {
                    return Some(retained.owner);
                }
            }
            None
        })
    }
}

#[cfg(test)]
mod scoped_occurrence_tests {
    use super::{ScopedOccurrences, SymbolHandle, TypeReferenceHandle, TypeReferenceNode};

    #[test]
    fn owners_keep_first_visit_order_refuse_repeats_and_match_the_exact_handle() {
        let first = SymbolHandle::from_parts(1, 1);
        let second = SymbolHandle::from_parts(2, 1);
        let third = SymbolHandle::from_parts(3, 1);
        let shared = TypeReferenceHandle::from_parts(4, 1);
        let reused_slot = TypeReferenceHandle::from_parts(4, 2);
        let other = TypeReferenceHandle::from_parts(9, 1);
        let mut seen = ScopedOccurrences::<TypeReferenceNode>::default();
        assert!(seen.insert(second, shared));
        assert!(seen.insert(first, shared));
        assert!(seen.insert(third, reused_slot));
        assert!(seen.insert(first, other));
        assert!(!seen.insert(second, shared));
        assert!(!seen.insert(first, other));
        assert!(seen.insert(third, shared));
        assert_eq!(
            seen.owners(shared).collect::<Vec<_>>(),
            [second, first, third]
        );
        assert_eq!(seen.owners(reused_slot).collect::<Vec<_>>(), [third]);
        assert_eq!(seen.owners(other).collect::<Vec<_>>(), [first]);
        let unseen = TypeReferenceHandle::from_parts(40, 1);
        assert_eq!(seen.owners(unseen).count(), 0);
    }

    #[test]
    fn incremental_propagation_matches_fresh_walk_across_attached_edges() {
        use super::{
            DeclarationSelection, ExpressionNode, TypedTrees, collect_program_operand_owners,
        };
        use crate::source_state::{
            data::{DataDefinition, DataField, DataMember},
            machine::Machine,
            state::State,
            statement::StatementNode,
        };
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("holder")),
                (SymbolKind::Machine, SymbolNameRef::Static("bystander")),
                (SymbolKind::Data, SymbolNameRef::Static("Boxed")),
            ],
        );
        let (holder, bystander, data_symbol) = (
            declarations.handle_at(0),
            declarations.handle_at(1),
            declarations.handle_at(2),
        );
        let holder_state = symbols
            .insert_children(
                holder,
                [(SymbolKind::State, SymbolNameRef::Static("entry"))],
            )
            .handle_at(0);
        let bystander_state = symbols
            .insert_children(
                bystander,
                [(SymbolKind::State, SymbolNameRef::Static("entry"))],
            )
            .handle_at(0);
        let field_symbol = symbols
            .insert_children(
                data_symbol,
                [(SymbolKind::Field, SymbolNameRef::Static("size"))],
            )
            .handle_at(0);

        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let literal = program
            .expression_table
            .insert(ExpressionNode::String(b"ab".to_vec().into()));
        let mut holder_machine = Machine {
            symbol: holder,
            ..Default::default()
        };
        let mut entry = State {
            symbol: holder_state,
            ..Default::default()
        };
        program.statement_table.push_statement(
            &mut entry.statement_nodes,
            StatementNode::Expression(literal),
        );
        program.push_machine_state(&mut holder_machine, entry);
        program.push_machine(holder_machine);

        let mut other_machine = Machine {
            symbol: bystander,
            ..Default::default()
        };
        program.push_machine_state(
            &mut other_machine,
            State {
                symbol: bystander_state,
                ..Default::default()
            },
        );
        program.push_machine(other_machine);

        let mut owners = collect_program_operand_owners(&program);
        assert_eq!(
            owners.expression_owners(literal).collect::<Vec<_>>(),
            [holder]
        );

        // Replace the string literal with an array literal carrying a constructed generic type.
        let elem = program.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(97),
        ));
        let elems = program.expression_table.insert_expression_handles([elem]);
        *program.expression_table.expression_mut(literal) = ExpressionNode::ArrayLiteral(elems);
        let generic_args = program
            .type_reference_table
            .insert_type_reference_handles([]);
        let applied_type = program
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: data_symbol,
                base_name: crate::source_state::name::Identifier::generated("Boxed"),
                arguments: generic_args,
                lifetime_arguments: Vec::new(),
            });
        program
            .expression_table
            .set_constructed_value_type_reference(literal, applied_type);
        owners.propagate_expressions(&program, [literal]);

        // Attach a DataApplication view whose field embeds a new const expression.
        let first_data = program.tables.data_definitions.len();
        let first_domain = program.applied_domain_applications.iter().len();
        let field_const_expr = program.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(2),
        ));
        let field_type = program
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(field_const_expr));
        let members = program
            .tables
            .data_members
            .insert_many([DataMember::Field(DataField {
                symbol: field_symbol,
                name: crate::source_state::name::Identifier::generated("size"),
                type_reference: field_type,
                ..Default::default()
            })]);
        program.retain_data_application_definition(
            applied_type,
            DataDefinition {
                symbol: data_symbol,
                generic_instance: Some(applied_type),
                members,
                ..Default::default()
            },
            true,
        );
        owners.propagate_new_applications(
            &program,
            &DeclarationSelection::all(),
            first_data,
            first_domain,
        );

        let fresh = collect_program_operand_owners(&program);
        for expr in [literal, elem, field_const_expr] {
            assert_eq!(
                owners.expression_owners(expr).collect::<Vec<_>>(),
                fresh.expression_owners(expr).collect::<Vec<_>>(),
                "expression {expr:?} owners must match fresh walk",
            );
        }
        for ty in [applied_type, field_type] {
            assert_eq!(
                owners.type_owners(ty).collect::<Vec<_>>(),
                fresh.type_owners(ty).collect::<Vec<_>>(),
                "type {ty:?} owners must match fresh walk",
            );
        }
        assert_eq!(owners.expression_owners(elem).collect::<Vec<_>>(), [holder]);
        assert_eq!(
            owners
                .expression_owners(field_const_expr)
                .collect::<Vec<_>>(),
            [holder]
        );
    }
}

pub fn collect_program_operand_owners(program: &TypedTrees) -> ProgramOperandOwners {
    collect_operand_owners(program, TypeOccurrences::default())
}

/// Find owners within the selected declarations of this program snapshot.
pub fn collect_selected_program_operand_owners(
    program: &TypedTrees,
    selection: DeclarationSelection,
) -> ProgramOperandOwners {
    collect_operand_owners(
        program,
        TypeOccurrences {
            selection,
            ..Default::default()
        },
    )
}

/// Collects the operands that could request source evaluation. The proof
/// calculus reads universe levels and the formula under Box or Squash. An
/// ordinary occurrence of the same handle still requires source evaluation.
pub fn collect_source_evaluation_references(program: &TypedTrees) -> ProgramReferences {
    collect_program_references_from(
        program,
        ReferenceCollector {
            skip_proof_operands: true,
            ..ReferenceCollector::default()
        },
    )
}

/// Finds owners for source-evaluation operands along the same occurrence
/// edges as `collect_source_evaluation_references`.
pub fn collect_source_evaluation_operand_owners(program: &TypedTrees) -> ProgramOperandOwners {
    collect_operand_owners(
        program,
        TypeOccurrences {
            skip_proof_operands: true,
            ..TypeOccurrences::default()
        },
    )
}

/*
    An owner query reads only the seen tables. The walk skips the occurrence
    lists and applications it would otherwise build; those hooks never change
    which operands the shared walk visits.
*/
fn collect_operand_owners(
    program: &TypedTrees,
    mut occurrences: TypeOccurrences,
) -> ProgramOperandOwners {
    occurrences.operand_owners_only = true;
    // A continuation can select a single declaration in a large retained
    // program. Grow its tables from the operands it actually visits.
    if occurrences.selection.explicit_symbols().is_none() {
        let workers = worker_budget::current_workers();
        if workers > 1 {
            return collect_operand_owners_in_parallel(program, occurrences, workers);
        }
        occurrences.seen_types = ScopedOccurrences::with_slot_capacity(
            program.type_reference_table.type_reference_count(),
        );
        occurrences.seen_expressions =
            ScopedOccurrences::with_slot_capacity(program.expression_table.expression_count());
    }
    visit_program(program, &mut occurrences);
    ProgramOperandOwners {
        types: occurrences.seen_types,
        expressions: occurrences.seen_expressions,
    }
}

/*
    Stage 03 asks for operand owners several times per typing cohort, and each
    sequential walk covered the whole program on one core. The walk instead
    splits the program's declarations (every selected `declaration` call of
    `visit_program`, in order) into contiguous runs, walks each run on its own
    worker with fresh seen tables, and replays the runs' first-visit rows in
    run order into one table.

    The replay gives the sequential tables exactly. Each declaration sets the
    owner, and the walk below an operand depends only on that operand and the
    current owner; `seen` pruning is the only state that changes what it
    visits. A run's walk differs from the sequential one only where an earlier
    run already saw an (owner, operand) pair. The sequential walk pruned
    there, and the run walks it again, but everything under that pair was
    already recorded by the earlier run, so the replay drops it as a repeat.
    Rows the sequential walk would add keep their relative order inside a run.
*/
fn collect_operand_owners_in_parallel(
    program: &TypedTrees,
    occurrences: TypeOccurrences,
    workers: usize,
) -> ProgramOperandOwners {
    use rayon::prelude::*;

    let mut counter = TypeOccurrences {
        selection: occurrences.selection.clone(),
        skip_proof_operands: occurrences.skip_proof_operands,
        operand_owners_only: true,
        unit_range: Some(0..0),
        ..TypeOccurrences::default()
    };
    let sidecars = MachineSidecarIndex::default();
    visit_program_with_sidecars(program, &mut counter, &sidecars);
    let units = counter.next_unit;
    let type_slots = program.type_reference_table.type_reference_count();
    let expression_slots = program.expression_table.expression_count();
    // Two runs per worker let a few heavy machines share workers. Every run
    // owns slot-sized seen tables, so runs stay few.
    let runs = (workers * 2).min(32).min(units).max(1);
    let walked: Vec<_> = (0..runs)
        .into_par_iter()
        .with_max_len(1)
        .map(|run| {
            let start = units * run / runs;
            let end = units * (run + 1) / runs;
            let mut walk = TypeOccurrences {
                selection: occurrences.selection.clone(),
                skip_proof_operands: occurrences.skip_proof_operands,
                operand_owners_only: true,
                unit_range: Some(start..end),
                seen_types: ScopedOccurrences::with_zeroed_slots(type_slots),
                seen_expressions: ScopedOccurrences::with_zeroed_slots(expression_slots),
                ..TypeOccurrences::default()
            };
            visit_program_with_sidecars(program, &mut walk, &sidecars);
            (walk.seen_types.rows, walk.seen_expressions.rows)
        })
        .collect();
    let (types, expressions) = rayon::join(
        || ScopedOccurrences::replay(type_slots, walked.iter().map(|(types, _)| types)),
        || ScopedOccurrences::replay(expression_slots, walked.iter().map(|(_, rows)| rows)),
    );
    ProgramOperandOwners { types, expressions }
}

pub fn collect_program_conformance_occurrences(
    program: &TypedTrees,
) -> Vec<StaticMachineApplicationHandle> {
    let mut occurrences = TypeOccurrences::default();
    visit_program(program, &mut occurrences);
    occurrences.conformance_applications(program)
}

pub struct ProgramApplicationOccurrences {
    pub(crate) requirement_applications: Vec<TypeOccurrence>,
    pub(crate) conformance_applications: Vec<StaticMachineApplicationHandle>,
    /// Every static application written in its own lexical owner, including
    /// ordinary generic calls that bind evidence without a direct selection.
    pub invocation_applications: Vec<StaticMachineApplicationHandle>,
}

pub fn collect_program_application_occurrences(
    program: &TypedTrees,
) -> ProgramApplicationOccurrences {
    let mut occurrences = TypeOccurrences::default();
    visit_program(program, &mut occurrences);
    let conformance_applications = occurrences.conformance_applications(program);
    let invocation_applications = occurrences.invocation_applications(program);
    ProgramApplicationOccurrences {
        requirement_applications: occurrences.requirement_applications,
        conformance_applications,
        invocation_applications,
    }
}

#[derive(Default)]
struct TypeOccurrences {
    selection: DeclarationSelection,
    skip_proof_operands: bool,
    owner: SymbolHandle,
    outer_owners: Vec<SymbolHandle>,
    types: Vec<TypeOccurrence>,
    requirement_applications: Vec<TypeOccurrence>,
    applications: HashSet<StaticMachineApplicationHandle>,
    // Set for owner queries, which read only the seen tables below.
    operand_owners_only: bool,
    // A parallel owner walk visits only these selected declarations, counted
    // in `visit_program` order by `next_unit`.
    unit_range: Option<std::ops::Range<usize>>,
    next_unit: usize,
    seen_types: ScopedOccurrences<TypeReferenceNode>,
    seen_expressions: ScopedOccurrences<ExpressionNode>,
    seen_mathematical_types: ScopedOccurrences<crate::source_state::mathematical::MathematicalType>,
}

impl TypeOccurrences {
    fn conformance_applications(
        &self,
        program: &TypedTrees,
    ) -> Vec<StaticMachineApplicationHandle> {
        program
            .expression_table
            .static_machine_applications()
            .filter_map(|(handle, source)| {
                (source.conformance_selection.is_some() && self.applications.contains(&handle))
                    .then_some(handle)
            })
            .collect()
    }

    fn invocation_applications(&self, program: &TypedTrees) -> Vec<StaticMachineApplicationHandle> {
        program
            .expression_table
            .static_machine_applications()
            .filter_map(|(handle, _)| self.applications.contains(&handle).then_some(handle))
            .collect()
    }
}

impl Extend<SymbolHandle> for TypeOccurrences {
    fn extend<Symbols: IntoIterator<Item = SymbolHandle>>(&mut self, _: Symbols) {}
}

impl TypedReferences for TypeOccurrences {
    fn applied_data_members(&mut self, program: &TypedTrees, reference: TypeReferenceHandle) {
        if self.operand_owners_only {
            visit_applied_data_members(program, self, reference);
        }
    }

    // Occurrences and owners are types, expressions and applications;
    // `extend` drops every symbol.
    fn collects_symbols(&self) -> bool {
        false
    }

    fn static_parameter_type(&mut self, program: &TypedTrees, reference: TypeReferenceHandle) {
        if self.operand_owners_only {
            return;
        }
        if program
            .static_record_schema(reference, self.owner)
            .is_some()
        {
            let occurrence = TypeOccurrence {
                lexical_owner: self.owner,
                reference,
            };
            if !self.requirement_applications.contains(&occurrence) {
                self.requirement_applications.push(occurrence);
            }
        }
    }

    fn call_arguments(&mut self, program: &TypedTrees, call: StaticArgumentCall<'_>) -> bool {
        if self.operand_owners_only {
            return true;
        }
        if let StaticArgumentCall::Expression(_, call) = call {
            let readiness = match program
                .expression_table
                .build_selection_request(call.build_selection)
            {
                Some(BuildSelectionRequest::ProviderReadiness(request)) => request.requirement,
                Some(BuildSelectionRequest::Service { requirement, .. }) => *requirement,
                _ => Default::default(),
            };
            for reference in [call.requirement_application, readiness] {
                if !reference.is_valid() {
                    continue;
                }
                let occurrence = TypeOccurrence {
                    lexical_owner: self.owner,
                    reference,
                };
                if !self.requirement_applications.contains(&occurrence) {
                    self.requirement_applications.push(occurrence);
                }
            }
        }
        for handle in call.applications() {
            let source = program.static_machine_application(handle);
            if source.lexical_owner == self.owner {
                self.applications.insert(handle);
            }
        }
        true
    }

    fn declaration(&mut self, symbol: SymbolHandle) -> bool {
        if !self.selection.contains(symbol) {
            return false;
        }
        if let Some(range) = &self.unit_range {
            let unit = self.next_unit;
            self.next_unit += 1;
            if !range.contains(&unit) {
                return false;
            }
        }
        self.owner = symbol;
        true
    }

    fn enter_lexical_scope(&mut self, owner: SymbolHandle) {
        self.outer_owners.push(self.owner);
        if owner.is_valid() {
            self.owner = owner;
        }
    }

    fn leave_lexical_scope(&mut self) {
        if let Some(owner) = self.outer_owners.pop() {
            self.owner = owner;
        }
    }

    fn visit_proof_operands(&self) -> bool {
        !self.skip_proof_operands
    }

    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        let occurrence = TypeOccurrence {
            lexical_owner: self.owner,
            reference,
        };
        if !self.seen_types.insert(self.owner, reference) {
            return false;
        }
        if !self.operand_owners_only {
            self.types.push(occurrence);
        }
        true
    }

    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        self.seen_expressions.insert(self.owner, expression)
    }

    fn mathematical_type(&mut self, reference: MathematicalTypeHandle) -> bool {
        self.seen_mathematical_types.insert(self.owner, reference)
    }
}

pub fn collect_program_declarations(program: &TypedTrees) -> Vec<SymbolHandle> {
    struct Declarations(Vec<SymbolHandle>);
    impl Extend<SymbolHandle> for Declarations {
        fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, _: T) {}
    }
    impl TypedReferences for Declarations {
        fn declaration(&mut self, symbol: SymbolHandle) -> bool {
            self.0.push(symbol);
            false
        }
    }
    let mut declarations = Declarations(Vec::new());
    visit_program(program, &mut declarations);
    declarations.0
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct DeclarationSelection {
    excluded: bool,
    symbols: Vec<SymbolHandle>,
}

impl Default for DeclarationSelection {
    fn default() -> Self {
        Self::all()
    }
}

impl DeclarationSelection {
    pub fn all() -> Self {
        Self {
            excluded: true,
            symbols: Vec::new(),
        }
    }

    pub fn contains(&self, symbol: SymbolHandle) -> bool {
        self.symbols
            .binary_search_by_key(&(symbol.arena_index(), symbol.generation()), |symbol| {
                (symbol.arena_index(), symbol.generation())
            })
            .is_ok()
            != self.excluded
    }

    /// The exact finite roster, when this filter names declarations instead
    /// of excluding them. Consumers must not turn an exclusion into roots.
    pub fn explicit_symbols(&self) -> Option<&[SymbolHandle]> {
        (!self.excluded).then_some(self.symbols.as_slice())
    }

    pub fn from_program(program: &TypedTrees) -> Self {
        Self::from_symbols(collect_program_declarations(program))
    }

    /// A requested computation also needs the declarations its source uses.
    /// Derived reports retain custody but do not request another evaluation.
    /// `dependencies` must be built from `program` as it is now.
    pub fn from_computation_roots(
        program: &TypedTrees,
        dependencies: &ComputationDependencyRows,
        roots: impl IntoIterator<Item = SymbolHandle>,
    ) -> Result<Self, &'static str> {
        let key = |symbol: SymbolHandle| (symbol.arena_index(), symbol.generation());
        let rows = dependencies.rows();
        let mut visited = vec![false; rows.len()];
        let mut pending = roots.into_iter().collect::<Vec<_>>();
        let mut declarations = Vec::new();
        while let Some(symbol) = pending.pop() {
            if !program.symbols.symbols().nodes().is_valid(symbol) {
                return Err("computation demand contains a stale source declaration");
            }
            let symbol = program.refusal_declaration(symbol);
            if !program.symbols.symbols().nodes().is_valid(symbol) {
                return Err("computation demand lost its owning declaration");
            }
            if let Ok(index) = rows.binary_search_by_key(&key(symbol), |(symbol, _)| key(*symbol)) {
                if std::mem::replace(&mut visited[index], true) {
                    continue;
                }
                declarations.push(symbol);
                pending.extend(
                    rows[index]
                        .1
                        .iter()
                        .copied()
                        .filter(|symbol| symbol.is_valid()),
                );
            } else {
                declarations.push(symbol);
            }
        }
        Ok(Self::from_symbols(declarations))
    }

    pub fn from_symbols(symbols: impl IntoIterator<Item = SymbolHandle>) -> Self {
        let mut symbols = symbols.into_iter().collect::<Vec<_>>();
        symbols.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
        symbols.dedup();
        Self {
            excluded: false,
            symbols,
        }
    }

    pub fn intersect(&self, other: &Self) -> Self {
        if other.excluded {
            if self.excluded {
                let mut result = self.clone();
                result.symbols.extend(other.symbols.iter().copied());
                result
                    .symbols
                    .sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
                result.symbols.dedup();
                return result;
            }
            return other.intersect(self);
        }
        let mut result = other.clone();
        result.symbols.retain(|symbol| self.contains(*symbol));
        result
    }

    pub fn excluding(&self, other: &Self) -> Self {
        if other.excluded {
            let mut complement = other.clone();
            complement.excluded = false;
            return self.intersect(&complement);
        }
        if self.excluded {
            let mut result = self.clone();
            result.symbols.extend(other.symbols.iter().copied());
            result
                .symbols
                .sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
            result.symbols.dedup();
            result
        } else {
            let mut result = self.clone();
            result.symbols.retain(|symbol| !other.contains(*symbol));
            result
        }
    }

    pub fn include(&mut self, symbol: SymbolHandle) {
        let position = self
            .symbols
            .binary_search_by_key(&(symbol.arena_index(), symbol.generation()), |symbol| {
                (symbol.arena_index(), symbol.generation())
            });
        match (self.excluded, position) {
            (false, Err(position)) => self.symbols.insert(position, symbol),
            (true, Ok(position)) => {
                self.symbols.remove(position);
            }
            _ => {}
        }
    }
}

pub fn collect_selected_program_references(
    program: &TypedTrees,
    selection: &DeclarationSelection,
) -> ProgramReferences {
    collect_program_references_with_roles(program, selection, None)
}

/// Source and inferred types used by these declarations, before publication
/// also associates every selected representation with its semantic data.
pub fn selected_storage_type_references(
    program: &TypedTrees,
    selection: &DeclarationSelection,
) -> Vec<TypeReferenceHandle> {
    collect_program_references_from(
        program,
        ReferenceCollector {
            selection: selection.clone(),
            skip_published_data_layouts: true,
            ..Default::default()
        },
    )
    .type_references
}

#[derive(Default)]
struct ComputationDependencies {
    rows: Vec<(SymbolHandle, Vec<SymbolHandle>)>,
    descriptions_only: Vec<(SymbolHandle, Vec<SymbolHandle>)>,
    owner: SymbolHandle,
    current: ReferenceCollector,
    described_types: Vec<TypeReferenceHandle>,
}

impl ComputationDependencies {
    fn finish(&mut self) {
        let references = std::mem::take(&mut self.current);
        if !self.owner.is_valid() {
            return;
        }
        self.described_types.clear();
        let mut described: Vec<_> = references
            .descriptor_symbols
            .difference(&references.symbols)
            .copied()
            .collect();
        if !described.is_empty() {
            described.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
            self.descriptions_only.push((self.owner, described));
        }
        let mut dependencies: Vec<_> = references
            .symbols
            .into_iter()
            .chain(references.descriptor_symbols)
            .collect();
        dependencies.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
        dependencies.dedup();
        self.rows.push((self.owner, dependencies));
    }
}

impl Extend<SymbolHandle> for ComputationDependencies {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        self.current.extend(symbols);
    }
}

impl TypedReferences for ComputationDependencies {
    fn described_type(
        &mut self,
        program: &TypedTrees,
        reference: TypeReferenceHandle,
        declaration: SymbolHandle,
    ) {
        if !reference.is_valid() {
            return;
        }
        // A type head can occur both as a declaration operand and as a real
        // dependency in the same body. Visiting the former cannot consume
        // the latter's ordinary type-reference visit.
        let head = match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, .. } => Some(*symbol),
            TypeReferenceNode::Generic { base_symbol, .. } => Some(*base_symbol),
            _ => None,
        };
        if head == Some(declaration) {
            if let Err(index) = self
                .described_types
                .binary_search_by_key(&(reference.arena_index(), reference.generation()), |item| {
                    (item.arena_index(), item.generation())
                })
            {
                self.described_types.insert(index, reference);
                visit_type_reference_with_described_head(program, self, reference, head);
            }
        } else {
            visit_type_reference(program, self, reference);
        }
    }
    fn call_operand(
        &mut self,
        program: &TypedTrees,
        call: StaticArgumentCall<'_>,
        operand: ExpressionHandle,
    ) {
        if crate::source_state::reflection::construction::declaration_query_argument_role(
            program, call,
        ) == StaticArgumentRole::DeclarationDescription
            && let Ok(selected) = program.declaration_operand_from_expression(operand)
        {
            // The path supplies declaration authority. Any computation in its
            // applied arguments still goes through the ordinary type visitor.
            if let Some(path) = program.expression_table.name_path_node(operand) {
                for &symbol in program
                    .expression_table
                    .name_path_member_symbols(path.member_symbols)
                {
                    self.declaration_description_dependency(symbol);
                }
                self.declaration_description_dependency(path.head_symbol);
            }
            visit_described_argument(program, self, &selected);
        } else {
            visit_expression(program, self, operand);
        }
    }
    fn derived_declaration_references(&self) -> bool {
        false
    }
    fn declaration(&mut self, symbol: SymbolHandle) -> bool {
        self.finish();
        self.owner = symbol;
        true
    }

    fn declaration_description_dependency(&mut self, symbol: SymbolHandle) {
        self.current.declaration_description_dependency(symbol);
    }

    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        self.current.expression(expression)
    }

    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        self.current.type_reference(reference)
    }

    fn proof_fact(&mut self, fact: arena::Handle<ProofFact>) -> bool {
        self.current.proof_fact(fact)
    }

    fn mathematical_type(&mut self, ty: MathematicalTypeHandle) -> bool {
        self.current.mathematical_type(ty)
    }
}

/// Each declaration's source computation dependencies in one program, sorted
/// by declaration. Building the rows visits the whole program, so a caller
/// that asks several closure questions of one unchanged program builds them
/// once and passes them to each question.
///
/// Actual source computation dependencies omit derived receipt/provenance
/// ownership edges. Those edges keep source custody alive but do not request
/// evaluating the owner again.
pub struct ComputationDependencyRows {
    rows: Vec<(SymbolHandle, Vec<SymbolHandle>)>,
    descriptions_only: Vec<(SymbolHandle, Vec<SymbolHandle>)>,
}

impl ComputationDependencyRows {
    pub fn of(program: &TypedTrees) -> Self {
        let mut declarations = ComputationDependencies::default();
        visit_program(program, &mut declarations);
        declarations.finish();
        let mut rows = declarations.rows;
        rows.sort_unstable_by_key(|(symbol, _)| (symbol.arena_index(), symbol.generation()));
        let mut descriptions_only = declarations.descriptions_only;
        descriptions_only
            .sort_unstable_by_key(|(symbol, _)| (symbol.arena_index(), symbol.generation()));
        Self {
            rows,
            descriptions_only,
        }
    }

    /// Runtime and compile-time computations do not execute a declaration just by describing it.
    pub fn described_dependencies(&self, owner: SymbolHandle) -> &[SymbolHandle] {
        self.descriptions_only
            .binary_search_by_key(&(owner.arena_index(), owner.generation()), |(symbol, _)| {
                (symbol.arena_index(), symbol.generation())
            })
            .map(|i| self.descriptions_only[i].1.as_slice())
            .unwrap_or(&[])
    }

    /// One row per visited declaration, sorted by declaration.
    pub fn rows(&self) -> &[(SymbolHandle, Vec<SymbolHandle>)] {
        &self.rows
    }
}

/// Prepare one expression's actual referenced family through the same source
/// owner used for machine and program references.
pub fn collect_expression_references(
    program: &TypedTrees,
    expression: ExpressionHandle,
) -> ProgramReferences {
    let mut references = ReferenceCollector::default();
    visit_expression(program, &mut references, expression);
    finish_references(references)
}

pub fn collect_program_references_with_roles(
    program: &TypedTrees,
    selection: &DeclarationSelection,
    classify_static_arguments: Option<StaticArgumentClassifier>,
) -> ProgramReferences {
    collect_program_references_from(
        program,
        ReferenceCollector {
            selection: selection.clone(),
            classify_static_arguments,
            ..ReferenceCollector::default()
        },
    )
}

fn collect_program_references_from(
    program: &TypedTrees,
    mut roots: ReferenceCollector,
) -> ProgramReferences {
    visit_program(program, &mut roots);
    for argument in program.designated_static_type_arguments() {
        if roots.selection.contains(argument.owner) {
            visit_type_reference(program, &mut roots, argument.reference);
        }
    }
    finish_references(roots)
}

fn finish_references(roots: ReferenceCollector) -> ProgramReferences {
    let mut type_references = roots
        .types
        .into_iter()
        .chain(roots.alias_argument_types)
        .collect::<Vec<_>>();
    type_references.sort_unstable_by_key(|handle| (handle.arena_index(), handle.generation()));
    type_references.dedup();
    let mut proof_facts = roots.facts.into_iter().collect::<Vec<_>>();
    proof_facts.sort_unstable_by_key(|handle| (handle.arena_index(), handle.generation()));
    ProgramReferences {
        callable_uses: roots.callable_uses,
        declarations: roots.declarations,
        symbols: roots.symbols,
        descriptor_symbols: roots.descriptor_symbols,
        expressions: roots
            .expressions
            .into_iter()
            .chain(roots.alias_argument_expressions)
            .collect(),
        statements: roots.statements,
        type_references,
        proof_facts,
        authored_selection_occurrences: roots.authored_selection_occurrences,
    }
}

/// Machine-owned rows found by owner symbol. Specialization receipts carry
/// their own instance index ([`crate::source_state::MachineSpecializations`]),
/// and authored service ceilings are sorted by owner in their own table.
#[derive(Default)]
pub struct MachineSidecarIndex {
    product_operands: std::sync::OnceLock<
        Vec<(
            SymbolHandle,
            arena::Handle<crate::source_state::product_operand::ProductOperandApplication>,
        )>,
    >,
    requirement_invocations: std::sync::OnceLock<
        Vec<(
            SymbolHandle,
            arena::Handle<crate::callable_applications::AppliedCallableSignature>,
        )>,
    >,
}

fn sidecar_symbol_key(symbol: SymbolHandle) -> u64 {
    (u64::from(symbol.arena_index()) << 32) | u64::from(symbol.generation())
}

fn sidecar_symbol_rows<Row>(
    rows: &[(SymbolHandle, Row)],
    symbol: SymbolHandle,
) -> &[(SymbolHandle, Row)] {
    if rows.is_empty() {
        return &[];
    }
    let key = sidecar_symbol_key(symbol);
    let start = rows.partition_point(|(candidate, _)| sidecar_symbol_key(*candidate) < key);
    let end = start
        + rows[start..].partition_point(|(candidate, _)| sidecar_symbol_key(*candidate) <= key);
    &rows[start..end]
}

impl MachineSidecarIndex {
    pub(crate) fn requirement_invocation_signatures<'program>(
        &'program self,
        program: &'program TypedTrees,
        owner: SymbolHandle,
    ) -> impl Iterator<Item = &'program crate::source_state::signature::StateSignature> {
        // Some visitors never read derived rows. Prepare the complete owner
        // associations only after this machine's visitor asks for them, then
        // reuse them for this immutable walk. Stable sorting preserves arena
        // order within each full owner, including repeated declaration views.
        let rows = self.requirement_invocations.get_or_init(|| {
            let mut rows = program
                .requirement_invocation_signature_rows()
                .collect::<Vec<_>>();
            rows.sort_by_key(|(owner, _)| sidecar_symbol_key(*owner));
            rows
        });
        sidecar_symbol_rows(rows, owner)
            .iter()
            .map(move |(_, row)| program.requirement_invocation_signature(*row))
    }
}

pub fn visit_program(program: &TypedTrees, roots: &mut impl TypedReferences) {
    visit_program_with_sidecars(program, roots, &MachineSidecarIndex::default());
}

fn visit_program_with_sidecars(
    program: &TypedTrees,
    roots: &mut impl TypedReferences,
    sidecars: &MachineSidecarIndex,
) {
    visit_declarations_with_sidecars(program, roots, sidecars);
    for machine in program.machines() {
        if roots.declaration(machine.symbol) {
            visit_machine_with_sidecars(program, roots, machine, Some(sidecars));
        }
    }
}

pub fn visit_product_operand_inputs(
    program: &TypedTrees,
    roots: &mut impl TypedReferences,
    owner: SymbolHandle,
) {
    // A standalone machine walk often has no supplying application at all.
    if program
        .product_operand_applications
        .iter()
        .any(|(_, application)| {
            program
                .static_machine_application(application.supplying_application)
                .lexical_owner
                == owner
        })
    {
        MachineSidecarIndex::default().visit_product_operand_inputs(program, roots, owner);
    }
}

impl MachineSidecarIndex {
    fn visit_product_operand_inputs(
        &self,
        program: &TypedTrees,
        roots: &mut impl TypedReferences,
        owner: SymbolHandle,
    ) {
        if program.product_operand_applications.is_empty() {
            return;
        }
        let rows = self.product_operands.get_or_init(|| {
            let mut rows = program
                .live_product_operand_applications()
                .into_iter()
                .map(|handle| {
                    let application = program.product_operand_applications.get(handle);
                    let source =
                        program.static_machine_application(application.supplying_application);
                    (source.lexical_owner, handle)
                })
                .collect::<Vec<_>>();
            // The live census appends retained-only handles. Within a supplier,
            // references visit all applications in their original arena order.
            rows.sort_unstable_by_key(|(owner, handle)| {
                (sidecar_symbol_key(*owner), handle.arena_index())
            });
            rows
        });
        for &(_, handle) in sidecar_symbol_rows(rows, owner) {
            let application = program.product_operand_applications.get(handle);
            let source = program.static_machine_application(application.supplying_application);
            roots.enter_lexical_scope(application.declaration);
            roots.declaration_description_dependency(application.declaration);
            visit_type_parameters(program, roots, application.declaration_parameters);
            roots.leave_lexical_scope();
            roots.enter_lexical_scope(source.lexical_owner);
            for selection in program
                .product_input_selections
                .span_or_empty(application.input_selections)
            {
                if let Some(occurrence) = selection.occurrence {
                    roots.authored_selection(occurrence);
                }
            }
            visit_static_machine_bindings(program, roots, application.supplying_application);
            // The request selected the head in Product. Its supplied arguments
            // and the provider's own parents still have their original readers.
            let designated = application
                .selected_head(program)
                .map(|_| application.supplying_application);
            visit_static_argument_with_product_head(
                program,
                roots,
                &application.argument,
                designated,
            );
            application.scope.visit_references(program, roots);
            roots.leave_lexical_scope();
        }
    }
}

fn visit_proof_facts(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    facts: arena::HandleSpan<ProofFact>,
) {
    for (offset, fact) in program.proof_facts.span_or_empty(facts).iter().enumerate() {
        let handle = facts.handle_at(offset as u32);
        if retained.proof_fact(handle) {
            visit_proof_fact(program, retained, fact);
        }
    }
}

fn visit_service_reach(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    id: semantic_vocabulary::ServiceReachId,
) {
    let Some(row) = program.service_reaches.definition(id) else {
        return;
    };
    visit_symbol(retained, row.symbol);
    if let Some(application) = &row.application {
        application.arguments.visit_references(program, retained);
    }
}

fn visit_symbol(retained: &mut impl TypedReferences, symbol: SymbolHandle) {
    retained.extend([symbol]);
}

/// A domain's establishment routes name the trait requirement or exact machine
/// that may issue a value into the domain. Lowering and the checker resolve
/// those names from the domain itself, not from any expression, so a reached
/// domain reaches its issuers: a program narrowed to what it reaches must
/// still hold the trait a route names.
fn visit_domain_establishment_routes(
    retained: &mut impl TypedReferences,
    routes: &[source_declarations::DomainEstablishmentRoute],
) {
    for route in routes {
        match *route {
            source_declarations::DomainEstablishmentRoute::CheckedRequirement {
                trait_definition: owner,
                requirement,
            }
            | source_declarations::DomainEstablishmentRoute::BoundaryRequirement {
                boundary_trait: owner,
                requirement,
            } => retained.extend([owner, requirement]),
            source_declarations::DomainEstablishmentRoute::ExactMachine { machine } => {
                retained.extend([machine]);
            }
        }
    }
}

fn visit_callable_symbol(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    symbol: SymbolHandle,
) {
    retained.callable_use(symbol);
    visit_symbol(retained, symbol);
    if !retained.derived_declaration_references() {
        return;
    }
    for (_, plan) in program.access_lifecycle_plans.iter() {
        if let crate::source_state::AccessLifecyclePlan::Evaluated {
            callable,
            policy,
            schema,
            policy_machine,
            storage,
            profile_carrier,
            ..
        } = plan
            && *callable == symbol
        {
            visit_symbol(retained, *policy);
            visit_symbol(retained, *schema);
            visit_symbol(retained, *policy_machine);
            visit_type_reference(program, retained, storage.carrier);
            if let Some(profile) = profile_carrier {
                visit_type_reference(program, retained, *profile);
            }
            for field in [&storage.base, &storage.length] {
                visit_symbol(retained, field.symbol);
                visit_type_reference(program, retained, field.type_reference);
            }
            if let crate::source_state::AccessLifecycleOwner::Run {
                carrier,
                storage,
                count,
                ..
            } = &storage.owner
            {
                visit_type_reference(program, retained, *carrier);
                for field in [storage, count] {
                    visit_symbol(retained, field.symbol);
                    visit_type_reference(program, retained, field.type_reference);
                }
            }
        }
    }
    let Some(application) = program.closed_requirement_application(symbol) else {
        return;
    };
    visit_symbol(retained, application.declaring_trait);
    visit_symbol(retained, application.template);
    application.trait_scope.visit_references(program, retained);
    for reference in application.trait_arguments.iter().copied().chain(
        application
            .local_arguments
            .iter()
            .map(|argument| argument.type_reference()),
    ) {
        visit_type_reference(program, retained, reference);
    }
    let source = program.static_machine_application(application.application);
    visit_symbol(retained, source.binding_declaration);
    visit_static_machine_bindings(program, retained, application.application);
}

fn visit_authored_selection(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    occurrence: crate::source_state::AuthoredDeclarationSelectionOccurrenceId,
) {
    retained.authored_selection(occurrence);
    if let Some(selection) = program.authored_declaration_selections().get(occurrence)
        && let crate::source_state::AuthoredDeclarationSelectionTarget::Resolved(target) =
            selection.target()
        && program.symbols.get(target.selected_symbol()).kind == symbols::SymbolKind::Const
    {
        visit_symbol(retained, target.selected_symbol());
    }
}

pub fn visit_static_argument(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    argument: &StaticMachineArgument,
) {
    visit_static_argument_with_product_head(program, retained, argument, None);
}

fn visit_static_argument_with_product_head(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    argument: &StaticMachineArgument,
    designated: Option<StaticMachineApplicationHandle>,
) {
    if let Some(occurrence) = argument.authored_selection {
        visit_authored_selection(program, retained, occurrence);
    }
    // A literal supplies its value, not a declaration. Keep every nonempty
    // handle so the receiving owner still authenticates malformed references.
    // A named data argument already selects its declaration through its
    // type occurrence. The occurrence retains the supplying invocation even
    // when a generic callable forwards it across a source boundary.
    let named_data = program.symbols.symbols().nodes().is_valid(argument.symbol)
        && program.symbols.get(argument.symbol).kind == symbols::SymbolKind::Data
        && program
            .type_reference_table
            .contains_type_reference(argument.type_reference)
        && matches!(program.type_reference_node(argument.type_reference),
            TypeReferenceNode::Named { symbol, .. }
            | TypeReferenceNode::Generic { base_symbol: symbol, .. }
            if *symbol == argument.symbol);
    if let Some(application) = designated {
        retained.product_application_head(application, argument.symbol);
    } else if argument.symbol != SymbolHandle::invalid() && !named_data {
        visit_callable_symbol(program, retained, argument.symbol);
    }
    visit_type_reference(program, retained, argument.type_reference);
    if program
        .expression_table
        .static_machine_application_is_valid(argument.authored_machine_application)
    {
        let prepared = program.static_machine_application(argument.authored_machine_application);
        retained.static_application(
            argument.authored_machine_application,
            prepared.lexical_owner,
        );
        visit_symbol(retained, prepared.binding_declaration);
    }
    if let Some(application) = &argument.application {
        for nested in application.arguments.iter() {
            visit_static_argument(program, retained, nested);
        }
        if let Some(member) = program.expression_table.static_member(application.member) {
            visit_static_argument(program, retained, member);
        }
    }
}

pub fn visit_static_machine_bindings(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    application: StaticMachineApplicationHandle,
) {
    visit_static_machine_bindings_inner(program, retained, application, &mut HashSet::default());
}

fn visit_static_machine_bindings_inner(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    application: StaticMachineApplicationHandle,
    visited: &mut HashSet<StaticMachineApplicationHandle>,
) {
    if !retained.derived_declaration_references()
        || !application.is_valid()
        || !visited.insert(application)
    {
        return;
    }
    let source = program.static_machine_application(application);
    retained.static_application(application, source.lexical_owner);
    if let Ok(Some((binder, owner))) = program.static_record_source_receiver(application) {
        // Only the authenticated retained application can re-enter its original scope.
        // Source capture reports malformed receiver metadata through static_application.
        retained.enter_lexical_scope(owner);
        retained.declaration_description_dependency(binder);
        retained.leave_lexical_scope();
    }
    visit_static_machine_bindings_inner(
        program,
        retained,
        source.callable_contract_source,
        visited,
    );
    if !program
        .static_machine_application_lifetimes(application)
        .is_empty()
    {
        retained.declaration_description_dependency(source.lifetime_binding_declaration);
    }
    for selection in program
        .product_input_selections
        .span_or_empty(source.input_selections)
    {
        if let Some(occurrence) = selection.occurrence {
            retained.authored_selection(occurrence);
        }
    }
    if let Some(selection) = &program
        .static_machine_application(application)
        .conformance_selection
        && let Some(selected) = selection.application.as_deref()
    {
        visit_closed_conformance_inner(program, retained, selected, visited);
    }
    for applied in program.applied_machine_callables(application) {
        visit_static_machine_bindings_inner(program, retained, applied.provider, visited);
        visit_signature(program, retained, applied.required);
        visit_signature(program, retained, applied.selected);
    }
    for selected in program
        .expression_table
        .static_machine_application_selected_machines(application)
    {
        visit_static_argument(program, retained, selected);
    }
    for binding in program.static_machine_application_bindings(application) {
        use crate::source_state::static_applications::StaticMachineBindingValue;
        match &binding.value {
            StaticMachineBindingValue::Type(reference)
            | StaticMachineBindingValue::Const(reference) => {
                visit_type_reference(program, retained, *reference)
            }
            StaticMachineBindingValue::RuntimeValue {
                type_reference,
                subject,
                expression,
            } => {
                visit_type_reference(program, retained, *type_reference);
                visit_symbol(retained, *subject);
                visit_expression(program, retained, *expression);
            }
            StaticMachineBindingValue::Machine(argument)
            | StaticMachineBindingValue::Proof(argument)
            | StaticMachineBindingValue::Conformance(argument) => {
                visit_static_argument(program, retained, argument)
            }
        }
    }
}

pub fn visit_closed_conformance(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    application: &crate::source_state::ClosedConformanceApplication,
) {
    visit_closed_conformance_inner(program, retained, application, &mut HashSet::default());
}

fn visit_closed_conformance_inner(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    application: &crate::source_state::ClosedConformanceApplication,
    visited: &mut HashSet<StaticMachineApplicationHandle>,
) {
    if !retained.derived_declaration_references() {
        return;
    }
    application.trait_scope.visit_references(program, retained);
    visit_static_machine_bindings_inner(
        program,
        retained,
        application.callable_application,
        visited,
    );
    for argument in &application.const_arguments {
        use crate::source_state::ClosedConformanceConstArgument;
        let (parameter, argument) = match argument {
            ClosedConformanceConstArgument::Evaluated {
                parameter_carrier,
                declared_carrier,
                ..
            } => (*parameter_carrier, *declared_carrier),
            ClosedConformanceConstArgument::CallerExpression {
                parameter_carrier,
                expression,
            } => (*parameter_carrier, *expression),
            ClosedConformanceConstArgument::CallerBinder {
                parameter_carrier,
                binder_carrier,
                ..
            } => (*parameter_carrier, *binder_carrier),
        };
        visit_type_reference(program, retained, parameter);
        visit_type_reference(program, retained, argument);
    }
    for machine in application.machine_arguments.iter() {
        visit_symbol(retained, *machine);
    }
    for argument in application.arguments.iter() {
        visit_static_argument(program, retained, argument);
    }
    for row in &application.rows {
        visit_symbol(retained, row.realization_machine);
        visit_symbol(retained, row.realization_state);
    }
}

fn visit_declaration_dependencies(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    owner: SymbolHandle,
    sidecars: Option<&MachineSidecarIndex>,
) {
    if !retained.derived_declaration_references() {
        return;
    }
    visit_constant_evaluation_entries(program, retained, owner);
    if let Some(index) = sidecars {
        index.visit_product_operand_inputs(program, retained, owner);
    } else {
        visit_product_operand_inputs(program, retained, owner);
    }
    for (_, selected) in program
        .data_implementation_applications
        .iter()
        .filter(|(_, selected)| selected.lexical_owner == owner)
    {
        visit_type_reference(program, retained, selected.source_application);
        visit_type_reference(program, retained, selected.argument);
        visit_static_machine_bindings(program, retained, selected.supplying_application);
        visit_closed_conformance(program, retained, &selected.application);
        for (_, capture) in program
            .captured_machine_applications
            .iter()
            .filter(|(_, capture)| {
                capture.conformance_application == selected.application
                    && program
                        .static_machine_application(capture.supplying_application)
                        .lexical_owner
                        == owner
            })
        {
            for body in &capture.declarations {
                if program
                    .owned_conformance_realization(body.template)
                    .is_some()
                {
                    visit_symbol(retained, body.instance);
                }
            }
        }
    }
    if program.trait_implementation_applications.is_empty() {
        return;
    }
    for (_, selected) in program
        .trait_implementation_applications
        .iter()
        .filter(|(_, selected)| {
            program
                .static_machine_application(selected.supplying_application)
                .lexical_owner
                == owner
        })
    {
        selected.source_scope.visit_references(program, retained);
        visit_type_reference(program, retained, selected.argument);
        visit_static_machine_bindings(program, retained, selected.supplying_application);
        visit_closed_conformance(program, retained, &selected.application);
        if !program.captured_machine_applications.is_empty() {
            for (_, capture) in
                program
                    .captured_machine_applications
                    .iter()
                    .filter(|(_, capture)| {
                        capture.conformance_application == selected.application
                            && program
                                .static_machine_application(capture.supplying_application)
                                .lexical_owner
                                == owner
                    })
            {
                for body in &capture.declarations {
                    if program
                        .owned_conformance_realization(body.template)
                        .is_some()
                    {
                        visit_symbol(retained, body.instance);
                    }
                }
            }
        }
    }
}

/// Types and declarations used to form the implementation's trait application.
pub fn conformance_header_dependencies(
    program: &TypedTrees,
    conformance: &crate::source_state::trait_definition::Conformance,
) -> impl Iterator<Item = SymbolHandle> {
    let mut dependencies = ComputationDependencies::default();
    visit_conformance_header(program, &mut dependencies, conformance);
    let owner = conformance.symbol;
    let references = dependencies.current;
    references
        .symbols
        .into_iter()
        .chain(references.descriptor_symbols)
        .filter(move |symbol| symbol.is_valid() && *symbol != owner)
}

fn visit_conformance_header(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    conformance: &crate::source_state::trait_definition::Conformance,
) {
    visit_type_parameters(program, retained, conformance.type_parameters);
    visit_symbol(retained, conformance.trait_symbol);
    for argument in program.type_reference_handles(conformance.arguments) {
        visit_type_reference(program, retained, *argument);
    }
}

pub fn visit_declarations(program: &TypedTrees, retained: &mut impl TypedReferences) {
    visit_declarations_with_sidecars(program, retained, &MachineSidecarIndex::default());
}

fn visit_declarations_with_sidecars(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    sidecars: &MachineSidecarIndex,
) {
    for alias in program.type_aliases() {
        if !retained.declaration(alias.symbol) {
            continue;
        }
        visit_alias(program, retained, alias);
    }

    for data in program.data_definitions() {
        if !retained.declaration(data.symbol) {
            continue;
        }
        visit_data(program, retained, data, Some(sidecars));
    }

    for definition in program.traits() {
        if !retained.declaration(definition.symbol) {
            continue;
        }
        visit_trait(program, retained, definition, Some(sidecars));
    }

    for conformance in program.conformances() {
        if !retained.declaration(conformance.symbol) {
            continue;
        }
        visit_declaration_dependencies(program, retained, conformance.symbol, Some(sidecars));
        visit_symbol(retained, conformance.symbol);
        visit_conformance_header(program, retained, conformance);
        for row in &conformance.rows {
            visit_symbol(retained, row.declaring_trait);
            visit_symbol(retained, row.requirement);
            visit_symbol(retained, row.realization_machine);
            visit_symbol(retained, row.realization_state);
        }
    }

    for proposition in program.propositions() {
        if !retained.declaration(proposition.symbol) {
            continue;
        }
        visit_declaration_dependencies(program, retained, proposition.symbol, Some(sidecars));
        visit_symbol(retained, proposition.symbol);
        for binder in program.proposition_binders(proposition) {
            visit_symbol(retained, binder.symbol);
            if let crate::source_state::proposition::PropositionBinderKind::Const {
                type_reference,
            } = binder.kind
            {
                visit_type_reference(program, retained, type_reference);
            }
        }
        for parameter in program.proposition_parameters(proposition) {
            visit_type_reference(program, retained, parameter.type_reference);
        }
        match &proposition.body {
            crate::source_state::proposition::PropositionBody::Witness { evidence } => {
                visit_type_reference(program, retained, *evidence);
            }
            crate::source_state::proposition::PropositionBody::Transparent { proposition } => {
                visit_proposition_formula(program, retained, proposition);
            }
            crate::source_state::proposition::PropositionBody::Primitive => {}
        }
    }

    for definition in program.mathematical_definitions() {
        if !retained.declaration(definition.symbol) {
            continue;
        }
        visit_declaration_dependencies(program, retained, definition.symbol, Some(sidecars));
        visit_type_parameters(program, retained, definition.binders);
        for parameter in program.mathematical_parameters(definition.parameters) {
            visit_mathematical_type(program, retained, parameter.ty);
        }
        visit_mathematical_type(program, retained, definition.result);
        match definition.body {
            crate::source_state::mathematical::MathematicalBody::Definition(expression) => {
                visit_expression(program, retained, expression);
            }
            crate::source_state::mathematical::MathematicalBody::DependentArrow {
                binders,
                body,
            } => {
                for binder in program.mathematical_parameters(binders) {
                    visit_mathematical_type(program, retained, binder.ty);
                }
                visit_expression(program, retained, body);
            }
            crate::source_state::mathematical::MathematicalBody::Assumption => {}
        }
    }

    for measure in program.measures() {
        if !retained.declaration(measure.symbol) {
            continue;
        }
        visit_declaration_dependencies(program, retained, measure.symbol, Some(sidecars));
        visit_symbol(retained, measure.symbol);
        if let Some(parameter) = &measure.parameter {
            visit_type_reference(program, retained, parameter.type_reference);
        }
        visit_type_reference(program, retained, measure.return_type);
        for expression in program.expression_table.expression_handles(measure.body) {
            visit_expression(program, retained, *expression);
        }
    }

    for declaration in program.const_declarations() {
        if !retained.declaration(declaration.symbol) {
            continue;
        }
        visit_const(program, retained, declaration, Some(sidecars));
    }

    for operator in program
        .operators()
        .iter()
        .chain(program.machine_token_bindings())
        .chain(
            program
                .domain_definitions()
                .iter()
                .flat_map(|domain| program.domain_operators(domain)),
        )
    {
        if !retained.declaration(operator.symbol) {
            continue;
        }
        visit_declaration_dependencies(program, retained, operator.symbol, Some(sidecars));
        visit_symbol(retained, operator.symbol);
        visit_type_parameters(program, retained, operator.type_parameters);
        for parameter in program
            .tables
            .state_parameters
            .span_or_empty(operator.parameters)
        {
            visit_type_reference(program, retained, parameter.type_reference);
        }
        visit_type_reference(program, retained, operator.return_type);
        for contract in program
            .tables
            .signature_contracts
            .span_or_empty(operator.contracts)
        {
            visit_contract(program, retained, contract);
        }
    }

    for domain in program.domain_definitions() {
        if !retained.declaration(domain.symbol) {
            continue;
        }
        visit_declaration_dependencies(program, retained, domain.symbol, Some(sidecars));
        visit_symbol(retained, domain.symbol);
        visit_type_parameters(program, retained, domain.type_parameters);
        if let Some(selection) = &domain.cleanup_selection {
            visit_cleanup_selection(program, retained, selection);
        }
        visit_type_reference(program, retained, domain.target_type);
        for argument in &domain.index_arguments {
            visit_type_reference(program, retained, *argument);
        }
        visit_proof_facts(program, retained, domain.facts);
        visit_domain_establishment_routes(retained, &domain.establishment_routes);
        retained.extend(domain.content_projections.iter().copied());
        // A reached domain reaches the policy that states its issuance, as
        // it reaches its routes.
        if let Some(policy) = &domain.access_policy {
            visit_static_argument(program, retained, &policy.selection);
        }
    }

    for application in program.applied_domain_applications.iter() {
        // These prepared rows can carry binders from any use of the domain.
        // Source selection visits the arguments on the actual type, cast or
        // membership in its lexical scope. Reachability also needs the
        // instantiated theory, including types introduced by preparation.
        if !retained.inferred_type_references() || !retained.declaration(application.declaration) {
            continue;
        }
        visit_applied_domain_application(program, retained, application);
    }

    for application in &program.applied_data_cleanup_selections {
        if retained.declaration(application.declaration) {
            visit_cleanup_selection(program, retained, &application.selection);
        }
    }

    for schema in program.wire_schemas() {
        if !retained.declaration(schema.symbol) {
            continue;
        }
        visit_declaration_dependencies(program, retained, schema.symbol, Some(sidecars));
        visit_symbol(retained, schema.symbol);
        for member in program.tables.wire_members.span_or_empty(schema.members) {
            if let crate::source_state::wire::WireMember::Field(field) = member {
                visit_type_reference(program, retained, field.type_reference);
            }
        }
    }
}

fn visit_applied_domain_application(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    application: &crate::source_state::domain::AppliedDomainApplication,
) {
    for argument in &application.arguments {
        visit_type_reference(program, retained, *argument);
    }
    let Some(Ok(theory)) = &application.theory else {
        return;
    };
    visit_type_reference(program, retained, theory.target_type);
    visit_proof_facts(program, retained, theory.facts);
    visit_domain_establishment_routes(retained, &theory.establishment_routes);
    retained.extend(theory.content_projections.iter().copied());
    if let Some(selection) = &theory.cleanup_selection {
        visit_cleanup_selection(program, retained, selection);
    }
}

fn visit_cleanup_selection(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    selection: &crate::source_state::domain::CleanupSelection,
) {
    if !retained.derived_declaration_references() {
        return;
    }
    let application = program.static_machine_application(selection.application);
    if let Some(occurrence) = selection.authorization {
        retained.authored_selection(occurrence);
    }
    visit_symbol(retained, application.registration_operation);
    visit_type_reference(program, retained, selection.subject);
    for argument in program.static_machine_application_arguments(selection.application) {
        visit_static_argument(program, retained, argument);
    }
    visit_static_machine_bindings(program, retained, selection.application);
}

pub fn visit_proof_fact(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    fact: &ProofFact,
) {
    match fact {
        ProofFact::Expression(expression) => {
            visit_expression(program, retained, *expression);
        }
        ProofFact::Membership(membership) => {
            if let Some(occurrence) = membership.authored_domain_selection {
                visit_authored_selection(program, retained, occurrence);
            }
            visit_expression(program, retained, membership.value);
            visit_symbol(retained, membership.domain_symbol);
            for argument in program.type_reference_handles(membership.domain_arguments) {
                visit_type_reference(program, retained, *argument);
            }
        }
        ProofFact::Proposition(application) => {
            visit_proposition_application(program, retained, application);
        }
    }
}

fn visit_proposition_application(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    application: &PropositionApplication,
) {
    visit_symbol(retained, application.proposition);
    for binder in application.binder_arguments.iter() {
        if binder.kind == PropositionBinderArgumentKind::Machine {
            visit_symbol(retained, binder.symbol);
        }
    }
    for argument in program
        .expression_table
        .expression_handles(application.arguments)
    {
        visit_expression(program, retained, *argument);
    }
}

fn visit_proposition_formula(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    formula: &PropositionFormula,
) {
    match formula {
        PropositionFormula::Application(application) => {
            visit_proposition_application(program, retained, application);
        }
        PropositionFormula::BooleanExpression(expression) => {
            visit_expression(program, retained, *expression);
        }
    }
}

fn visit_alias(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    alias: &crate::source_state::type_aliases::TypeAliasDefinition,
) {
    visit_symbol(retained, alias.symbol);
    visit_type_parameters(program, retained, alias.type_parameters);
    for bound in &alias.conformance_bounds {
        visit_symbol(retained, bound.trait_symbol);
        for argument in &bound.arguments {
            visit_type_reference(program, retained, *argument);
        }
    }
    visit_type_reference(program, retained, alias.expansion);
}

fn visit_const(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    declaration: &crate::source_state::constant::ConstDeclaration,
    sidecars: Option<&MachineSidecarIndex>,
) {
    visit_declaration_dependencies(program, retained, declaration.symbol, sidecars);
    visit_symbol(retained, declaration.symbol);
    visit_type_reference(program, retained, declaration.declared_type);
    visit_expression(program, retained, declaration.authored_initializer);
    if retained.derived_declaration_references() {
        visit_expression(program, retained, declaration.materialized_initializer);
    }
    if retained.derived_declaration_references()
        && declaration.evaluated_value.is_none()
        && program
            .tables
            .machines
            .is_valid(declaration.evaluation_entry)
    {
        visit_expression(program, retained, declaration.evaluation_expression);
        visit_symbol(
            retained,
            program
                .tables
                .machines
                .get(declaration.evaluation_entry)
                .symbol,
        );
    }
}

fn visit_data(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    data: &crate::source_state::data::DataDefinition,
    sidecars: Option<&MachineSidecarIndex>,
) {
    visit_declaration_dependencies(program, retained, data.symbol, sidecars);
    visit_symbol(retained, data.symbol);
    if retained.published_data_layouts() && !program.plan_laid_layouts.is_empty() {
        for plan in program
            .plan_laid_layouts
            .iter()
            .filter(|plan| plan.data_symbol == data.symbol)
        {
            visit_type_reference(program, retained, plan.application);
            visit_type_reference(program, retained, plan.semantic_type);
            visit_symbol(retained, plan.schema_symbol);
            visit_symbol(retained, plan.policy_symbol);
            visit_symbol(retained, plan.policy_plan_machine_symbol);
            for alternative in plan.target_layouts(program) {
                retained.layout_realization_dependency(alternative.machine);
            }
            for geometry in plan.geometries(program) {
                for demand in &geometry.private_callback_demands {
                    visit_closed_conformance(
                        program,
                        retained,
                        &demand.slot_application.application,
                    );
                }
            }
        }
    }
    if retained.derived_declaration_references() && !program.access_view_plans.is_empty() {
        for plan in program
            .access_view_plans
            .iter()
            .filter(|plan| plan.data_symbol == data.symbol)
        {
            visit_symbol(retained, plan.schema_symbol);
            visit_symbol(retained, plan.policy_symbol);
            visit_symbol(retained, plan.policy_plan_machine_symbol);
            for field in &plan.fields {
                visit_type_reference(program, retained, field.accessor_type);
                visit_type_reference(program, retained, field.value_type);
                if let Some(resident) = &field.atomic_resident {
                    visit_type_reference(program, retained, resident.resident_type);
                }
            }
        }
    }
    visit_type_parameters(program, retained, data.type_parameters);
    visit_type_parameters(program, retained, data.package_parameters);
    for bound in &data.conformance_bounds {
        visit_symbol(retained, bound.trait_symbol);
        for argument in &bound.arguments {
            visit_type_reference(program, retained, *argument);
        }
    }
    if data.predicate_subject_symbol.is_valid() {
        visit_symbol(retained, data.predicate_subject_symbol);
        visit_type_reference(program, retained, data.predicate_subject_type);
    }
    if let Some(instance) = data.generic_instance {
        visit_type_reference(program, retained, instance);
    }
    if let Some(quotient) = &data.quotient {
        visit_type_reference(program, retained, quotient.carrier);
        visit_symbol(retained, quotient.relation_symbol);
    }
    if let Some(selection) = &data.cleanup_selection {
        visit_cleanup_selection(program, retained, selection);
    }
    visit_proof_facts(program, retained, data.requires_facts);
    for member in program.data_members(data) {
        match member {
            crate::source_state::data::DataMember::Field(field) => {
                visit_type_reference(program, retained, field.type_reference);
            }
            crate::source_state::data::DataMember::Variant(variant) => {
                for field in program.data_payload_fields(variant) {
                    visit_type_reference(program, retained, field.type_reference);
                }
                visit_proof_facts(program, retained, variant.requires_facts);
            }
        }
    }
}

fn visit_trait(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    definition: &crate::source_state::trait_definition::TraitDefinition,
    sidecars: Option<&MachineSidecarIndex>,
) {
    visit_declaration_dependencies(program, retained, definition.symbol, sidecars);
    visit_symbol(retained, definition.symbol);
    visit_type_parameters(program, retained, definition.type_parameters);

    for requirement in program
        .trait_requirements(definition)
        .iter()
        .chain(definition.refines.iter())
    {
        visit_symbol(retained, requirement.symbol);
        for argument in program.type_reference_handles(requirement.arguments) {
            visit_type_reference(program, retained, *argument);
        }
    }
    for refinement in &definition.refinement_clauses {
        visit_signature(program, retained, &refinement.signature);
    }
    for bound in &definition.conformance_bounds {
        for argument in &bound.arguments {
            visit_type_reference(program, retained, *argument);
        }
    }
    let include_derived = retained.derived_declaration_references();
    for signature in program.trait_machine_signatures(definition) {
        visit_signature(program, retained, signature);
    }
    if include_derived {
        for contract in program.applied_trait_contracts(definition.symbol) {
            if let Some(scope) = contract.trait_scope {
                scope.visit_references(program, retained);
            }
            visit_signature(program, retained, contract.signature);
        }
    }
}

pub fn visit_signature(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    signature: &crate::source_state::signature::StateSignature,
) {
    if !retained.callable_signature_contents(signature) {
        return;
    }
    retained.callable_signature(signature);
    retained.enter_lexical_scope(signature.symbol);
    visit_constant_evaluation_entries(program, retained, signature.symbol);
    visit_type_parameters(program, retained, signature.type_parameters);
    for bound in &signature.conformance_bounds {
        visit_symbol(retained, bound.binder);
        visit_symbol(retained, bound.trait_symbol);
        for argument in &bound.arguments {
            visit_type_reference(program, retained, *argument);
        }
    }
    for parameter in program
        .tables
        .state_parameters
        .span_or_empty(signature.parameters)
    {
        visit_type_reference(program, retained, parameter.type_reference);
    }
    visit_type_reference(program, retained, signature.return_type);
    for invocation in program
        .tables
        .signature_invokes
        .span_or_empty(signature.invokes)
    {
        match invocation.target {
            AuthoredInvocationTarget::Service(symbol) => visit_symbol(retained, symbol),
            AuthoredInvocationTarget::AppliedService(id) => {
                visit_service_reach(program, retained, id)
            }
            _ => {}
        }
    }
    for contract in program
        .tables
        .signature_contracts
        .span_or_empty(signature.contracts)
    {
        visit_contract(program, retained, contract);
    }
    if let source_declarations::TerminationGuarantee::Terminates { premises } =
        &signature.termination_guarantee
    {
        for premise in premises {
            for profile in program
                .domain_definitions()
                .iter()
                .filter(|definition| definition.semantic_id == premise.profile)
            {
                visit_symbol(retained, profile.symbol);
            }
            visit_symbol(retained, premise.subject.root);
            for projection in &premise.subject.projections {
                visit_symbol(retained, *projection);
            }
        }
    }
    retained.leave_lexical_scope();
}

fn visit_contract(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    contract: &SignatureContract,
) {
    if let crate::source_state::signature::SignatureContractKind::EnsuresForResultCase {
        result_data,
        result_case,
    } = &contract.kind
    {
        visit_symbol(retained, *result_data);
        visit_symbol(retained, *result_case);
    }
    visit_proof_facts(program, retained, contract.facts);
}

fn visit_type_name(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    reference: TypeReferenceHandle,
    symbol: SymbolHandle,
) {
    match program.type_reference_table.operand_origin(reference) {
        crate::source_state::types::TypeOperandOrigin::ProductInput(input) => {
            retained.product_type_input(*input, symbol)
        }
        _ => visit_symbol(retained, symbol),
    }
}

pub fn visit_type_reference(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    type_reference: TypeReferenceHandle,
) {
    visit_type_reference_with_described_head(program, retained, type_reference, None);
}

fn visit_type_reference_with_described_head<R: TypedReferences>(
    program: &TypedTrees,
    retained: &mut R,
    type_reference: TypeReferenceHandle,
    described: Option<SymbolHandle>,
) {
    if !type_reference.is_valid()
        || (described.is_none() && !retained.type_reference(type_reference))
    {
        return;
    }
    visit_type_reference_children(program, retained, type_reference, described);
}

fn visit_type_reference_children<R: TypedReferences>(
    program: &TypedTrees,
    retained: &mut R,
    type_reference: TypeReferenceHandle,
    described: Option<SymbolHandle>,
) {
    let name = |retained: &mut R, symbol| {
        if described == Some(symbol) {
            retained.declaration_description_dependency(symbol);
        } else {
            visit_type_name(program, retained, type_reference, symbol);
        }
    };
    retained.applied_data_members(program, type_reference);
    let extent_argument = program
        .type_reference_table
        .array_extent_argument(type_reference);
    if extent_argument.is_valid() {
        visit_type_reference(program, retained, extent_argument);
    }
    for application in program
        .type_reference_table
        .type_alias_applications(type_reference)
    {
        retained.declaration_description_dependency(application.declaration);
        if retained.type_alias_application(program, application) {
            for argument in program.type_reference_handles(application.arguments) {
                visit_type_reference(program, retained, *argument);
            }
        }
    }
    for origin in program
        .type_reference_table
        .constant_origins(type_reference)
        .into_iter()
        .flatten()
    {
        visit_symbol(retained, origin.declaration);
    }
    match program.type_reference_table.type_reference(type_reference) {
        TypeReferenceNode::Callable { contract } => {
            if retained.callable_contract(*contract) {
                visit_signature(
                    program,
                    retained,
                    &program.runtime_callable_contracts.get(*contract).signature,
                );
            }
        }
        TypeReferenceNode::Reference { referee, .. } => {
            visit_type_reference(program, retained, *referee);
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            visit_type_reference(program, retained, *base_type);
            for constraint in program.type_reference_table.constraints(*constraints) {
                match constraint {
                    crate::source_state::types::TypeConstraintNode::Domain(domain) => {
                        if let Some(input) = domain.product_input.as_deref() {
                            retained.product_type_input(*input, domain.symbol);
                        } else {
                            visit_symbol(retained, domain.symbol);
                        }
                        for argument in &domain.arguments {
                            visit_type_reference(program, retained, *argument);
                        }
                    }
                    crate::source_state::types::TypeConstraintNode::Named(_)
                    | crate::source_state::types::TypeConstraintNode::ArithmeticDomain(_) => {}
                }
            }
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            visit_type_reference(program, retained, *element_type);
            match length {
                FixedArrayLength::ConstParameter { symbol, .. } => {
                    visit_symbol(retained, *symbol);
                }
                FixedArrayLength::ConstCall { machine, .. } => visit_symbol(retained, *machine),
                FixedArrayLength::Expression(value) => {
                    visit_type_reference(program, retained, *value)
                }
                FixedArrayLength::Literal(_) => {}
            }
        }
        TypeReferenceNode::Slice { element_type } => {
            visit_type_reference(program, retained, *element_type);
        }
        TypeReferenceNode::Generic {
            base_symbol,
            arguments,
            lifetime_arguments,
            ..
        } => {
            name(retained, *base_symbol);
            let arguments = program.type_reference_handles(*arguments);
            // A universe level may use the same syntax node as a computed
            // type. Only its edge from the exact sort makes it a level.
            if !retained.visit_proof_operands()
                && arguments.len() == 1
                && lifetime_arguments.is_empty()
                && program
                    .symbols
                    .universe_sort_for_symbol(*base_symbol)
                    .is_some()
            {
                return;
            }
            for argument in arguments {
                visit_type_reference(program, retained, *argument);
            }
        }
        TypeReferenceNode::ConstExpression(expression) => {
            if retained.type_expression(*expression) {
                visit_expression(program, retained, *expression);
            }
        }
        // A checked const argument (an integer, or the canonical value of a
        // record constant such as `Sizes::SIZE`) is a value, not a
        // declaration. Its constant origins were visited above; every present
        // coordinate and unresolved ordinary name must still reach the
        // receiving visitor.
        TypeReferenceNode::Named { symbol, .. }
            if *symbol == SymbolHandle::invalid()
                && (program
                    .static_const_literal_from_type_reference(type_reference)
                    .is_some()
                    || crate::source_state::canonical_const_argument_value(
                        program,
                        type_reference,
                    )
                    .is_some()) => {}
        TypeReferenceNode::Named { symbol, .. } => {
            name(retained, *symbol);
        }
        TypeReferenceNode::Unit => {}
    }
}

pub fn visit_expression(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    expression: ExpressionHandle,
) {
    if !expression.is_valid() || !retained.expression(expression) {
        return;
    }
    visit_expression_children(program, retained, expression);
}

fn visit_expression_children(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    expression: ExpressionHandle,
) {
    if retained.derived_declaration_references() {
        visit_type_reference(
            program,
            retained,
            program
                .expression_table
                .constructed_value_type_reference(expression),
        );
        visit_type_reference(
            program,
            retained,
            program
                .expression_table
                .construction_required_type_reference(expression),
        );
    }
    let authored = program.expression_table.materialization_source(expression);
    if authored.is_valid() && retained.type_expression(authored) {
        visit_expression(program, retained, authored);
    }
    for occurrence in program
        .expression_table
        .authored_selection_occurrences(expression)
    {
        visit_authored_selection(program, retained, occurrence);
    }
    match program.expression_table.expression(expression) {
        ExpressionNode::MachineValue(value) => {
            retained.machine_value_dependencies(program, value);
        }
        ExpressionNode::Block(block) => {
            for statement in program.statement_table.statements(block.statements) {
                visit_statement(program, retained, statement);
            }
            visit_expression(program, retained, block.tail);
        }
        ExpressionNode::Match(match_expression) => {
            for subject in program
                .expression_table
                .match_subject_values(*match_expression)
            {
                visit_expression(program, retained, subject);
            }
            for arm in program.expression_table.match_arms(match_expression.arms) {
                visit_match_arm(program, retained, arm);
            }
        }
        ExpressionNode::SavedSubject(saved) => {
            visit_expression(
                program,
                retained,
                program
                    .expression_table
                    .value_capture(saved.capture)
                    .subject,
            );
            visit_expression(program, retained, saved.pattern_head);
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for element in program.expression_table.expression_handles(*elements) {
                visit_expression(program, retained, *element);
            }
        }
        ExpressionNode::Atomic(atomic) => {
            for input in atomic.inputs() {
                visit_expression(program, retained, input);
            }
            visit_expression(program, retained, atomic.result);
        }
        ExpressionNode::Binary(binary) => {
            visit_expression(program, retained, binary.left);
            visit_expression(program, retained, binary.right);
        }
        ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::String(_) => {}
        ExpressionNode::Cast(cast) => {
            visit_expression(program, retained, cast.value);
            visit_type_reference(program, retained, cast.target_type);
            if retained.derived_declaration_references() {
                visit_type_reference(program, retained, cast.result_type);
                visit_type_reference(program, retained, cast.operand_type);
                visit_type_reference(program, retained, cast.recast_storage_type);
            }
            // Intrinsic conversions, recasts and builtin policy entries may
            // omit a named domain. Every nonempty coordinate still reaches
            // authentication; an Exact entry with no domain reports that
            // missing coordinate instead of silently losing the dependency.
            if cast.semantic_domain_symbol != SymbolHandle::invalid()
                || !cast.semantic_domain.is_empty()
                || !cast.semantic_domain_arguments.is_empty()
                || cast.semantic_domain_id != semantic_vocabulary::SemanticDomainId::NULL
                || (cast.form.entry().is_some()
                    && cast.domain == numerics::arithmetic::ArithmeticDomain::Exact)
            {
                visit_symbol(retained, cast.semantic_domain_symbol);
            }
            for argument in program.type_reference_handles(cast.semantic_domain_arguments) {
                visit_type_reference(program, retained, *argument);
            }
        }
        ExpressionNode::Call(call) => {
            visit_call_expression(program, retained, expression, call);
        }
        ExpressionNode::Indexed(indexed) => {
            visit_expression(program, retained, indexed.collection);
            visit_expression(program, retained, indexed.index);
        }
        ExpressionNode::Member(member) => {
            visit_expression(program, retained, member.receiver);
            match member.selection {
                crate::source_state::expression::MemberSelection::Field(symbol) => {
                    visit_symbol(retained, symbol)
                }
                crate::source_state::expression::MemberSelection::Unresolved => {
                    visit_symbol(retained, SymbolHandle::invalid())
                }
                crate::source_state::expression::MemberSelection::CollectionMeasure(_) => {}
            }
        }
        ExpressionNode::Borrow(borrow) => {
            visit_expression(program, retained, borrow.target);
        }
        ExpressionNode::Name(path) => {
            visit_name_path(program, retained, path);
        }
        ExpressionNode::Range(range) => {
            visit_expression(program, retained, range.start);
            visit_expression(program, retained, range.end);
        }
        ExpressionNode::StructLiteral(literal) => {
            visit_type_reference(program, retained, literal.application_type);
            if let Some(package) = &literal.package {
                for witness in &package.witnesses {
                    visit_type_reference(program, retained, *witness);
                }
                for field in &package.fields {
                    visit_symbol(retained, field.symbol);
                    visit_type_reference(program, retained, field.ty);
                }
            }

            visit_symbol(retained, literal.type_symbol);
            if let Some(case_symbol) = literal.case_symbol {
                visit_symbol(retained, case_symbol);
            }
            for field in program.expression_table.struct_fields(literal.fields) {
                visit_expression(program, retained, field.value);
            }
        }
        ExpressionNode::Unary(unary) => {
            visit_expression(program, retained, unary.operand);
        }
        ExpressionNode::TypeExpression(type_reference)
        | ExpressionNode::ZeroValue(type_reference) => {
            visit_type_reference(program, retained, *type_reference);
        }
    }
    retained.leave_expression(expression);
}

fn visit_match_arm(program: &TypedTrees, retained: &mut impl TypedReferences, arm: &TableMatchArm) {
    for &component in program.expression_table.match_patterns(arm.patterns) {
        visit_match_pattern(program, retained, component);
    }
    visit_expression(program, retained, arm.guard);
    visit_expression(program, retained, arm.value);
}

fn visit_match_pattern(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    pattern: crate::source_state::expression::MatchPattern,
) {
    for expression in program.expression_table.match_pattern_dependencies(pattern) {
        visit_expression(program, retained, expression);
    }
    if let crate::source_state::expression::MatchPattern::Destructure(pattern) = pattern {
        visit_type_reference(program, retained, pattern.application_type);
        for field in program.expression_table.match_fields(pattern.fields) {
            visit_symbol(retained, field.field_symbol);
        }
    }
}

fn visit_name_path(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    path: &TableNamePath,
) {
    let absent = SymbolHandle::invalid();
    // An applied declaration path stores its head and member coordinates in
    // the static application. Its plain name slots can all be absent.
    if path.reserved_result_of == absent
        && path.head_symbol == absent
        && path.symbol == absent
        && program
            .expression_table
            .name_path_member_symbols(path.member_symbols)
            .iter()
            .all(|member| *member == absent)
        && let Some(argument) = program
            .expression_table
            .static_member(path.static_application)
        && program.symbols.symbols().nodes().is_valid(argument.symbol)
    {
        visit_described_argument(program, retained, argument);
        return;
    }
    if path.reserved_result_of != absent {
        // A reserved result is identified by its contract owner. Its ordinary
        // name slots are absent; every coordinate actually present still counts.
        visit_symbol(retained, path.reserved_result_of);
        for symbol in [path.head_symbol, path.symbol] {
            if symbol != absent {
                visit_symbol(retained, symbol);
            }
        }
    } else {
        visit_symbol(retained, path.head_symbol);
        visit_symbol(retained, path.symbol);
    }
    let members = program
        .expression_table
        .name_path_member_symbols(path.member_symbols);
    let first_declaration = if path.reserved_result_of != absent {
        usize::from(members.first() == Some(&absent))
    } else {
        // A file or package prefix selects the head declaration. Only the
        // empty slots before that exact head belong to the import prefix.
        members
            .iter()
            .position(|member| *member != absent)
            .filter(|&index| members[index] == path.head_symbol)
            .unwrap_or(0)
    };
    for member in &members[first_declaration..] {
        visit_symbol(retained, *member);
    }
    if let Some(argument) = program
        .expression_table
        .static_member(path.static_application)
    {
        visit_described_argument(program, retained, argument);
    }
}

fn visit_described_argument(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    argument: &StaticMachineArgument,
) {
    // Literal and type-only operands have no declaration of their own.
    // Their type and application still carry the actual dependencies.
    if argument.symbol != SymbolHandle::invalid() {
        retained.declaration_description_dependency(argument.symbol);
    }
    retained.described_type(program, argument.type_reference, argument.symbol);
    if let Some(application) = &argument.application {
        for nested in &application.arguments {
            // The kernel reads the expression inside a strict type former. Its
            // carrier and arguments can still contain ordinary evaluation requests.
            if !retained.visit_proof_operands()
                && application.arguments.len() == 1
                && application.lifetime_arguments.is_empty()
                && program.symbols.symbols().nodes().is_valid(argument.symbol)
                && matches!(
                    program
                        .symbols
                        .fixed_core_declaration_for_symbol(argument.symbol),
                    Some(
                        symbols::FixedCoreDeclaration::Box | symbols::FixedCoreDeclaration::Squash
                    )
                )
                && program
                    .type_reference_table
                    .contains_type_reference(nested.type_reference)
                && let TypeReferenceNode::ConstExpression(expression) =
                    program.type_reference_node(nested.type_reference)
            {
                visit_expression(program, retained, *expression);
                continue;
            }
            visit_described_argument(program, retained, nested);
        }
        if let Some(member) = program.expression_table.static_member(application.member) {
            visit_described_argument(program, retained, member);
        }
    }
}

fn visit_static_requirement_dispatch(
    retained: &mut impl TypedReferences,
    dispatch: &crate::source_state::StaticRequirementDispatch,
) {
    visit_symbol(retained, dispatch.realization_machine);
    visit_symbol(retained, dispatch.realization_state);
    visit_symbol(retained, dispatch.requirement);
    visit_symbol(retained, dispatch.declaring_trait);
}

fn visit_interrupt_registration(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    installation: &crate::source_state::expression::InstalledInterruptOperationRequest,
) {
    visit_symbol(retained, installation.registrar_trait);
    if retained.derived_declaration_references()
        && let Some(registrar) = installation.prepared.as_deref()
    {
        visit_callable_symbol(program, retained, registrar.target);
        visit_static_machine_bindings(program, retained, registrar.application);
        registrar
            .receiving_scope
            .visit_references(program, retained);
    }
    visit_static_argument(program, retained, &installation.registrar);
    visit_static_argument(program, retained, &installation.timer_slot);
}

fn visit_call_expression(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    expression: ExpressionHandle,
    call: &TableCallExpression,
) {
    if let Some(binding) = call.runtime_call {
        visit_expression(program, retained, binding.callee);
        if binding.contract.is_valid() && retained.callable_contract(binding.contract) {
            visit_signature(
                program,
                retained,
                &program
                    .runtime_callable_contracts
                    .get(binding.contract)
                    .signature,
            );
        }
    }
    // Every nominal target is a dependency, including the declaration that
    // supplies a byte predicate. Computed calls and layout queries can omit
    // the target. All other missing or malformed handles reach admission.
    if call.target_symbol != SymbolHandle::invalid()
        || (call.runtime_call.is_none() && call.layout_query.is_none())
    {
        visit_callable_symbol(program, retained, call.target_symbol);
    }
    if retained.collects_symbols() {
        for operator in
            crate::source_state::operator::named_expression_call_candidates(program, call)
        {
            visit_symbol(retained, operator.symbol);
        }
        // Overload selection runs after the walk, so the walk keeps every
        // member of a named machine family the call may select.
        if let Some(path) =
            crate::source_state::operator::named_expression_call_family_path(program, call)
        {
            let reference = program.expression_table.source_span(expression);
            for member in
                crate::source_state::operator::named_call_family_members(program, &path, reference)
            {
                visit_symbol(retained, member);
            }
        }
    }
    if call.static_machine_parameter.is_valid() {
        visit_symbol(retained, call.static_machine_parameter);
    }
    if call.authored_machine_application.is_valid() {
        visit_symbol(
            retained,
            program
                .static_machine_application(call.authored_machine_application)
                .registration_operation,
        );
    }
    visit_expression(program, retained, call.receiver);
    if call.requirement_application.is_valid() {
        visit_type_reference(program, retained, call.requirement_application);
    }
    match program
        .expression_table
        .build_selection_request(call.build_selection)
    {
        Some(BuildSelectionRequest::ProviderReadiness(request)) => {
            visit_type_reference(program, retained, request.requirement)
        }
        Some(BuildSelectionRequest::Service { requirement, .. }) => {
            visit_type_reference(program, retained, *requirement)
        }
        _ => {}
    }
    if let Some(dispatch) = &call.static_requirement_dispatch {
        visit_static_requirement_dispatch(retained, dispatch);
    }
    if retained.call_arguments(program, StaticArgumentCall::Expression(expression, call)) {
        for argument in StaticArgumentCall::Expression(expression, call).arguments(program) {
            visit_static_argument(program, retained, argument);
        }
        visit_static_machine_bindings(program, retained, call.authored_machine_application);
    }
    if let Some(quotient) = &call.quotient_operation {
        visit_static_argument(program, retained, &quotient.representative_operation);
        for theorem in quotient.theorem_evidence.iter() {
            visit_static_argument(program, retained, &theorem.application);
        }
    }
    if let Some(installation) = &call.installed_interrupt_operation {
        visit_interrupt_registration(program, retained, installation);
    }
    if let Some(layout) = &call.private_layout_operation {
        visit_static_argument(program, retained, &layout.selected_slot);
    }
    if let Some(query) = &call.native_code_layout {
        visit_static_argument(program, retained, &query.operand);
    }
    if let Some(operand) = call
        .layout_query
        .as_ref()
        .and_then(|query| query.type_operand())
    {
        visit_static_argument(program, retained, operand);
    }
    for &argument in program.expression_table.expression_handles(call.arguments) {
        retained.call_operand(
            program,
            StaticArgumentCall::Expression(expression, call),
            argument,
        );
    }
}

fn visit_conformance(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    conformance: &TraitConformance,
) {
    visit_symbol(retained, conformance.symbol);
    visit_symbol(retained, conformance.requirement_symbol);
    visit_expression(program, retained, conformance.via_expression);
    for argument in program.type_reference_handles(conformance.arguments) {
        visit_type_reference(program, retained, *argument);
    }
}

fn visit_statement(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    statement: &StatementNode,
) {
    if !retained.statement(statement) {
        return;
    }
    for (role, expression) in program.tables.expression_roots(statement) {
        if retained.statement_expression(role) {
            if let (StatementRootRole::CallArgument, StatementNode::Call(call)) = (role, statement)
            {
                retained.call_operand(program, StaticArgumentCall::Statement(call), expression);
            } else {
                visit_expression(program, retained, expression);
            }
        }
    }
    match statement {
        StatementNode::Assembly(_) => {}
        StatementNode::Call(call) => {
            if let Some(binding) = call.runtime_call
                && binding.contract.is_valid()
                && retained.callable_contract(binding.contract)
            {
                visit_signature(
                    program,
                    retained,
                    &program
                        .runtime_callable_contracts
                        .get(binding.contract)
                        .signature,
                );
            }
            if let Some(occurrence) = call.authored_call_selection {
                visit_authored_selection(program, retained, occurrence);
            }
            if call.runtime_call.is_none() || call.target_symbol.is_valid() {
                visit_callable_symbol(program, retained, call.target_symbol);
            }
            if retained.collects_symbols() {
                for operator in
                    crate::source_state::operator::named_statement_call_candidates(program, call)
                {
                    visit_symbol(retained, operator.symbol);
                }
                if let Some(path) =
                    crate::source_state::operator::named_statement_call_family_path(program, call)
                {
                    for member in crate::source_state::operator::named_call_family_members(
                        program,
                        &path,
                        call.source_span,
                    ) {
                        visit_symbol(retained, member);
                    }
                }
            }
            if call.static_machine_parameter.is_valid() {
                visit_symbol(retained, call.static_machine_parameter);
            }
            if call.authored_machine_application.is_valid() {
                visit_symbol(
                    retained,
                    program
                        .static_machine_application(call.authored_machine_application)
                        .registration_operation,
                );
            }
            if let Some(dispatch) = &call.static_requirement_dispatch {
                visit_static_requirement_dispatch(retained, dispatch);
            }
            if let Some(installation) = &call.installed_interrupt_operation {
                visit_interrupt_registration(program, retained, installation);
            }
            if retained.call_arguments(program, StaticArgumentCall::Statement(call)) {
                for argument in StaticArgumentCall::Statement(call).arguments(program) {
                    visit_static_argument(program, retained, argument);
                }
                visit_static_machine_bindings(program, retained, call.authored_machine_application);
            }
        }
        StatementNode::LocalData(local) => {
            if !local.type_is_inferred || retained.inferred_type_references() {
                visit_type_reference(program, retained, local.type_reference);
            }
            for field in program.expression_table.match_fields(local.pattern_fields) {
                if field.field_symbol.is_valid() {
                    visit_symbol(retained, field.field_symbol);
                }
            }
            if local.pattern_subject.is_valid() {
                visit_symbol(retained, local.pattern_subject);
            }
        }
        StatementNode::Assignment(_) => {}
        StatementNode::Transition(transition) => {
            for pattern in program
                .statement_table
                .transition_patterns(transition.patterns)
            {
                visit_expression(program, retained, pattern.subject);
                visit_match_pattern(
                    program,
                    retained,
                    crate::source_state::expression::MatchPattern::Destructure(pattern.pattern),
                );
            }

            for target in transition.targets() {
                if let TransitionTargetNode::Named {
                    path,
                    authored_call_selection,
                    ..
                } = program.statement_table.transition_target(target)
                {
                    if let Some(occurrence) = authored_call_selection {
                        visit_authored_selection(program, retained, *occurrence);
                    }
                    visit_symbol(retained, path.symbol);
                    // A static transition has no receiver. Every present
                    // coordinate still reaches validation, even if stale.
                    if path.receiver_symbol != SymbolHandle::invalid() {
                        visit_symbol(retained, path.receiver_symbol);
                    }
                    visit_symbol(retained, path.head_symbol);
                }
                if retained.collects_symbols()
                    && let Some((name, reference)) =
                        crate::source_state::operator::named_transition_family_path(program, target)
                {
                    for member in crate::source_state::operator::named_call_family_members(
                        program, name, reference,
                    ) {
                        visit_symbol(retained, member);
                    }
                }
            }
        }
        StatementNode::AssemblyFact(fact) => visit_proof_facts(
            program,
            retained,
            arena::HandleSpan::from_parts(fact.fact, 1),
        ),
        StatementNode::Expression(_) | StatementNode::Evaluate { .. } => {}
    }
}

fn visit_type_parameters(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    parameters: arena::HandleSpan<crate::source_state::data::TypeParameter>,
) {
    use crate::source_state::data::TypeParameterKind;
    for parameter in program.data_type_parameters.span_or_empty(parameters) {
        match &parameter.kind {
            TypeParameterKind::Const { type_reference } => {
                retained.static_parameter_type(program, *type_reference);
                visit_type_reference(program, retained, *type_reference)
            }
            TypeParameterKind::Value { type_reference } => {
                visit_type_reference(program, retained, *type_reference)
            }
            TypeParameterKind::Proof { contract } => visit_signature(program, retained, contract),
            TypeParameterKind::Machine { contract } => match contract {
                crate::source_state::data::MachineParameterContract::Structural(signature) => {
                    visit_signature(program, retained, signature);
                }
                crate::source_state::data::MachineParameterContract::Nominal {
                    receiving_trait,
                    requirement,
                    receiving_arguments,
                    trait_definition,
                    trait_arguments,
                    instantiated,
                    ..
                } => {
                    visit_symbol(retained, *receiving_trait);
                    visit_symbol(retained, *trait_definition);
                    visit_symbol(retained, *requirement);
                    for argument in receiving_arguments.iter().chain(trait_arguments) {
                        visit_type_reference(program, retained, *argument);
                    }
                    if retained.expands_nominal_callback_binders()
                        && let Some(signature) = instantiated
                    {
                        visit_signature(program, retained, signature);
                    }
                }
                crate::source_state::data::MachineParameterContract::RequirementIdentity => {}
            },
            TypeParameterKind::Proposition { contract } => {
                for parameter in program
                    .tables
                    .state_parameters
                    .span_or_empty(contract.parameters)
                {
                    visit_type_reference(program, retained, parameter.type_reference);
                }
            }
            TypeParameterKind::Type => {}
            TypeParameterKind::Implementation => visit_symbol(retained, parameter.symbol),
        }
    }
}

pub fn visit_machine(program: &TypedTrees, retained: &mut impl TypedReferences, machine: &Machine) {
    visit_machine_with_sidecars(program, retained, machine, None);
}

fn visit_machine_with_sidecars(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    machine: &Machine,
    sidecars: Option<&MachineSidecarIndex>,
) {
    retained.enter_lexical_scope(machine.symbol);
    let body = retained.machine_body(machine);
    if retained.derived_declaration_references() {
        if let Some(declaration) = program.const_declaration_for_evaluation_entry(machine.symbol) {
            visit_symbol(retained, declaration.symbol);
        }
        if let Some(entry) = program.constant_evaluation_entry(machine.symbol) {
            retained.declaration_description_dependency(entry.owner);
        }
        visit_declaration_dependencies(program, retained, machine.symbol, sidecars);
        if let Some(sidecars) = sidecars {
            for signature in sidecars.requirement_invocation_signatures(program, machine.symbol) {
                visit_signature(program, retained, signature);
            }
        } else {
            for signature in program.requirement_invocation_signatures(machine.symbol) {
                visit_signature(program, retained, signature);
            }
        }
        if let Some(origin) = machine.lexical_region_origin {
            retained.declaration_description_dependency(origin.machine);
            retained.declaration_description_dependency(origin.state);
        }
        if !program.captured_machine_applications.is_empty() {
            for (capture, declaration) in program
                .captured_declarations()
                .filter(|(_, declaration)| declaration.instance == machine.symbol)
            {
                visit_symbol(retained, declaration.template);
                if program
                    .owned_conformance_realization(declaration.template)
                    .is_none()
                {
                    let parent = program.symbols.get(declaration.instance).parent;
                    if let Some(enclosing) = program.machine_by_own_or_state_symbol(parent) {
                        visit_symbol(retained, enclosing.symbol);
                    }
                }
                for (_, selected) in
                    program
                        .data_implementation_applications
                        .iter()
                        .filter(|(_, selected)| {
                            selected.supplying_application == capture.supplying_application
                                && selected.application == capture.conformance_application
                        })
                {
                    visit_type_reference(program, retained, selected.source_application);
                }
                visit_symbol(retained, capture.conformance_application.declaration);
                visit_static_machine_bindings(program, retained, capture.binding_application());
                visit_static_machine_bindings(program, retained, capture.supplying_application);
                visit_closed_conformance(program, retained, &capture.conformance_application);
            }
        }
        let mut visit_specialization =
            |specialization: &crate::source_state::MachineSpecialization| {
                visit_symbol(retained, specialization.template);
                visit_type_parameters(program, retained, specialization.template_parameters);
                visit_static_machine_bindings(
                    program,
                    retained,
                    specialization.binding_application,
                );
                for application in &specialization.conformance_applications {
                    visit_closed_conformance(program, retained, application);
                }
            };
        for specialization in program.machine_specializations.for_instance(machine.symbol) {
            visit_specialization(specialization);
        }
        if body {
            for custody in program.ranking_expression_custody.owned_by(machine.symbol) {
                for subject in &custody.subjects {
                    visit_expression(program, retained, *subject);
                }
                for argument in &custody.view_arguments {
                    visit_expression(program, retained, *argument);
                }
                if let Some(rank_range) = custody.rank_range {
                    visit_expression(program, retained, rank_range);
                }
            }
        }
        if body && !program.proof_output_calls.is_empty() {
            for output in program
                .proof_output_calls
                .iter()
                .filter(|row| row.machine_symbol == machine.symbol)
            {
                visit_expression(program, retained, output.call);
            }
        }
    }
    let from = machine.symbol;
    visit_type_parameters(program, retained, machine.type_parameters);
    for equation in program
        .declared_type_equations
        .span_or_empty(machine.declared_type_equations)
    {
        visit_type_reference(program, retained, equation.parameter);
        visit_type_reference(program, retained, equation.definition);
    }
    if machine.attached_domain_symbol.is_valid() {
        visit_symbol(retained, machine.attached_domain_symbol);
    }
    visit_type_reference(program, retained, machine.attached_data_application);
    for contract in program
        .tables
        .signature_contracts
        .span_or_empty(machine.contracts)
    {
        visit_contract(program, retained, contract);
    }

    for invocation in program.machine_invokes(machine) {
        match invocation.target {
            AuthoredInvocationTarget::Service(symbol) => visit_symbol(retained, symbol),
            AuthoredInvocationTarget::AppliedService(id) => {
                visit_service_reach(program, retained, id)
            }
            _ => {}
        }
    }

    if retained.derived_declaration_references() {
        for row in program.authored_service_reach_rows_for(from) {
            for target in &row.targets {
                match target.service {
                    crate::source_state::signature::ReachSubject::Static(symbol) => {
                        visit_symbol(retained, symbol)
                    }
                    crate::source_state::signature::ReachSubject::Service(id) => {
                        visit_service_reach(program, retained, id)
                    }
                }
            }
        }
    }
    for conformance in program.machine_trait_conformances(machine) {
        visit_conformance(program, retained, conformance);
    }

    for owned in program.machine_owned_data(machine) {
        visit_type_reference(program, retained, owned.type_reference);
        if body {
            visit_expression(program, retained, owned.initial_value);
        }
    }

    for bound in &machine.conformance_bounds {
        for argument in &bound.arguments {
            visit_type_reference(program, retained, *argument);
        }
    }

    for state in program.machine_states(machine) {
        visit_constant_evaluation_entries(program, retained, state.symbol);
        for parameter in program.state_parameters(state) {
            visit_type_reference(program, retained, parameter.type_reference);
        }
        visit_type_reference(program, retained, state.return_type);
        for contract in program.state_contracts(state) {
            visit_proof_facts(program, retained, contract.facts);
        }
        if body {
            for (handle, statement) in program
                .statement_table
                .iter_statements(state.statement_nodes)
            {
                retained.statement_handle(handle);
                visit_statement(program, retained, statement);
            }
        }
    }
    retained.leave_lexical_scope();
}

fn visit_constant_evaluation_entries(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    owner: SymbolHandle,
) {
    for (_, recipe) in program.constant_recipes.iter() {
        for context in program
            .constant_expression_contexts
            .span_or_empty(recipe.contexts)
        {
            if context.owner == owner && context.evaluation_entry.is_valid() {
                visit_symbol(retained, context.evaluation_entry);
            }
        }
    }
}

fn visit_mathematical_type(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    handle: MathematicalTypeHandle,
) {
    use crate::source_state::mathematical::MathematicalType;
    if !handle.is_valid() || !retained.mathematical_type(handle) {
        return;
    }
    match program.mathematical_type(handle) {
        MathematicalType::Ordinary(reference) => {
            visit_type_reference(program, retained, *reference)
        }
        MathematicalType::Arrow {
            binder,
            domain,
            codomain,
        } => {
            visit_mathematical_type(program, retained, *domain);
            if let Some(symbol) = binder {
                visit_symbol(retained, *symbol);
            }
            visit_mathematical_type(program, retained, *codomain);
        }
        MathematicalType::Application { callee, arguments } => {
            visit_mathematical_type(program, retained, *callee);
            for argument in program.expression_table.expression_handles(*arguments) {
                visit_expression(program, retained, *argument);
            }
        }
    }
}

/// One place where a visited declaration names a constant. `expression` is
/// invalid when the name sits in a type position rather than an expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConstantUse {
    pub constant: SymbolHandle,
    pub expression: ExpressionHandle,
}

/// Collects the places where chosen declarations name chosen constants.
///
/// Two readers ask this. Build-time evaluation asks which declaration reads
/// a constant no stage evaluated; a Build admission asks whether the
/// declarations of its accepted module read any constant at all. Both walk
/// declarations with the ordinary reference visitor, so a constant reached
/// through a type position or a static argument counts like one named in a
/// body.
pub struct ConstantUses<Include> {
    /// The constants looked for, sorted by `constant_key`.
    constants: Vec<SymbolHandle>,
    /// Whether a declaration's own references are uses.
    include: Include,
    expression: ExpressionHandle,
    uses: Vec<ConstantUse>,
}

fn constant_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

impl<Include: FnMut(SymbolHandle) -> bool> ConstantUses<Include> {
    pub fn new(mut constants: Vec<SymbolHandle>, include: Include) -> Self {
        constants.sort_unstable_by_key(|symbol| constant_key(*symbol));
        Self {
            constants,
            include,
            expression: ExpressionHandle::invalid(),
            uses: Vec::new(),
        }
    }

    /// The uses in source visiting order, one per naming occurrence.
    pub fn into_uses(self) -> Vec<ConstantUse> {
        self.uses
    }
}

impl<Include> Extend<SymbolHandle> for ConstantUses<Include> {
    fn extend<Symbols: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: Symbols) {
        for symbol in symbols {
            if self
                .constants
                .binary_search_by_key(&constant_key(symbol), |constant| constant_key(*constant))
                .is_ok()
            {
                self.uses.push(ConstantUse {
                    constant: symbol,
                    expression: self.expression,
                });
            }
        }
    }
}

impl<Include: FnMut(SymbolHandle) -> bool> TypedReferences for ConstantUses<Include> {
    fn declaration(&mut self, symbol: SymbolHandle) -> bool {
        self.expression = ExpressionHandle::invalid();
        (self.include)(symbol)
    }
    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        self.expression = expression;
        true
    }
}

#[cfg(test)]
mod conformance_occurrence_tests {
    use super::*;
    use crate::source_state::static_applications::StaticConformanceSelection;
    #[derive(Default)]
    struct Sink(Vec<SymbolHandle>);
    impl Extend<SymbolHandle> for Sink {
        fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, iter: T) {
            self.0.extend(iter);
        }
    }
    impl TypedReferences for Sink {}

    pub(crate) fn occurrence_call(
        program: &mut TypedTrees,
        owner: SymbolHandle,
    ) -> (ExpressionHandle, StaticMachineApplicationHandle) {
        let application = program.expression_table.retain_static_machine_application(
            Default::default(),
            Default::default(),
            &[],
        );
        let source = program
            .expression_table
            .static_machine_application_mut(application);
        source.lexical_owner = owner;
        source.conformance_selection = Some(Box::new(StaticConformanceSelection::default()));
        let expression =
            program
                .expression_table
                .insert(ExpressionNode::Call(TableCallExpression {
                    runtime_call: None,
                    authored_call_selection: None,
                    authored_call_binding: None,
                    authored_machine_application: application,
                    requirement_application: Default::default(),
                    exact_coercion_target: Default::default(),
                    receiver: Default::default(),
                    target_symbol: Default::default(),
                    static_machine_parameter: Default::default(),
                    callback_result_relation: Default::default(),
                    target: Default::default(),
                    static_requirement_dispatch: None,
                    machine_arguments: Box::new([]),
                    quotient_operation: None,
                    private_layout_operation: None,
                    installed_interrupt_operation: None,
                    layout_query: None,
                    native_code_layout: None,
                    build_selection: Default::default(),
                    arguments: Default::default(),
                    evidence_arguments: Box::new([]),
                    operational_acknowledgement: Default::default(),
                }));
        (expression, application)
    }

    #[test]
    fn product_inputs_follow_supplying_owners_in_arena_order() {
        use crate::declaration_selection::{
            BuildOperation, ProductDeclarationOperand, ProductDeclarationRequest,
            ProductOperandRole,
        };
        use crate::source_state::expression::BuildSelectionCall;
        use crate::source_state::product_operand::ProductOperandApplication;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
        let first = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("first"));
        let second = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("second"));
        let markers = ["retained", "from_first", "from_second", "wrong_role"]
            .map(|name| symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static(name)));
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let instance =
            program
                .symbols
                .insert_generated_root_from(first, SymbolKind::Machine, "instance");
        let operand = ProductDeclarationOperand {
            path: "subject".into(),
            ..Default::default()
        };
        let request = ProductDeclarationRequest {
            source_span: Default::default(),
            operation: BuildOperation::ServiceAudit,
            operands: Box::new([operand.clone()]),
        };
        let selection = program
            .expression_table
            .insert_build_selection_call(BuildSelectionCall {
                request: BuildSelectionRequest::Declaration(std::sync::Arc::new(request)),
                operation: language_core::build_protocol::SelectionProtocolOperation::Prepare,
            });
        let expression =
            program
                .expression_table
                .insert(ExpressionNode::Call(TableCallExpression {
                    build_selection: selection,
                    ..Default::default()
                }));
        let statements = program
            .statement_table
            .insert_statements([StatementNode::Expression(expression)]);
        let states =
            program
                .tables
                .machine_states
                .insert_many([crate::source_state::state::State {
                    statement_nodes: statements,
                    ..Default::default()
                }]);
        program.push_machine(Machine {
            symbol: first,
            states,
            ..Default::default()
        });
        program.push_machine(Machine {
            symbol: second,
            ..Default::default()
        });

        // The first row survives solely through retention. The two live rows
        // share the first machine's authored request but have different suppliers.
        for (ordinal, supplier, author, role) in [
            (0, first, second, ProductOperandRole::Provider),
            (2, second, instance, ProductOperandRole::BoundarySubject),
            (1, first, instance, ProductOperandRole::BoundarySubject),
            (3, second, instance, ProductOperandRole::Provider),
        ] {
            let supplying_application = program.expression_table.retain_static_machine_application(
                Default::default(),
                Default::default(),
                &[],
            );
            program
                .expression_table
                .static_machine_application_mut(supplying_application)
                .lexical_owner = supplier;
            let handle = program
                .product_operand_applications
                .insert(ProductOperandApplication {
                    owner: author,
                    role: Some(role),
                    operand: operand.clone(),
                    declaration: markers[ordinal],
                    supplying_application,
                    ..Default::default()
                });
            if ordinal == 0 {
                program.retain_dependency_product_application(handle);
            }
        }
        struct Visits {
            owner: SymbolHandle,
            markers: [SymbolHandle; 4],
            rows: Vec<(SymbolHandle, SymbolHandle)>,
        }
        impl Extend<SymbolHandle> for Visits {
            fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, _: T) {}
        }
        impl TypedReferences for Visits {
            fn declaration(&mut self, owner: SymbolHandle) -> bool {
                self.owner = owner;
                true
            }
            fn declaration_description_dependency(&mut self, symbol: SymbolHandle) {
                if self.markers.contains(&symbol) {
                    self.rows.push((self.owner, symbol));
                }
            }
        }
        let mut visits = Visits {
            owner: SymbolHandle::invalid(),
            markers,
            rows: Vec::new(),
        };
        visit_program(&program, &mut visits);
        assert_eq!(
            visits.rows,
            [
                (first, markers[0]),
                (first, markers[1]),
                (second, markers[2])
            ]
        );
    }

    #[test]
    fn repeated_source_context_preparation_keeps_retained_body_rows_shared() {
        let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
        let owner = symbols.insert_root(
            symbols::SymbolKind::Machine,
            symbols::SymbolNameRef::Static("owner"),
        );
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let (expression, application) = occurrence_call(&mut program, owner);
        let statements = program.statement_table.insert_statements([
            StatementNode::Call(crate::source_state::statement::TableCall {
                authored_machine_application: application,
                ..Default::default()
            }),
            StatementNode::Expression(expression),
        ]);
        let states =
            program
                .tables
                .machine_states
                .insert_many([crate::source_state::state::State {
                    statement_nodes: statements,
                    ..Default::default()
                }]);
        program.push_machine(Machine {
            symbol: owner,
            states,
            ..Default::default()
        });
        program.retain_static_argument_contexts().unwrap();
        let retained = program.clone();
        program.retain_static_argument_contexts().unwrap();
        assert_eq!(program, retained);
        assert!(std::ptr::eq(
            program.expression_table.expression(expression),
            retained.expression_table.expression(expression)
        ));
        assert!(std::ptr::eq(
            program.statement_table.statement(statements.start()),
            retained.statement_table.statement(statements.start())
        ));
        assert!(std::ptr::eq(
            program
                .expression_table
                .static_machine_application(application),
            retained
                .expression_table
                .static_machine_application(application)
        ));
    }

    #[test]
    fn named_type_operands_retain_their_application_and_original_scope() {
        let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
        let root = symbols.insert_root(
            symbols::SymbolKind::Root,
            symbols::SymbolNameRef::Static("root"),
        );
        let children = symbols.insert_children(
            root,
            [
                (
                    symbols::SymbolKind::Machine,
                    symbols::SymbolNameRef::Static("owner"),
                ),
                (
                    symbols::SymbolKind::Data,
                    symbols::SymbolNameRef::Static("Ticket"),
                ),
                (
                    symbols::SymbolKind::Local,
                    symbols::SymbolNameRef::Static("value"),
                ),
            ],
        );
        let owner = children.handle_at(0);
        let ticket = children.handle_at(1);
        let value = children.handle_at(2);
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let (expression, _) = occurrence_call(&mut program, owner);
        let arguments = [ticket, value].map(|symbol| StaticMachineArgument {
            symbol,
            path: Box::new([crate::source_state::name::Identifier::generated(
                program.symbols.name(symbol),
            )]),
            ..Default::default()
        });
        let ExpressionNode::Call(call) = program.expression_table.expression_mut(expression) else {
            unreachable!();
        };
        call.machine_arguments = Box::new(arguments.clone());
        // The original occurrence has not been prepared; retain exactly its
        // authored tuple before asking the shared source-context owner.
        let application = program.expression_table.retain_static_machine_application(
            Default::default(),
            Default::default(),
            &arguments,
        );
        let ExpressionNode::Call(call) = program.expression_table.expression_mut(expression) else {
            unreachable!();
        };
        call.authored_machine_application = application;
        program
            .retain_call_static_argument_context(expression, owner)
            .unwrap();
        let call = program.expression_table.call_node(expression).unwrap();
        let retained = StaticArgumentCall::Expression(expression, call);
        let [selected, local] = retained.arguments(&program) else {
            unreachable!();
        };
        assert!(
            program
                .type_reference_table
                .contains_type_reference(selected.type_reference)
        );
        assert_eq!(
            program.type_reference_symbol(selected.type_reference),
            ticket
        );
        assert_eq!(
            program
                .type_reference_table
                .operand_lifetime_owner(selected.type_reference),
            owner
        );
        assert!(
            !local.type_reference.is_valid(),
            "a runtime value is not a type operand"
        );
        assert_eq!(
            call.machine_arguments.as_ref(),
            retained.arguments(&program)
        );
        let prepared = program.clone();
        program
            .retain_call_static_argument_context(expression, owner)
            .unwrap();
        assert_eq!(
            program, prepared,
            "revisiting the same call must reuse its prepared operands"
        );
    }

    #[test]
    fn conformance_census_excludes_removed_same_owner_expression() {
        let mut program = TypedTrees::default();
        let owner = SymbolHandle::from_parts(1, 1);
        let (removed, application) = occurrence_call(&mut program, owner);
        let mut machine = Machine {
            symbol: owner,
            ..Default::default()
        };
        program.push_machine_owned_data(
            &mut machine,
            crate::source_state::machine::OwnedData {
                initial_value: removed,
                ..Default::default()
            },
        );
        machine.owned_data = Default::default();
        program.push_machine(machine);
        assert!(
            program
                .expression_table
                .iter_expressions()
                .any(|(h, _)| h == removed)
        );
        assert!(
            !program
                .live_conformance_occurrence_applications()
                .contains(&application)
        );
    }

    #[test]
    fn conformance_census_keeps_uncalled_retained_body() {
        let mut program = TypedTrees::default();
        let owner = SymbolHandle::from_parts(1, 1);
        let (expression, application) = occurrence_call(&mut program, owner);
        let mut machine = Machine {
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
        assert_eq!(
            program.live_conformance_occurrence_applications(),
            vec![application]
        );
    }

    #[test]
    fn conformance_census_keeps_non_machine_declaration_expression() {
        let mut program = TypedTrees::default();
        let owner = SymbolHandle::from_parts(1, 1);
        let (expression, application) = occurrence_call(&mut program, owner);
        program.push_const_declaration(crate::source_state::constant::ConstDeclaration {
            symbol: owner,
            authored_initializer: expression,
            ..Default::default()
        });
        assert_eq!(
            program.live_conformance_occurrence_applications(),
            vec![application]
        );
    }

    #[test]
    fn cyclic_derived_occurrence_views_do_not_recurse_or_admit() {
        let mut program = TypedTrees::default();
        let a = program.expression_table.retain_static_machine_application(
            SymbolHandle::invalid(),
            Default::default(),
            &[],
        );
        let b = program.expression_table.retain_static_machine_application(
            SymbolHandle::invalid(),
            Default::default(),
            &[],
        );
        for (handle, next) in [(a, b), (b, a)] {
            program
                .expression_table
                .static_machine_application_mut(handle)
                .conformance_selection = Some(Box::new(StaticConformanceSelection {
                operand_ordinal: 0,
                application: Some(Box::new(
                    crate::source_state::ClosedConformanceApplication {
                        callable_application: next,
                        ..Default::default()
                    },
                )),
            }));
        }
        let mut sink = Sink::default();
        visit_static_machine_bindings(&program, &mut sink, a);
        assert!(sink.0.is_empty());
        assert_eq!(
            program
                .expression_table
                .static_machine_applications()
                .count(),
            2
        );
    }
}

#[cfg(test)]
mod declaration_description_tests {
    use super::*;
    use crate::source_state::expression::StaticSymbolApplication;
    use crate::source_state::name::Identifier;
    use crate::source_state::types::TypeReferenceNode;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    #[derive(Default)]
    struct ReferenceEvents {
        declarations: Vec<SymbolHandle>,
        descriptions: Vec<SymbolHandle>,
        types: Vec<TypeReferenceHandle>,
    }

    impl Extend<SymbolHandle> for ReferenceEvents {
        fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
            self.declarations.extend(symbols);
        }
    }

    impl TypedReferences for ReferenceEvents {
        fn declaration_description_dependency(&mut self, symbol: SymbolHandle) {
            self.descriptions.push(symbol);
        }

        fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
            self.types.push(reference);
            true
        }
    }

    #[test]
    fn checked_integer_type_arguments_keep_origins_without_inventing_declarations() {
        let mut symbols = SymbolTableBuilder::default();
        let origin = symbols.insert_root(SymbolKind::Const, SymbolNameRef::Static("LIMIT"));
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        for spelling in ["0", "-7", "0xff"] {
            let reference = program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol: SymbolHandle::invalid(),
                    name: Identifier::generated(spelling),
                });
            program
                .type_reference_table
                .attach_constant_origins(
                    reference,
                    [crate::source_state::types::TypeConstantOrigin {
                        declaration: origin,
                        reference: Default::default(),
                    }],
                )
                .unwrap();
            let mut events = ReferenceEvents::default();
            visit_type_reference(&program, &mut events, reference);
            assert_eq!(events.declarations, [origin], "{spelling}");
            assert_eq!(events.types, [reference]);
        }
        let malformed = SymbolHandle::from_parts(0, 1);
        let stale = SymbolHandle::from_parts(origin.arena_index(), origin.generation() + 1);
        for (symbol, spelling) in [
            (SymbolHandle::invalid(), "MissingType"),
            (malformed, "7"),
            (stale, "7"),
            (origin, "7"),
        ] {
            let reference = program
                .type_reference_table
                .insert(TypeReferenceNode::Named {
                    symbol,
                    name: Identifier::generated(spelling),
                });
            let mut events = ReferenceEvents::default();
            visit_type_reference(&program, &mut events, reference);
            assert_eq!(events.declarations, [symbol]);
        }
    }

    #[test]
    fn a_file_alias_selects_a_declaration_and_keeps_each_required_member() {
        let head = SymbolHandle::from_parts(1, 1);
        let member = SymbolHandle::from_parts(2, 1);
        let absent = SymbolHandle::invalid();
        let observe = |slots: [SymbolHandle; 3]| {
            let mut program = TypedTrees::default();
            let mut names = Default::default();
            let mut symbols = Default::default();
            for (name, symbol) in ["|provider|", "Reading", "total"].into_iter().zip(slots) {
                program
                    .expression_table
                    .push_name_path_member(&mut names, Identifier::generated(name));
                program
                    .expression_table
                    .push_name_path_member_symbol(&mut symbols, symbol);
            }
            let path = TableNamePath::new(names, symbols, head, member);
            let mut events = ReferenceEvents::default();
            visit_name_path(&program, &mut events, &path);
            events.declarations
        };
        assert_eq!(
            observe([absent, head, member]),
            [head, member, head, member]
        );
        assert!(observe([absent, head, absent]).contains(&absent));
        assert!(observe([absent, absent, member]).contains(&absent));
        let stale = SymbolHandle::from_parts(1, 2);
        assert!(observe([stale, head, member]).contains(&stale));
    }

    #[test]
    fn reserved_results_retain_the_owner_without_inventing_a_name_binding() {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            [
                (SymbolKind::State, SymbolNameRef::Static("contract")),
                (SymbolKind::Local, SymbolNameRef::Static("result")),
                (SymbolKind::Field, SymbolNameRef::Static("field")),
            ],
        );
        let owner = declarations.handle_at(0);
        let local = declarations.handle_at(1);
        let field = declarations.handle_at(2);
        let symbols = symbols.finish();
        let collect = |result_owner, head_symbol, symbol, member_symbols: &[SymbolHandle]| {
            let mut program = TypedTrees {
                symbols: symbols.clone(),
                ..Default::default()
            };
            let mut members = Default::default();
            program
                .expression_table
                .push_name_path_member(&mut members, Identifier::generated("result"));
            let mut member_span = Default::default();
            for (index, member) in member_symbols.iter().enumerate() {
                if index != 0 {
                    program
                        .expression_table
                        .push_name_path_member(&mut members, Identifier::generated("field"));
                }
                program
                    .expression_table
                    .push_name_path_member_symbol(&mut member_span, *member);
            }
            let expression = program
                .expression_table
                .insert(ExpressionNode::Name(TableNamePath {
                    reserved_result_of: result_owner,
                    ..TableNamePath::new(members, member_span, head_symbol, symbol)
                }));
            let copy = program.expression_table.insert_copy(expression);
            let mut retained = ReferenceCollector::default();
            visit_expression(&program, &mut retained, copy);
            finish_references(retained).symbols
        };
        let absent = SymbolHandle::invalid();
        let reserved = collect(owner, absent, absent, &[absent]);
        assert!(reserved.contains(&owner));
        assert!(!reserved.contains(&absent));
        let mut authored = TypedTrees {
            symbols: symbols.clone(),
            ..Default::default()
        };
        let expression = authored.expression_table.insert_name_path(
            &crate::source_state::expression::NamePath::unresolved(vec![Identifier::generated(
                "result",
            )])
            .denoting_reserved_result_of(owner),
        );
        let copy = authored.expression_table.insert_copy(expression);
        let mut retained = ReferenceCollector::default();
        visit_expression(&authored, &mut retained, copy);
        assert_eq!(finish_references(retained).symbols, reserved);
        let plain = collect(absent, local, local, &[local]);
        assert!(plain.contains(&local));
        assert!(!plain.contains(&owner));
        assert!(collect(absent, absent, local, &[local]).contains(&absent));
        assert!(collect(absent, local, absent, &[local]).contains(&absent));
        assert!(collect(absent, local, local, &[absent]).contains(&absent));
        let stale = SymbolHandle::from_parts(owner.arena_index(), owner.generation() + 1);
        assert!(!symbols.symbols().nodes().is_valid(stale));
        assert!(collect(stale, absent, absent, &[absent]).contains(&stale));
        let malformed = SymbolHandle::from_parts(0, 1);
        assert_ne!(malformed, absent);
        assert!(collect(malformed, absent, absent, &[absent]).contains(&malformed));
        for present in [local, stale, malformed] {
            assert!(collect(owner, present, absent, &[absent]).contains(&present));
            assert!(collect(owner, absent, present, &[absent]).contains(&present));
            assert!(collect(owner, absent, absent, &[present]).contains(&present));
        }
        assert!(collect(owner, absent, absent, &[absent, field]).contains(&field));
        assert!(collect(owner, absent, absent, &[absent, absent]).contains(&absent));
    }

    #[test]
    fn named_transitions_keep_required_and_present_receiver_coordinates() {
        use crate::source_state::statement::{
            TableNamePath, TableTransition, TransitionTargetNode,
        };

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("invoke")),
                (SymbolKind::Data, SymbolNameRef::Static("Service")),
                (SymbolKind::Parameter, SymbolNameRef::Static("receiver")),
            ],
        );
        let callee = declarations.handle_at(0);
        let head = declarations.handle_at(1);
        let receiver = declarations.handle_at(2);
        let symbols = symbols.finish();
        let stale = SymbolHandle::from_parts(receiver.arena_index(), receiver.generation() + 1);
        assert!(stale.is_valid());
        assert!(!symbols.symbols().nodes().is_valid(stale));
        let collect = |callee, head, receiver| {
            let mut program = TypedTrees {
                symbols: symbols.clone(),
                ..Default::default()
            };
            let target =
                program
                    .statement_table
                    .insert_transition_target(TransitionTargetNode::Named {
                        path: TableNamePath {
                            symbol: callee,
                            head_symbol: head,
                            receiver_symbol: receiver,
                            ..Default::default()
                        },
                        static_machine_parameter: Default::default(),
                        arguments: Default::default(),
                        evidence_arguments: Box::default(),
                        source_span: Default::default(),
                        authored_call_selection: None,
                        operational_acknowledgement: Default::default(),
                    });
            let mut retained = ReferenceCollector::default();
            visit_statement(
                &program,
                &mut retained,
                &StatementNode::Transition(TableTransition {
                    target,
                    ..Default::default()
                }),
            );
            finish_references(retained).symbols
        };
        let absent = SymbolHandle::invalid();
        let without_receiver = collect(callee, head, absent);
        assert!(without_receiver.contains(&callee) && without_receiver.contains(&head));
        assert!(!without_receiver.contains(&absent));
        assert!(collect(callee, head, receiver).contains(&receiver));
        assert!(collect(callee, head, stale).contains(&stale));
        let malformed = SymbolHandle::from_parts(0, 1);
        assert_ne!(malformed, absent);
        assert!(collect(callee, head, malformed).contains(&malformed));
        assert!(collect(absent, head, absent).contains(&absent));
        assert!(collect(callee, absent, absent).contains(&absent));
    }

    #[test]
    fn applied_description_retains_real_dependencies_without_executable_or_invalid_roots() {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("select")),
                (SymbolKind::Data, SymbolNameRef::Static("Word")),
            ],
        );
        let declaration = children.handle_at(0);
        let word = children.handle_at(1);
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let word_type = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: word,
                name: Identifier::generated("Word"),
            });
        let selection = program
            .expression_table
            .insert_static_member(StaticMachineArgument {
                symbol: declaration,
                application: Some(Box::new(StaticSymbolApplication {
                    member: Default::default(),
                    lifetime_arguments: Box::default(),
                    arguments: Box::new([
                        StaticMachineArgument {
                            const_literal: Some(numeric_literals::IntegerLiteral::from_value(7)),
                            ..Default::default()
                        },
                        StaticMachineArgument {
                            type_reference: word_type,
                            ..Default::default()
                        },
                    ]),
                })),
                ..Default::default()
            });
        let expression = program
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                static_application: selection,
                ..TableNamePath::new(
                    Default::default(),
                    Default::default(),
                    declaration,
                    declaration,
                )
            }));
        let mut events = ReferenceEvents::default();
        visit_expression(&program, &mut events, expression);
        assert_eq!(events.descriptions, [declaration]);
        assert!(events.declarations.contains(&word));
        assert!(!events.declarations.contains(&SymbolHandle::invalid()));
        assert!(events.types.contains(&word_type));
        let malformed = SymbolHandle::from_parts(0, 1);
        let mut malformed_events = ReferenceEvents::default();
        visit_described_argument(
            &program,
            &mut malformed_events,
            &StaticMachineArgument {
                symbol: malformed,
                type_reference: word_type,
                ..Default::default()
            },
        );
        assert_eq!(malformed_events.descriptions, [malformed]);
        assert_eq!(malformed_events.declarations, [word]);

        let mut collector = ReferenceCollector::default();
        visit_expression(&program, &mut collector, expression);
        let references = finish_references(collector);
        assert!(references.descriptor_symbols.contains(&declaration));
        assert!(references.symbols.contains(&word));
        assert!(references.type_references.contains(&word_type));
        assert!(
            references.callable_uses.is_empty(),
            "describing a declaration does not invoke it"
        );
        assert!(
            !references
                .descriptor_symbols
                .contains(&SymbolHandle::invalid())
        );
        assert!(!references.symbols.contains(&SymbolHandle::invalid()));
    }
}

#[cfg(test)]
mod designated_type_argument_tests {
    use super::*;

    #[test]
    fn designated_types_keep_their_owner_and_nested_evaluation_reference() {
        let mut program = TypedTrees::default();
        let owner = SymbolHandle::from_parts(11, 1);
        let other = SymbolHandle::from_parts(12, 1);
        let computed = program
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(Default::default()));
        let borrowed = program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: computed,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });
        program.retain_designated_static_type_argument(owner, borrowed, Default::default());
        let selected = DeclarationSelection::from_symbols([owner]);
        let references = collect_selected_program_references(&program, &selected);
        assert!(references.type_references.contains(&borrowed));
        assert!(references.type_references.contains(&computed));
        let occurrences = collect_selected_program_type_occurrences(&program, &selected);
        assert!(occurrences.contains(&TypeOccurrence {
            lexical_owner: owner,
            reference: computed
        }));
        let excluded = DeclarationSelection::from_symbols([other]);
        assert!(
            collect_selected_program_references(&program, &excluded)
                .type_references
                .is_empty()
        );
        assert!(collect_selected_program_type_occurrences(&program, &excluded).is_empty());
    }
}

#[cfg(test)]
mod cast_dependency_tests {
    use super::*;

    #[derive(Default)]
    struct Symbols(Vec<SymbolHandle>);
    impl Extend<SymbolHandle> for Symbols {
        fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
            self.0.extend(symbols);
        }
    }
    impl TypedReferences for Symbols {
        fn type_reference(&mut self, _: TypeReferenceHandle) -> bool {
            // This control isolates the cast's nominal entry. The carrier
            // has its separate, unchanged type-dependency traversal.
            false
        }
    }

    #[test]
    fn absent_cast_domains_are_not_dependencies_but_malformed_nominal_inputs_remain_owed() {
        use crate::source_state::expression::TableCastExpression;
        let mut builder = crate::source_symbols::SymbolTableBuilder::default();
        let root = builder.insert_root(
            symbols::SymbolKind::Root,
            symbols::SymbolNameRef::Static("root"),
        );
        let roots = builder.insert_children(
            root,
            crate::source_symbols::builtin_type_symbols()
                .into_iter()
                .chain([(
                    symbols::SymbolKind::Domain,
                    symbols::SymbolNameRef::Static("Tagged"),
                )]),
        );
        let scalar = roots.handle_at(symbols::BuiltinTypeAtom::U64.ordinal() as u32);
        let nominal = roots.handle_at(symbols::BuiltinTypeAtom::ALL.len() as u32);
        let mut program = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let value = program.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(1),
        ));
        let carrier = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: scalar,
                name: crate::source_state::name::Identifier::generated("u64"),
            });
        let mut cast = TableCastExpression {
            value,
            target_type: carrier,
            operand_type: Default::default(),
            recast_storage_type: Default::default(),
            result_type: carrier,
            target_label: Default::default(),
            domain: numerics::arithmetic::ArithmeticDomain::Wrapping,
            semantic_domain: Default::default(),
            semantic_domain_arguments: Default::default(),
            semantic_domain_symbol: SymbolHandle::invalid(),
            semantic_domain_id: semantic_vocabulary::SemanticDomainId::NULL,
            form: language_core::cast_form::CastForm::Value,
        };
        let expression = program.expression_table.insert(ExpressionNode::Cast(cast));
        let observed = |program: &TypedTrees| {
            let mut symbols = Symbols::default();
            visit_expression(program, &mut symbols, expression);
            symbols.0
        };
        assert!(observed(&program).is_empty());
        cast.domain = numerics::arithmetic::ArithmeticDomain::Exact;
        *program.expression_table.expression_mut(expression) = ExpressionNode::Cast(cast);
        assert!(observed(&program).is_empty());
        for symbol in [nominal, SymbolHandle::from_parts(0, 1)] {
            cast.semantic_domain_symbol = symbol;
            *program.expression_table.expression_mut(expression) = ExpressionNode::Cast(cast);
            assert_eq!(observed(&program), vec![symbol]);
        }
        cast.semantic_domain_symbol = SymbolHandle::invalid();
        cast.semantic_domain_arguments = program
            .type_reference_table
            .insert_type_reference_handles([carrier]);
        *program.expression_table.expression_mut(expression) = ExpressionNode::Cast(cast);
        assert_eq!(observed(&program), vec![SymbolHandle::invalid()]);
    }
}

#[cfg(test)]
mod formation_owner_tests {
    use super::*;
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_state::name::Identifier;
    use crate::source_state::trait_definition::{
        AppliedTraitScope, TraitApplicationArguments, TraitDefinition,
    };
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};

    #[test]
    fn a_trait_scope_retains_its_supplier_without_selecting_its_code() {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = builder.insert_children(
            root,
            crate::source_symbols::builtin_type_symbols()
                .into_iter()
                .chain([
                    (SymbolKind::Trait, SymbolNameRef::Static("Service")),
                    (SymbolKind::Machine, SymbolNameRef::Static("build")),
                ]),
        );
        let service = declarations.handle_at(u32::try_from(symbols::BUILTIN_TYPE_COUNT).unwrap());
        let supplier =
            declarations.handle_at(u32::try_from(symbols::BUILTIN_TYPE_COUNT + 1).unwrap());
        let parameter = builder
            .insert_children(
                service,
                [(SymbolKind::TypeParameter, SymbolNameRef::Static("T"))],
            )
            .handle_at(0);
        let mut program = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let parameters = program.data_type_parameters.insert_many([TypeParameter {
            symbol: parameter,
            name: Identifier::generated("T"),
            kind: TypeParameterKind::Type,
            ..Default::default()
        }]);
        program.push_trait_definition(TraitDefinition {
            symbol: service,
            name: Identifier::generated("Service"),
            type_parameters: parameters,
            ..Default::default()
        });
        let actual = program
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::U64)
            .unwrap();
        let argument = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: actual,
                name: Identifier::generated("u64"),
            });
        let environment = AppliedTraitScope::new(
            &program,
            program.trait_definition_by_symbol(service).unwrap(),
            TraitApplicationArguments {
                lexical_owner: supplier,
                enclosing_data_applications: &[],
                arguments: &[argument],
                lifetimes: &[],
            },
        )
        .unwrap()
        .environment();
        let scope = environment.retain(&mut program).unwrap();
        #[derive(Default)]
        struct Seen {
            origins: Vec<SymbolHandle>,
            dependencies: Vec<SymbolHandle>,
        }
        impl Extend<SymbolHandle> for Seen {
            fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
                self.dependencies.extend(symbols);
            }
        }
        impl TypedReferences for Seen {
            fn formation_owner(&mut self, owner: SymbolHandle) {
                self.origins.push(owner);
            }
            fn declaration_description_dependency(&mut self, symbol: SymbolHandle) {
                self.dependencies.push(symbol);
            }
        }
        let mut seen = Seen::default();
        scope.visit_references(&program, &mut seen);
        assert_eq!(seen.origins, vec![supplier]);
        assert!(!seen.dependencies.contains(&supplier));
        for required in [service, parameter, actual] {
            assert!(
                seen.dependencies.contains(&required),
                "missing {required:?}"
            );
        }
    }
}

#[cfg(test)]
mod content_projection_dependencies {
    use super::*;

    #[test]
    fn a_retained_domain_reaches_its_publisher_after_a_checked_extension() {
        use crate::source_state::domain::DomainDefinition;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut builder = crate::source_symbols::SymbolTableBuilder::default();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let names = builder.insert_children(
            root,
            [
                (SymbolKind::Domain, SymbolNameRef::Static("Owned")),
                (SymbolKind::Machine, SymbolNameRef::Static("measure")),
                (SymbolKind::Machine, SymbolNameRef::Static("other")),
            ],
        );
        let (domain, projection, other) =
            (names.handle_at(0), names.handle_at(1), names.handle_at(2));
        let mut program = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        program.push_domain_definition(DomainDefinition {
            symbol: domain,
            ..Default::default()
        });
        program
            .extend_retained_domain_projections(domain, &[projection])
            .unwrap();
        program
            .extend_retained_domain_projections(domain, &[projection])
            .unwrap();
        assert!(
            program
                .extend_retained_domain_projections(domain, &[other])
                .is_err()
        );
        let reads = |selected| {
            collect_selected_program_references(
                &program,
                &DeclarationSelection::from_symbols([selected]),
            )
        };
        assert!(reads(domain).symbols.contains(&projection));
        assert!(!reads(other).symbols.contains(&projection));
    }
}
