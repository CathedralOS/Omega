//! Static result types of expressions used by locals and record patterns.

use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
use crate::expressions::call_results::declared_call_return;
use crate::expressions::statement::LocalTypes;
use crate::lowerer::Lowerer;
use crate::patterns::data_patterns::{self, NoRecord, Record};
use crate::source_resolved as resolved;
use crate::source_resolved::types::TypeReference;
use crate::source_state as typed;
use crate::types::type_reference::lower_declared_operand;
use diagnostics::Diagnostic;

use resolved::expression::{ExpressionHandle, ExpressionNode};

/// Infer expression types from the same declarations, bindings and applied
/// call signatures used to type a state initializer.
pub(crate) struct ExpressionTypes<'program, 'target> {
    pub(crate) source_trees: &'program resolved::SymbolResolvedTrees,
    pub(crate) expressions: &'program resolved::expression::ExpressionTable,
    pub(crate) typed_trees: &'target mut typed::TypedTrees,
    pub(crate) source_owner: symbols::SymbolHandle,
    pub(crate) type_reference_exposure: Option<AuthoredDeclarationSelectionExposure>,
    pub(crate) locals: Option<&'target LocalTypes>,
}

impl<'program, 'target> ExpressionTypes<'program, 'target> {
    pub(crate) fn in_state(lowerer: &'target mut Lowerer<'program>) -> Self {
        Self {
            source_trees: lowerer.source_trees,
            expressions: &lowerer.source_trees.tables.bodies.expressions,
            typed_trees: &mut lowerer.typed_trees,
            source_owner: lowerer.source_owner,
            type_reference_exposure: lowerer.type_reference_exposure,
            locals: Some(&lowerer.local_types),
        }
    }
    pub(crate) fn lower_type(
        &mut self,
        owner: symbols::SymbolHandle,
        ty: &TypeReference,
    ) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
        lower_declared_operand(
            self.source_trees,
            self.typed_trees,
            owner,
            self.type_reference_exposure,
            ty,
            None,
        )
    }

    pub(crate) fn record(
        &mut self,
        subject: ExpressionHandle,
    ) -> Result<Result<Record<'program>, NoRecord<'program>>, Diagnostic> {
        if !self.expressions.expression_is_valid(subject) {
            return Ok(Err(NoRecord::UnknownType));
        }
        let declared = data_patterns::subject_record(self.source_trees, self.expressions, subject);
        if matches!(declared, Ok(_) | Err(NoRecord::Sum(_))) {
            return Ok(declared);
        }
        let ty = self.infer(subject)?;
        let table = &self.typed_trees.type_reference_table;
        let definition = ty
            .and_then(|ty| table.type_head_symbol(table.peeled_type_reference(ty)))
            .filter(|head| {
                head.is_valid()
                    && self.source_trees.symbols.get(*head).kind == symbols::SymbolKind::Data
            })
            .and_then(|head| self.source_trees.data_definition_by_symbol(head));
        Ok(match definition {
            Some(definition) => data_patterns::defined_record(self.source_trees, definition),
            None => declared,
        })
    }

    pub(crate) fn infer(
        &mut self,
        initial_value: ExpressionHandle,
    ) -> Result<Option<typed::types::TypeReferenceHandle>, Diagnostic> {
        let expressions = self.expressions;
        match expressions.expression(initial_value) {
            ExpressionNode::SavedSubject(saved)
                if !saved.pattern_head.is_valid()
                    && saved.component == language_core::PatternComponent::Fields =>
            {
                self.infer(expressions.match_subject(saved.capture).subject)
            }
            ExpressionNode::Borrow(borrow) => {
                let (target, access) = (borrow.target, borrow.access);
                let Some(referee) = self.infer(target)? else {
                    return Ok(None);
                };
                Ok(Some(self.typed_trees.type_reference_table.insert(
                    typed::types::TypeReferenceNode::Reference {
                        referee,
                        access,
                        lifetime: None,
                    },
                )))
            }
            ExpressionNode::Member(member) => {
                if member.position.is_none() {
                    let (selection, _) =
                        crate::expressions::expression::table::member_binding::selected_member(
                            Some(self.source_trees),
                            expressions,
                            member,
                        )?;
                    if selection
                        == typed::expression::MemberSelection::CollectionMeasure(
                            typed::expression::CollectionMeasure::Length,
                        )
                    {
                        return self.builtin_primitive_type(symbols::BuiltinTypeAtom::U64, "u64");
                    }
                }
                self.declared_projection_type(initial_value)
            }
            ExpressionNode::StructLiteral(literal) => {
                let reference = if literal.application_type.is_valid() {
                    let declared = self
                        .source_trees
                        .child_type_reference(literal.application_type);
                    self.lower_type(self.source_owner, declared)?
                } else if literal.type_symbol.is_valid() {
                    self.lower_type(
                        self.source_owner,
                        &TypeReference::Named {
                            symbol: literal.type_symbol,
                            name: literal.type_name.clone(),
                            supplied_operand_owner: Default::default(),
                        },
                    )?
                } else {
                    return Ok(None);
                };
                Ok(Some(reference))
            }
            ExpressionNode::Call(call)
                if language_core::data_layout_queries::is_data_layout_query_spelling(
                    call.target.as_str(),
                    call.target_symbol.is_valid(),
                    call.receiver.is_valid(),
                ) =>
            {
                self.builtin_primitive_type(symbols::BuiltinTypeAtom::U64, "u64")
            }
            ExpressionNode::Call(call) => {
                let target_symbol = if call.target_symbol.is_valid() {
                    call.target_symbol
                } else {
                    crate::expressions::expression::declared_receiver_method_target(
                        self.source_trees,
                        expressions,
                        call.receiver,
                        &call.target,
                    )
                };
                let mut machine_substitutions = Vec::new();
                let declared_return = declared_call_return(self.source_trees, target_symbol)
                    .map(|returned| (target_symbol, returned))
                    .or_else(|| self.static_conformance_requirement_return(call))
                    .or_else(|| {
                        if !target_symbol.is_valid()
                            || self.source_trees.symbols.get(target_symbol).kind
                                != symbols::SymbolKind::TypeParameter
                        {
                            return None;
                        }
                        let parent = self.source_trees.symbols.get(target_symbol).parent;
                        let mut lookup_in_machine = |machine: &'program resolved::machine::Machine| {
                            self.source_trees
                                .machine_type_parameters(machine)
                                .iter()
                                .find_map(|parameter| match &parameter.kind {
                                    resolved::data::TypeParameterKind::Machine { contract }
                                        if parameter.symbol == target_symbol =>
                                    {
                                        let contract = self
                                            .source_trees
                                            .machine_parameter_contract_view(contract)?
                                            .signature();
                                        machine_substitutions.extend(
                                            self.source_trees
                                                .data_type_parameters(contract.type_parameters)
                                                .iter()
                                                .filter(|parameter| {
                                                    matches!(
                                                        parameter.kind,
                                                        resolved::data::TypeParameterKind::Machine { .. }
                                                    )
                                                })
                                                .zip(call.machine_arguments.iter())
                                                .filter_map(|(parameter, argument)| {
                                                    argument.path.last().map(|name| {
                                                        (
                                                            parameter.symbol,
                                                            argument.symbol,
                                                            crate::lowerer::name::lower_name(name),
                                                        )
                                                    })
                                                }),
                                        );
                                        contract
                                            .return_type
                                            .as_ref()
                                            .map(|returned| (contract.symbol, returned))
                                    }
                                    _ => None,
                                })
                        };
                        self.source_trees
                            .machines
                            .by_symbol(parent)
                            .and_then(&mut lookup_in_machine)
                            .or_else(|| {
                                self.source_trees
                                    .roots
                                    .machines
                                    .iter()
                                    .find_map(lookup_in_machine)
                            })
                    });
                let Some((declaration, declared_return)) = declared_return else {
                    return Ok(None);
                };
                // The call supplies its operands here. Its declared return type can
                // name lifetimes bound only in the callee's signature.
                let declared_return = self.lower_type(declaration, declared_return)?;
                if !machine_substitutions.is_empty() {
                    let machine_substitutions = machine_substitutions
                        .into_iter()
                        .map(|(parameter, symbol, name)| {
                            let reference = self
                                .typed_trees
                                .type_reference_table
                                .insert(typed::types::TypeReferenceNode::Named { symbol, name });
                            (parameter, reference)
                        })
                        .collect::<Vec<_>>();
                    substitute_call_type_arguments(
                        self.typed_trees,
                        declared_return,
                        &machine_substitutions,
                        declaration,
                        self.locals.map_or(self.source_owner, |locals| locals.owner),
                    )?;
                }
                self.instantiate_declared_call_result(call, declaration, declared_return)?;
                Ok(Some(declared_return))
            }
            ExpressionNode::Name(path) => self.binding_type(path),
            ExpressionNode::Indexed(_) => self.declared_projection_type(initial_value),
            // A captured Boolean result has the same type as an authored
            // local. Membership and negation need no operand-type guess;
            // lowering still checks the selected case/domain and operands.
            ExpressionNode::Boolean(_) | ExpressionNode::Membership(_) => {
                self.builtin_primitive_type(symbols::BuiltinTypeAtom::Bool, "bool")
            }
            ExpressionNode::Unary(unary)
                if unary.operator == resolved::expression::UnaryOperator::LogicalNot =>
            {
                self.builtin_primitive_type(symbols::BuiltinTypeAtom::Bool, "bool")
            }
            ExpressionNode::Binary(binary) if binary.operator.result_is_boolean() => {
                self.builtin_primitive_type(symbols::BuiltinTypeAtom::Bool, "bool")
            }
            _ => Ok(None),
        }
    }

    fn declared_projection_type(
        &mut self,
        place: ExpressionHandle,
    ) -> Result<Option<typed::types::TypeReferenceHandle>, Diagnostic> {
        const INLINE_STEP_CAPACITY: usize = 4;
        let expressions = self.expressions;
        if let ExpressionNode::Name(path) = expressions.expression(place) {
            return self.binding_type(path);
        }
        let mut inline_steps: [Option<&ExpressionNode>; INLINE_STEP_CAPACITY] = [None; 4];
        let mut inline_count = 0usize;
        let mut overflow_steps = Vec::new();
        let mut root = place;
        loop {
            let node = expressions.expression(root);
            match node {
                ExpressionNode::Indexed(indexed) => {
                    if matches!(
                        expressions.expression(indexed.index),
                        ExpressionNode::Range(_)
                    ) {
                        return Ok(None);
                    }
                    if inline_count < INLINE_STEP_CAPACITY {
                        inline_steps[inline_count] = Some(node);
                        inline_count += 1;
                    } else {
                        overflow_steps.push(node);
                    }
                    root = indexed.collection;
                }
                ExpressionNode::Member(member) => {
                    if inline_count < INLINE_STEP_CAPACITY {
                        inline_steps[inline_count] = Some(node);
                        inline_count += 1;
                    } else {
                        overflow_steps.push(node);
                    }
                    root = member.receiver;
                }
                ExpressionNode::Borrow(borrow) => root = borrow.target,
                _ => break,
            }
        }
        let root_type = match expressions.expression(root) {
            ExpressionNode::Name(path) => self.binding_type(path)?,
            _ => self.infer(root)?,
        };
        let Some(root_type) = root_type else {
            return Ok(None);
        };
        if inline_count == 0 {
            return Ok(Some(root_type));
        }
        typed_trees::data_applications::prepare(self.typed_trees, root_type).map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::TypingRefusalKind::DataApplicationInvalid)
        })?;
        let mut current = root_type;
        let step_iter = overflow_steps.into_iter().rev().chain(
            inline_steps[..inline_count]
                .iter()
                .rev()
                .filter_map(|step| *step),
        );
        for step in step_iter {
            let projected = match step {
                ExpressionNode::Indexed(_) => {
                    crate::types::typing_queries::collection_element_type(self.typed_trees, current)
                        .ok()
                }
                ExpressionNode::Member(member) => {
                    crate::types::typing_queries::declared_projection_field(
                        self.typed_trees,
                        current,
                        member.member.as_str(),
                        member.member_symbol,
                    )
                    .ok()
                    .filter(|_| member.case_variant.is_none())
                    .and_then(|field| {
                        let symbol = field.symbol;
                        crate::types::typing_queries::collection_field_type(
                            self.typed_trees,
                            current,
                            symbol,
                        )
                        .ok()
                    })
                }
                _ => {
                    unreachable!("the projection walk retains only indexed and member expressions")
                }
            };
            let Some(projected) = projected else {
                // Applied field views are prepared after declaration
                // lowering. Keep this initializer for ordinary capture
                // inference and judgment once its declaration is read.
                return Ok(None);
            };
            current = projected;
        }
        Ok(Some(current))
    }

    /// The field selected on a receiver whose exact type required instantiation.
    pub(crate) fn projection_field(
        &mut self,
        member: &resolved::expression::TableMemberExpression,
    ) -> Result<Option<symbols::SymbolHandle>, Diagnostic> {
        let Ok(record) = self.record(member.receiver)? else {
            return Ok(None);
        };
        let mut fields = record
            .fields
            .into_iter()
            .filter(|field| field.name.as_str() == member.member.as_str());
        let field = fields.next().map(|field| field.symbol);
        Ok(field.filter(|_| fields.next().is_none()))
    }

    fn binding_type(
        &mut self,
        path: &resolved::expression::TableNamePath,
    ) -> Result<Option<typed::types::TypeReferenceHandle>, Diagnostic> {
        let expressions = self.expressions;
        if expressions.name_path_members(path.members).len() != 1 {
            return Ok(None);
        }
        let binders = [path.symbol, path.head_symbol];
        if let Some(reference) = binders
            .into_iter()
            .find_map(|symbol| self.locals.and_then(|types| types.get(symbol)))
        {
            Ok(Some(reference))
        } else {
            // A parameter supplies its declared type before statement lowering
            // publishes any locals. An unavailable local cannot borrow a
            // same-spelled parameter's type.
            let Some(declared) = binders.into_iter().find_map(|symbol| {
                (symbol.is_valid()
                    && self.source_trees.symbols.get(symbol).kind == symbols::SymbolKind::Parameter)
                    .then(|| {
                        crate::expressions::expression::table::member_binding::declared_symbol_type(
                            self.source_trees,
                            symbol,
                        )
                    })
                    .flatten()
            }) else {
                return Ok(None);
            };
            self.lower_type(self.source_owner, declared).map(Some)
        }
    }

    fn static_conformance_requirement_return(
        &self,
        call: &resolved::expression::TableCallExpression,
    ) -> Option<(symbols::SymbolHandle, &'program TypeReference)> {
        if !call.receiver.is_valid() {
            return None;
        }
        let ExpressionNode::Name(receiver) = self.expressions.expression(call.receiver) else {
            return None;
        };
        if !receiver.symbol.is_valid()
            || self.source_trees.symbols.get(receiver.symbol).kind
                != symbols::SymbolKind::ConformanceParameter
        {
            return None;
        }
        let state_symbol = self.locals.map_or(self.source_owner, |locals| locals.owner);
        if !state_symbol.is_valid() {
            return None;
        }
        let state_declaration = self.source_trees.symbols.get(state_symbol);
        if state_declaration.kind != symbols::SymbolKind::State {
            return None;
        }
        let owner = self
            .source_trees
            .machines
            .by_symbol(state_declaration.parent)
            .filter(|machine| {
                self.source_trees
                    .machine_state_handles(machine.states)
                    .iter()
                    .any(|handle| self.source_trees.machine_state(*handle).symbol == state_symbol)
            })
            .or_else(|| {
                self.source_trees.roots.machines.iter().find(|machine| {
                    self.source_trees
                        .machine_state_handles(machine.states)
                        .iter()
                        .any(|handle| {
                            self.source_trees.machine_state(*handle).symbol == state_symbol
                        })
                })
            })?;
        if owner.conformance_bounds.is_empty() {
            return None;
        }
        let mut bounds = owner
            .conformance_bounds
            .iter()
            .filter(|bound| bound.binder == receiver.symbol);
        let bound = bounds.next()?;
        if bounds.next().is_some() {
            return None;
        }
        let trait_definition = self
            .source_trees
            .roots
            .trait_definition(bound.trait_symbol)?;
        let mut matched = None;
        let root_requires = self
            .source_trees
            .trait_requirements(trait_definition.requires);
        if root_requires.is_empty() {
            for requirement in self
                .source_trees
                .trait_machine_signatures(trait_definition.machines)
                .iter()
                .filter(|requirement| requirement.name.as_str() == call.target.as_str())
            {
                if matched.replace(requirement).is_some() {
                    return None;
                }
            }
        } else {
            let mut pending = vec![trait_definition];
            let mut visited = Vec::new();
            while let Some(definition) = pending.pop() {
                if visited.contains(&definition.symbol) {
                    continue;
                }
                visited.push(definition.symbol);
                for requirement in self
                    .source_trees
                    .trait_machine_signatures(definition.machines)
                    .iter()
                    .filter(|requirement| requirement.name.as_str() == call.target.as_str())
                {
                    if matched.replace(requirement).is_some() {
                        return None;
                    }
                }
                pending.extend(
                    self.source_trees
                        .trait_requirements(definition.requires)
                        .iter()
                        .filter_map(|required| {
                            self.source_trees.roots.trait_definition(required.symbol)
                        }),
                );
            }
        }
        let requirement = matched?;
        requirement
            .return_type
            .as_ref()
            .map(|returned| (requirement.symbol, returned))
    }

    fn instantiate_declared_call_result(
        &mut self,
        call: &resolved::expression::TableCallExpression,
        target: symbols::SymbolHandle,
        result: typed::types::TypeReferenceHandle,
    ) -> Result<(), Diagnostic> {
        use crate::expressions::call_results::{
            declared_call_parameters, declared_call_type_parameters,
        };
        let parameters = declared_call_type_parameters(self.source_trees, target);
        if parameters.is_empty() {
            return Ok(());
        }
        let type_parameters: Vec<_> = parameters
            .iter()
            .filter(|parameter| matches!(parameter.kind, resolved::data::TypeParameterKind::Type))
            .map(|parameter| parameter.symbol)
            .collect();
        if type_parameters.is_empty() {
            return Ok(());
        }
        let mut substitutions = Vec::with_capacity(type_parameters.len());
        for (parameter, argument) in parameters.iter().zip(call.machine_arguments.iter()) {
            if !matches!(parameter.kind, resolved::data::TypeParameterKind::Type) {
                continue;
            }
            let selected = crate::expressions::expression::lower_static_machine_argument(
                Some(self.source_trees),
                self.typed_trees,
                self.type_reference_exposure,
                argument,
            )?;
            let concrete = self
                .typed_trees
                .static_operand_type_reference(&selected)
                .map_err(|reason| {
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                })?;
            substitutions.push((parameter.symbol, concrete));
        }
        if substitutions.len() < type_parameters.len() {
            let formal_parameters = declared_call_parameters(self.source_trees, target);
            let arguments = self.expressions.expression_handles(call.arguments);
            for (formal, &argument) in formal_parameters.iter().zip(arguments) {
                if substitutions.len() >= type_parameters.len() {
                    break;
                }
                let Some(concrete) = self.infer(argument)? else {
                    continue;
                };
                let formal = self.lower_type(target, &formal.type_reference)?;
                infer_declared_type_arguments(
                    &self.typed_trees.type_reference_table,
                    formal,
                    concrete,
                    &type_parameters,
                    &mut substitutions,
                );
            }
        }
        if substitutions.is_empty() {
            return Ok(());
        }
        substitute_call_type_arguments(
            self.typed_trees,
            result,
            &substitutions,
            target,
            self.locals.map_or(self.source_owner, |locals| locals.owner),
        )
    }

    fn builtin_primitive_type(
        &mut self,
        atom: symbols::BuiltinTypeAtom,
        spelling: &'static str,
    ) -> Result<Option<typed::types::TypeReferenceHandle>, Diagnostic> {
        let Some(symbol) = self.source_trees.symbols.builtin_atom_symbol(atom) else {
            return Ok(None);
        };
        Ok(Some(self.typed_trees.type_reference_table.insert(
            typed::types::TypeReferenceNode::Named {
                symbol,
                name: typed::name::Identifier::generated_static(spelling),
            },
        )))
    }
}

fn infer_declared_type_arguments(
    table: &typed::types::TypeReferenceTable,
    formal: typed::types::TypeReferenceHandle,
    concrete: typed::types::TypeReferenceHandle,
    parameters: &[symbols::SymbolHandle],
    substitutions: &mut Vec<(symbols::SymbolHandle, typed::types::TypeReferenceHandle)>,
) {
    use typed::types::TypeReferenceNode as Node;
    match (table.type_reference(formal), table.type_reference(concrete)) {
        (Node::Named { symbol, .. }, _) if parameters.contains(symbol) => {
            if !substitutions
                .iter()
                .any(|(parameter, _)| parameter == symbol)
            {
                substitutions.push((*symbol, concrete));
            }
        }
        (Node::Constrained { base_type, .. }, _) => {
            infer_declared_type_arguments(table, *base_type, concrete, parameters, substitutions)
        }
        (_, Node::Constrained { base_type, .. }) => {
            infer_declared_type_arguments(table, formal, *base_type, parameters, substitutions)
        }
        (
            Node::Reference {
                referee: formal, ..
            },
            Node::Reference {
                referee: concrete, ..
            },
        )
        | (
            Node::Slice {
                element_type: formal,
            },
            Node::Slice {
                element_type: concrete,
            },
        )
        | (
            Node::FixedArray {
                element_type: formal,
                ..
            },
            Node::FixedArray {
                element_type: concrete,
                ..
            },
        ) => infer_declared_type_arguments(table, *formal, *concrete, parameters, substitutions),
        (
            Node::Generic {
                base_symbol: formal_symbol,
                arguments: formal,
                ..
            },
            Node::Generic {
                base_symbol: concrete_symbol,
                arguments: concrete,
                ..
            },
        ) if formal_symbol == concrete_symbol => {
            for (formal, concrete) in table
                .type_reference_handles(*formal)
                .iter()
                .zip(table.type_reference_handles(*concrete))
            {
                infer_declared_type_arguments(table, *formal, *concrete, parameters, substitutions);
            }
        }
        _ => {}
    }
}

fn substitute_call_type_arguments(
    program: &mut typed::TypedTrees,
    reference: typed::types::TypeReferenceHandle,
    substitutions: &[(symbols::SymbolHandle, typed::types::TypeReferenceHandle)],
    declaration: symbols::SymbolHandle,
    supplier: symbols::SymbolHandle,
) -> Result<(), Diagnostic> {
    // Apply the whole declared type once, including callable contracts
    // and alias obligations, without mutating shared child rows.
    let applied = program
        .apply_callable_type_in_scope(reference, substitutions, &[], declaration, supplier, &[])
        .map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
        })?;
    program
        .type_reference_table
        .substitute_applied_from(reference, applied)
        .map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
        })
}
