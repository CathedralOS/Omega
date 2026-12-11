//! Resolve a fixed array's extent in its supplying scope and retain its exact SSA owner.

use super::{foreign, reject_unpositioned};
use crate::read::{ConstBinding, Program};
use crate::source_state::types::{FixedArrayLength, TypeReferenceHandle};
use semantic_vocabulary::{IntegerSign, IntegerType, MachineId};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;
use terminal_psi::ArrayExtent;

fn extent_carrier(integer: IntegerType) -> bool {
    !integer.is_address()
        && integer.sign() == IntegerSign::Unsigned
        && integer.bits().is_some_and(|bits| bits <= 64)
}

impl Program<'_> {
    /// Form a symbolic length using only the declaration's static value inputs.
    /// Each closed use evaluates the expression at its actual arguments.
    pub(in crate::read) fn template_array_extent(
        &mut self,
        machine: MachineId,
        declaration: SymbolHandle,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
        reference: TypeReferenceHandle,
        argument: TypeReferenceHandle,
    ) -> Checked<()> {
        use crate::source_state::types::TypeReferenceNode;
        let TypeReferenceNode::ConstExpression(expression) =
            self.typed.type_reference_table.type_reference(argument)
        else {
            return Err(foreign(
                machine,
                "array length without a constant expression",
            ));
        };
        let length = self.template_scalar_expression_type(
            machine,
            declaration,
            parameters,
            *expression,
            None,
        )?;
        let Some(semantic_vocabulary::ScalarType::Integer(integer)) = length.scalar() else {
            return Err(crate::reject(
                machine,
                crate::SourceOrigin::of(self.typed.expression_table.source_span(*expression)),
                "a fixed array length must be an integer",
            ));
        };
        if length.qualification() != crate::body::Qualification::NONE {
            return Err(crate::reject(
                machine,
                crate::SourceOrigin::of(self.typed.expression_table.source_span(*expression)),
                "a fixed array length must be an unqualified integer",
            ));
        }
        if !extent_carrier(integer) {
            return Err(crate::reject(
                machine,
                crate::SourceOrigin::of(self.typed.expression_table.source_span(*expression)),
                "array length needs an unsigned integer of at most 64 bits",
            ));
        }
        // A data predicate reads its own open record after checking the fields.
        // Reuse one static input for every occurrence of the same array type,
        // just as the signature of a generic machine does.
        if let Some(next) = self.open_equation_inputs {
            let identity = self.typed.normalized_type_identity_text(reference);
            if !self
                .open_extents
                .iter()
                .any(|extent| extent.identity == identity)
            {
                let value = semantic_vocabulary::ValueId::new(next)
                    .ok_or_else(|| foreign(machine, "array length input identity overflow"))?;
                self.open_extents.push(crate::read::OpenExtent {
                    identity,
                    owner: machine,
                    value,
                });
                self.open_equation_inputs = Some(next + 1);
            }
        }
        Ok(())
    }

    pub(super) fn array_extent(
        &mut self,
        machine: MachineId,
        reference: TypeReferenceHandle,
        extent: &FixedArrayLength,
    ) -> Checked<ArrayExtent> {
        use crate::source_state::constant_recipes::DeclaredArrayExtent;

        // `[T; N]` names either a const parameter the enclosing declaration
        // binds, or a constant (`const N: u64 = measure();`). Only a constant
        // has a declaration to read a value from.
        let named_constant = matches!(extent, FixedArrayLength::ConstParameter { symbol, .. }
            if self.typed.symbols.symbols().nodes().is_valid(*symbol)
                && self.typed.symbols.get(*symbol).kind == symbols::SymbolKind::Const);
        if let FixedArrayLength::ConstParameter { symbol, .. } = extent
            && !named_constant
        {
            self.parameter_array_extent(machine, *symbol)
        } else {
            Ok(match self.typed.declared_array_extent(reference) {
                Some(DeclaredArrayExtent::Literal(length)) => ArrayExtent::Literal(length),
                Some(DeclaredArrayExtent::Recipe(recipe)) => {
                    let recipe = self.typed.constant_recipes.get(recipe);
                    let contexts = self
                        .typed
                        .constant_expression_contexts
                        .span_or_empty(recipe.contexts);
                    let Some([context]) = contexts.as_array() else {
                        return Err(foreign(
                            machine,
                            "array extent has no unique retained evaluation context",
                        ));
                    };
                    ArrayExtent::Application(
                        self.scalar_evaluation(
                            machine,
                            context.evaluation_entry,
                            context.evaluation_expression,
                            context.result_type,
                        )?
                        .0,
                    )
                }
                // The source driver evaluates a constant the request reaches
                // before stage 04 freezes the trees. One that observes the
                // target's layout keeps its checked initializer as an
                // application extent so each deployment closes its length.
                None if named_constant => {
                    if let FixedArrayLength::ConstParameter { symbol, .. } = extent
                        && let Some(constant) = self.typed.const_declaration_by_symbol(*symbol)
                        && constant.pending_target_observation
                        && constant.evaluated_value.is_none()
                    {
                        let (application, scalar_type) =
                            self.deferred_scalar_constant(machine, constant)?;
                        if !scalar_type.as_integer().is_some_and(extent_carrier) {
                            return Err(reject_unpositioned(
                                machine,
                                "array extent constant needs an unsigned carrier of at most 64 bits",
                            ));
                        }
                        ArrayExtent::Application(application)
                    } else {
                        return Err(foreign(
                            machine,
                            "array extent that names a constant with no evaluated array length",
                        ));
                    }
                }
                // A generic check form reads a computed length it leaves
                // open through the input `signature` reserved for it.
                // A computed length whose operands a closed application
                // supplied (`3u64 + Bias` in a member copy closed at
                // `Selected::<3u64>`) is that literal, as in its type identity.
                None if let FixedArrayLength::Expression(value) = extent
                    && let crate::source_state::types::TypeReferenceNode::ConstExpression(
                        expression,
                    ) = self.typed.type_reference_table.type_reference(*value)
                    && let Ok(owner) = self.machine_symbol(machine)
                    && let Some(closed) =
                        self.typed.closed_integer_value_in(*expression, owner)
                    && let Some(symbols::PrimitiveType::Integer(carrier)) = closed.primitive
                    && !carrier.is_signed()
                    && carrier.width() <= 64 =>
                {
                    ArrayExtent::Literal(u64::try_from(&closed.value).map_err(|_| {
                        reject_unpositioned(
                            machine,
                            "array length does not fit an unsigned 64-bit extent",
                        )
                    })?)
                }
                None => {
                    let identity = self.typed.normalized_type_identity_text(reference);
                    let Some(open) = self
                        .open_extents
                        .iter()
                        .find(|open| open.identity == identity)
                    else {
                        return Err(foreign(machine, "unresolved array extent"));
                    };
                    ArrayExtent::Parameter {
                        owner: open.owner,
                        value: open.value,
                    }
                }
            })
        }
    }

    /// The canonical identities of the arrays in `state`'s formals and result
    /// whose computed length is open, including the fields of applied data.
    /// Each distinct array type contributes one length input.
    pub(in crate::read) fn open_extent_identities(
        &self,
        state: &crate::source_state::state::State,
    ) -> Vec<(String, TypeReferenceHandle)> {
        self.open_extent_identities_in(
            self.typed
                .state_parameters(state)
                .iter()
                .map(|formal| formal.type_reference)
                .chain([state.return_type]),
        )
    }

    /// `open_extent_identities` over these formal and result types. A type
    /// parameter reads as the type its application supplies, as the
    /// requirement a conformance witness reads at `Value = [u8; Count + Bias]`.
    pub(in crate::read) fn open_extent_identities_in(
        &self,
        types: impl Iterator<Item = TypeReferenceHandle>,
    ) -> Vec<(String, TypeReferenceHandle)> {
        use crate::source_state::types::TypeReferenceNode;
        let typed = self.typed;
        let mut pending = Vec::new();
        let mut identities = Vec::new();
        let mut applications = Vec::new();
        for root in types {
            let mut next = Some(root);
            while let Some(mut reference) = next.take().or_else(|| pending.pop()) {
                loop {
                    if !reference.is_valid() || !typed.contains_type_reference(reference) {
                        break;
                    }
                    match typed.type_reference_table.type_reference(reference) {
                        TypeReferenceNode::Reference { referee, .. } => reference = *referee,
                        TypeReferenceNode::Constrained { base_type, .. } => reference = *base_type,
                        TypeReferenceNode::Slice { element_type } => reference = *element_type,
                        TypeReferenceNode::FixedArray {
                            element_type,
                            length: FixedArrayLength::Expression(argument),
                        } if typed.closed_fixed_array_length(reference).is_none()
                            && typed.declared_array_extent(reference).is_none() =>
                        {
                            let identity = typed.normalized_type_identity_text(reference);
                            if !identities.iter().any(|(known, _)| *known == identity) {
                                identities.push((identity, *argument));
                            }
                            reference = *element_type;
                        }
                        TypeReferenceNode::FixedArray { element_type, .. } => {
                            reference = *element_type;
                        }
                        TypeReferenceNode::Generic { .. } => {
                            if !applications.contains(&reference)
                                && let Some(data) = typed.data_application_definition(reference)
                            {
                                applications.push(reference);
                                let start = pending.len();
                                pending.extend(
                                    typed
                                        .data_member_fields(typed.data_members(data))
                                        .map(|field| field.type_reference),
                                );
                                pending[start..].reverse();
                            }
                            break;
                        }
                        TypeReferenceNode::Named { symbol, .. } => {
                            if let Some(argument) =
                                self.source_scope.argument_for_parameter(*symbol)
                                && let Ok(supplied) = argument
                                    .scope
                                    .supplied_type_reference(typed, argument.reference)
                                && supplied.reference != reference
                            {
                                reference = supplied.reference;
                            } else {
                                break;
                            }
                        }
                        _ => break,
                    }
                }
            }
        }
        identities
    }

    /// The canonical argument identities of the integer width families in
    /// `state`'s formals and result whose computed width is open, including
    /// the fields of applied data. Each distinct width argument contributes
    /// one `u64` width input.
    pub(in crate::read) fn open_width_identities(
        &self,
        state: &crate::source_state::state::State,
    ) -> Vec<(String, TypeReferenceHandle)> {
        self.open_width_identities_in(
            self.typed
                .state_parameters(state)
                .iter()
                .map(|formal| formal.type_reference)
                .chain([state.return_type]),
        )
    }

    pub(in crate::read) fn open_width_identities_in(
        &self,
        types: impl Iterator<Item = TypeReferenceHandle>,
    ) -> Vec<(String, TypeReferenceHandle)> {
        use crate::source_state::types::TypeReferenceNode;
        let typed = self.typed;
        let mut pending = Vec::new();
        let mut identities = Vec::new();
        let mut applications = Vec::new();
        for root in types {
            let mut next = Some(root);
            while let Some(mut reference) = next.take().or_else(|| pending.pop()) {
                loop {
                    if !reference.is_valid() || !typed.contains_type_reference(reference) {
                        break;
                    }
                    match typed.type_reference_table.type_reference(reference) {
                        TypeReferenceNode::Reference { referee, .. } => reference = *referee,
                        TypeReferenceNode::Constrained { base_type, .. } => reference = *base_type,
                        TypeReferenceNode::Slice { element_type }
                        | TypeReferenceNode::FixedArray { element_type, .. } => {
                            reference = *element_type;
                        }
                        TypeReferenceNode::Generic {
                            base_symbol,
                            arguments,
                            lifetime_arguments,
                            ..
                        } => {
                            if typed.symbols.integer_family(*base_symbol).is_some()
                                && lifetime_arguments.is_empty()
                                && let [argument] = typed
                                    .type_reference_table
                                    .type_reference_handles(*arguments)
                                && matches!(
                                    typed.type_reference_table.type_reference(*argument),
                                    TypeReferenceNode::ConstExpression(_)
                                )
                            {
                                let identity = typed.normalized_type_identity_text(*argument);
                                if !identities.iter().any(|(known, _)| *known == identity) {
                                    identities.push((identity, *argument));
                                }
                            } else if !applications.contains(&reference)
                                && let Some(data) = typed.data_application_definition(reference)
                            {
                                applications.push(reference);
                                let start = pending.len();
                                pending.extend(
                                    typed
                                        .data_member_fields(typed.data_members(data))
                                        .map(|field| field.type_reference),
                                );
                                pending[start..].reverse();
                            }
                            break;
                        }
                        TypeReferenceNode::Named { symbol, .. } => {
                            if let Some(argument) =
                                self.source_scope.argument_for_parameter(*symbol)
                                && let Ok(supplied) = argument
                                    .scope
                                    .supplied_type_reference(typed, argument.reference)
                                && supplied.reference != reference
                            {
                                reference = supplied.reference;
                            } else {
                                break;
                            }
                        }
                        _ => break,
                    }
                }
            }
        }
        identities
    }

    fn open_static_call_requirements(
        &mut self,
        machine: MachineId,
        owner: SymbolHandle,
        expression: crate::source_state::expression::ExpressionHandle,
        expected: Option<semantic_vocabulary::ScalarType>,
        value: semantic_vocabulary::ValueId,
        definitions: &mut Vec<semantic_vocabulary::Proposition>,
    ) -> Checked<Option<crate::body::ValueType>> {
        use crate::read::contracts::{ClauseScope, ResultTerm};
        use crate::source_state::expression::ExpressionNode;
        use crate::source_state::signature::SignatureContractKind;
        let machine_parameters;
        let owner_parameters = if let Some(m) = self.typed.machine_by_symbol(owner) {
            machine_parameters = self.typed.machine_callable_parameters(m);
            arena::RootRows::from_slice(&machine_parameters)
        } else if let Some(d) = self.typed.unique_data_definition_by_symbol(owner) {
            self.typed.data_type_parameters(d)
        } else {
            arena::RootRows::from_slice(&[])
        };
        let Some(value_type) = self.template_static_call_expression_type(
            machine,
            owner,
            owner_parameters,
            expression,
            expected,
        )?
        else {
            return Ok(None);
        };
        let width_scalar = semantic_vocabulary::ScalarType::Integer(IntegerType::width_binder());
        if value_type.scalar() == Some(width_scalar)
            && let ExpressionNode::Call(call) = self.typed.expression_table.expression(expression)
            && call.arguments.is_empty()
            && let Some(target) = self.entered_machine(call.target_symbol)
            && let Ok((callee, entry_state)) = self.declaration(machine, target)
        {
            let contracts = crate::read::span(
                |span| self.typed.signature_contracts.span(span),
                callee.contracts,
                machine,
                "contract span",
            )?;
            let conditional_or_crashing = contracts.iter().any(|contract| {
                matches!(
                    contract.kind,
                    SignatureContractKind::Requires | SignatureContractKind::Crashes { .. }
                )
            });
            if !conditional_or_crashing {
                let callee_scope = ClauseScope {
                    slots: &[],
                    values: &[],
                    bound: &[],
                    owner: entry_state.symbol,
                    result: ResultTerm::Named(value, width_scalar, value_type.qualification()),
                    subject: None,
                    formal_fields: false,
                    logical: None,
                };
                for contract in contracts {
                    if contract.kind != SignatureContractKind::Ensures {
                        continue;
                    }
                    for fact in crate::read::span(
                        |span| self.typed.proof_facts.span(span),
                        contract.facts,
                        machine,
                        "fact span",
                    )? {
                        if let crate::source_state::domain::ProofFact::Expression(fact_expr) = fact
                            && let Ok(proposition) = self.clause(machine, &callee_scope, *fact_expr)
                        {
                            definitions.push(proposition);
                        }
                    }
                }
            }
        }
        Ok(Some(value_type))
    }

    /// Check an open computed integer width expression (`u<expr>` / `i<expr>`)
    /// at `u64` and record its definitional/postcondition facts on `value`.
    pub(in crate::read) fn open_width_requirements(
        &mut self,
        machine: MachineId,
        owner: SymbolHandle,
        argument: TypeReferenceHandle,
        witness_inputs: Option<&[ConstBinding]>,
        value: semantic_vocabulary::ValueId,
        definitions: &mut Vec<semantic_vocabulary::Proposition>,
    ) -> Checked<()> {
        use crate::read::clause_terms::ClauseUse;
        use crate::read::contracts::{ClauseScope, ResultTerm};
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::types::TypeReferenceNode;
        use semantic_vocabulary::{ScalarTerm, ValueId};
        let TypeReferenceNode::ConstExpression(expression) =
            *self.typed.type_reference_table.type_reference(argument)
        else {
            return Err(foreign(
                machine,
                "integer width without a constant expression",
            ));
        };
        let origin = crate::SourceOrigin::of(self.typed.expression_table.source_span(expression));
        let width_scalar = semantic_vocabulary::ScalarType::Integer(IntegerType::width_binder());
        if let Some(actual) = self.open_static_call_requirements(
            machine,
            owner,
            expression,
            Some(width_scalar),
            value,
            definitions,
        )? {
            if actual != crate::body::ValueType::plain(width_scalar) {
                return Err(crate::reject(
                    machine,
                    origin,
                    "an integer width requires a value of type u64",
                ));
            }
            return Ok(());
        }
        let referenced =
            crate::source_state::references::collect_expression_references(self.typed, expression);
        let mut operands = Vec::new();
        for symbol in referenced.symbols {
            let Some(parameter) = self.typed.data_type_parameter_by_symbol(symbol) else {
                continue;
            };
            let TypeParameterKind::Const { type_reference } = parameter.kind else {
                continue;
            };
            let scalar_type = self.scalar_type(machine, type_reference)?;
            let binding = witness_inputs
                .unwrap_or(&self.const_scope)
                .iter()
                .find(|binding| {
                    binding.owner == machine
                        && binding.symbol == symbol
                        && binding.scalar_type == scalar_type
                });
            operands.push((symbol, scalar_type, binding.map(|binding| binding.value)));
        }
        let supplied = operands.iter().all(|(_, _, value)| value.is_some());
        let mut bound = Vec::with_capacity(operands.len());
        for (symbol, scalar_type, input) in operands {
            let value = if supplied {
                input
            } else {
                ValueId::new(bound.len() as u64 + 1)
            }
            .ok_or_else(|| foreign(machine, "too many scalar index parameters"))?;
            bound.push((symbol, ScalarTerm::value(value, scalar_type)));
        }
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &bound,
            owner,
            result: ResultTerm::Absent("a static index has no result binding"),
            subject: None,
            formal_fields: false,
            logical: None,
        };
        let (term, actual) = self
            .clause_term(
                machine,
                &scope,
                expression,
                ClauseUse::Scalar(Some(width_scalar)),
            )?
            .scalar(machine)?;
        if actual != crate::body::ValueType::plain(width_scalar) {
            return Err(crate::reject(
                machine,
                origin,
                "an integer width requires a value of type u64",
            ));
        }
        if !supplied {
            return Ok(());
        }
        let mut terms = vec![&term];
        let mut next = 0;
        while next < terms.len() {
            let current = terms[next];
            current.append_operands(&mut terms);
            next += 1;
        }
        let invalid = |_| {
            crate::reject(
                machine,
                origin,
                "integer width has invalid scalar arithmetic",
            )
        };
        for current in terms.into_iter().rev() {
            if let Some(goal) =
                terminal_semantics::CanonicalScalarGoal::for_term(current).map_err(invalid)?
            {
                definitions.push(goal.kernel_proposition().map_err(invalid)?);
            }
        }
        definitions.push(semantic_vocabulary::Proposition::Equal(
            ScalarTerm::value(value, width_scalar),
            term,
        ));
        Ok(())
    }

    /// Check the length expression at its declared integer width. When every
    /// binder names an input of this signature, retain the expression over
    /// those exact inputs. Otherwise the signature can use only the length.
    pub(in crate::read) fn open_extent_requirements(
        &mut self,
        machine: MachineId,
        owner: SymbolHandle,
        argument: TypeReferenceHandle,
        witness_inputs: Option<&[ConstBinding]>,
        value: semantic_vocabulary::ValueId,
        definitions: &mut Vec<semantic_vocabulary::Proposition>,
    ) -> Checked<()> {
        use crate::read::clause_terms::ClauseUse;
        use crate::read::contracts::{ClauseScope, ResultTerm};
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::types::TypeReferenceNode;
        use semantic_vocabulary::{ScalarTerm, ValueId};
        let TypeReferenceNode::ConstExpression(expression) =
            *self.typed.type_reference_table.type_reference(argument)
        else {
            return Err(foreign(
                machine,
                "array length without a constant expression",
            ));
        };
        let origin = crate::SourceOrigin::of(self.typed.expression_table.source_span(expression));
        if let Some(length) = self.open_static_call_requirements(
            machine,
            owner,
            expression,
            None,
            value,
            definitions,
        )? {
            let Some(semantic_vocabulary::ScalarType::Integer(integer)) = length.scalar() else {
                return Err(crate::reject(
                    machine,
                    origin,
                    "a fixed array length must be an integer",
                ));
            };
            if length.qualification() != crate::body::Qualification::NONE {
                return Err(crate::reject(
                    machine,
                    origin,
                    "a fixed array length must be an unqualified integer",
                ));
            }
            if !extent_carrier(integer) {
                return Err(crate::reject(
                    machine,
                    origin,
                    "array length needs an unsigned integer of at most 64 bits",
                ));
            }
            return Ok(());
        }
        let referenced =
            crate::source_state::references::collect_expression_references(self.typed, expression);
        let mut operands = Vec::new();
        for symbol in referenced.symbols {
            let Some(parameter) = self.typed.data_type_parameter_by_symbol(symbol) else {
                continue;
            };
            let TypeParameterKind::Const { type_reference } = parameter.kind else {
                continue;
            };
            let scalar_type = self.scalar_type(machine, type_reference)?;
            let binding = witness_inputs
                .unwrap_or(&self.const_scope)
                .iter()
                .find(|binding| {
                    binding.owner == machine
                        && binding.symbol == symbol
                        && binding.scalar_type == scalar_type
                });
            operands.push((symbol, scalar_type, binding.map(|binding| binding.value)));
        }
        // A witness can name an enclosing binder it cannot forward. In that
        // case check the expression with distinct temporary identities for all
        // operands, so none can alias a supplied input of a different type.
        let supplied = operands.iter().all(|(_, _, value)| value.is_some());
        let mut bound = Vec::with_capacity(operands.len());
        for (symbol, scalar_type, input) in operands {
            let value = if supplied {
                input
            } else {
                ValueId::new(bound.len() as u64 + 1)
            }
            .ok_or_else(|| foreign(machine, "too many scalar index parameters"))?;
            bound.push((symbol, ScalarTerm::value(value, scalar_type)));
        }
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &bound,
            owner,
            result: ResultTerm::Absent("a static index has no result binding"),
            subject: None,
            formal_fields: false,
            logical: None,
        };
        let (term, length) = self
            .clause_term(machine, &scope, expression, ClauseUse::Scalar(None))?
            .scalar(machine)?;
        let origin = crate::SourceOrigin::of(self.typed.expression_table.source_span(expression));
        let Some(semantic_vocabulary::ScalarType::Integer(integer)) = length.scalar() else {
            return Err(crate::reject(
                machine,
                origin,
                "a fixed array length must be an integer",
            ));
        };
        if length.qualification() != crate::body::Qualification::NONE {
            return Err(crate::reject(
                machine,
                origin,
                "a fixed array length must be an unqualified integer",
            ));
        }
        if !extent_carrier(integer) {
            return Err(crate::reject(
                machine,
                origin,
                "array length needs an unsigned integer of at most 64 bits",
            ));
        }
        if !supplied {
            return Ok(());
        }
        let extent = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 extent");
        let length = if integer == extent {
            term
        } else {
            ScalarTerm::integer_widen(integer, extent, term)
                .map_err(|_| foreign(machine, "array extent cannot be widened to u64"))?
        };
        // A valid array type already requires its length to be defined.
        // Callers owe each operand's formation before the enclosing
        // operation, at the integer width written in the type.
        let mut terms = vec![&length];
        let mut next = 0;
        while next < terms.len() {
            let term = terms[next];
            term.append_operands(&mut terms);
            next += 1;
        }
        let invalid = |_| {
            crate::reject(
                machine,
                origin,
                "array length has invalid scalar arithmetic",
            )
        };
        for term in terms.into_iter().rev() {
            if let Some(goal) =
                terminal_semantics::CanonicalScalarGoal::for_term(term).map_err(invalid)?
            {
                definitions.push(goal.kernel_proposition().map_err(invalid)?);
            }
        }
        definitions.push(semantic_vocabulary::Proposition::Equal(
            ScalarTerm::value(value, length.scalar_type()),
            length,
        ));
        Ok(())
    }

    /// Read a named extent where its static argument was supplied. A forwarded
    /// parameter names the caller's SSA input and a closed argument is a literal.
    fn parameter_array_extent(
        &self,
        machine: MachineId,
        symbol: SymbolHandle,
    ) -> Checked<ArrayExtent> {
        use crate::source_state::data::TypeParameterKind;
        use semantic_vocabulary::{IntegerValue, ScalarTerm};

        let key = (symbol.arena_index(), symbol.generation());
        let found_const = self
            .const_scope
            .binary_search_by_key(&key, |binding| {
                (binding.symbol.arena_index(), binding.symbol.generation())
            })
            .ok()
            .map(|position| self.const_scope[position]);
        let (term, owner) =
            if let Some(binding) = found_const.filter(|binding| binding.owner == machine) {
                (
                    ScalarTerm::value(binding.value, binding.scalar_type),
                    binding.owner,
                )
            } else if let Some(argument) = self.source_scope.argument_for_parameter(symbol) {
                let argument = argument
                    .scope
                    .supplied_type_reference(self.typed, argument.reference)
                    .map_err(|detail| foreign(machine, detail))?;
                if !self.typed.symbols.symbols().nodes().is_valid(symbol) {
                    return Err(foreign(machine, "array extent lost its declared parameter"));
                }
                let parent = self.typed.symbols.get(symbol).parent;
                let declared = self.typed.declaration_type_parameters(parent);
                let Some(parameter) = declared
                    .iter()
                    .find(|parameter| parameter.symbol == symbol)
                    .or_else(|| self.typed.data_type_parameter_by_symbol(symbol))
                else {
                    return Err(foreign(machine, "array extent lost its declared parameter"));
                };
                let (TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference }) = parameter.kind
                else {
                    return Err(foreign(
                        machine,
                        "array extent parameter has no declared scalar carrier",
                    ));
                };
                let scalar = self.scalar_type(machine, type_reference)?;
                (
                    self.bound_scalar_value(machine, scalar, argument.reference, true)?,
                    machine,
                )
            } else if let Some(binding) = found_const {
                (
                    ScalarTerm::value(binding.value, binding.scalar_type),
                    binding.owner,
                )
            } else {
                return Err(foreign(
                    machine,
                    "array extent without an owned const input",
                ));
            };
        let Some(integer) = term.scalar_type().as_integer() else {
            return Err(reject_unpositioned(
                machine,
                "array extent const input is not an integer",
            ));
        };
        if !extent_carrier(integer) {
            return Err(reject_unpositioned(
                machine,
                "array extent const input needs an unsigned carrier of at most 64 bits",
            ));
        }
        match term {
            ScalarTerm::Value { id: value, .. } => Ok(ArrayExtent::Parameter { owner, value }),
            ScalarTerm::Integer {
                value: IntegerValue::Unsigned(value),
                ..
            } => u64::try_from(value)
                .map(ArrayExtent::Literal)
                .map_err(|_| reject_unpositioned(machine, "supplied array extent exceeds u64")),
            _ => Err(reject_unpositioned(
                machine,
                "supplied array extent is not an unsigned literal or input",
            )),
        }
    }

    /// A symbolic extent names a constant input of this checking body. Its
    /// scalar value is not a layout or an input owned by another machine.
    pub(in crate::read) fn extent_input(
        &self,
        machine: MachineId,
        owner: MachineId,
        value: semantic_vocabulary::ValueId,
    ) -> Checked<ConstBinding> {
        if owner != machine {
            return Err(foreign(
                machine,
                "fixed-array length names another machine's input",
            ));
        }
        let binding = self
            .const_scope
            .iter()
            .find(|binding| binding.owner == owner && binding.value == value)
            .copied()
            .ok_or_else(|| foreign(machine, "fixed-array length has no owned constant input"))?;
        if !binding.scalar_type.as_integer().is_some_and(extent_carrier) {
            return Err(reject_unpositioned(
                machine,
                "fixed-array length needs an unsigned input of at most 64 bits",
            ));
        }
        Ok(binding)
    }
}
