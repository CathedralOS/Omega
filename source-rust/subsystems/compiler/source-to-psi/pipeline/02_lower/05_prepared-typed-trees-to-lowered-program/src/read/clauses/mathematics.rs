//! Transparent source mathematics in callable premises. This only translates
//! typed source expressions; the ordinary prover and kernel decide their truth.
//! Address interpretation follows the ordinary program carrier or the binding's
//! retained mathematical model, including through nested definitions.
use crate::read::refuse_at;

use crate::source_state::expression::{ExpressionHandle, ExpressionNode, TableCallExpression};
use crate::source_state::mathematical::{
    MathematicalBody, MathematicalDefinition, MathematicalType,
};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use semantic_vocabulary::{MachineId, Proposition};
use symbols::{BuiltinFunction, BuiltinTypeMember, FixedCoreDeclaration, SymbolHandle};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason, RefusalSite};
use terminal_psi::MathematicalPredicateBody;

fn foreign(id: MachineId, detail: impl Into<String>) -> Refusal {
    Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: RefusalSite::Machine(id, Construct::Machine),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

use crate::Unserved;
use crate::read::clause_terms::ClauseUse;
use crate::read::{
    Program,
    contracts::{ClauseScope, ResultTerm},
    logical::{MathematicalAddressContext, MathematicalCarrier, MathematicalInputs},
};

/// The place the outermost binder of a for-every definition is named by in
/// a clause, each nested binder the place below it
/// (`semantic_vocabulary::Proposition::Universal`). Formals and results take
/// places from 1 up, so no formal reaches these.
pub(crate) const UNIVERSAL_BINDER_PLACE: u64 = u64::MAX >> 1;

/// A domain in a record telescope that cannot be named by an ordinary
/// closed layout. The field symbol belongs to the preceding type witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::read) enum FieldDomain {
    Universe(u32),
    Witness(SymbolHandle),
}

pub(in crate::read) fn field_domain(
    typed: &crate::source_state::TypedTrees,
    reference: TypeReferenceHandle,
) -> Option<(SymbolHandle, FieldDomain)> {
    let types = &typed.type_reference_table;
    if !types.contains_type_reference(reference) {
        return None;
    }
    match types.type_reference(reference) {
        TypeReferenceNode::Generic { base_symbol, .. } => Some((
            *base_symbol,
            FieldDomain::Universe(universe(typed, reference)?),
        )),
        TypeReferenceNode::Named { symbol, .. } => {
            let declared = typed.unique_declared_field_by_symbol(*symbol)?;
            universe(typed, declared.type_reference)?;
            Some((*symbol, FieldDomain::Witness(*symbol)))
        }
        _ => None,
    }
}

impl crate::read::Program<'_> {
    /// A constructor cannot compare a dependent field to its open type before
    /// the record's type witness is supplied. The kernel checks the whole
    /// tuple against its dependent pair type, including any stored sampler.
    pub(in crate::read) fn depends_on_type_field(&self, value: crate::body::ValueType) -> bool {
        use crate::body::ValueType;
        match value {
            ValueType::Record(record, ..) => self
                .mathematical_fields
                .iter()
                .any(|(domain, id)| *id == record && matches!(domain, FieldDomain::Witness(_))),
            ValueType::Scalar(semantic_vocabulary::ScalarType::Callable(contract), _) => {
                self.callables.contracts.get(contract).is_some_and(|row| {
                    row.signature
                        .parameters
                        .iter()
                        .chain(&row.signature.result)
                        .any(|&ty| self.depends_on_type_field(ty))
                })
            }
            _ => false,
        }
    }
}

pub(in crate::read) enum DefinitionBinder {
    Level(SymbolHandle),
    Value(SymbolHandle, semantic_vocabulary::ScalarType),
    Type(SymbolHandle),
}

pub(in crate::read) fn is_level_type_reference(
    typed: &crate::source_state::TypedTrees,
    reference: crate::source_state::types::TypeReferenceHandle,
) -> bool {
    if !typed
        .type_reference_table
        .contains_type_reference(reference)
    {
        return false;
    }
    matches!(
        typed.type_reference_table.type_reference(reference),
        TypeReferenceNode::Named { symbol, .. }
            if typed.symbols.fixed_core_declaration_for_symbol(*symbol)
                == Some(FixedCoreDeclaration::Level)
    )
}

pub(in crate::read) fn sort_level(
    typed: &crate::source_state::TypedTrees,
    argument: &TypeReferenceNode,
    binders: &[SymbolHandle],
) -> Option<mathematical_kernel::Level> {
    use mathematical_kernel::Level;
    let parameter = |symbol| {
        binders
            .iter()
            .position(|&binder| binder == symbol)
            .map(|index| Level::Parameter(index as u32))
    };
    fn expression_level(
        typed: &crate::source_state::TypedTrees,
        handle: ExpressionHandle,
        parameter: &impl Fn(SymbolHandle) -> Option<Level>,
    ) -> Option<Level> {
        let expressions = &typed.expression_table;
        if !expressions.expression_is_valid(handle) {
            return None;
        }
        match expressions.expression(handle) {
            ExpressionNode::Integer(n) => {
                Some(Level::Constant(u32::try_from(n.value_u64()?).ok()?))
            }
            ExpressionNode::Name(path) => parameter(path.symbol),
            ExpressionNode::Call(call) => {
                let function = typed
                    .symbols
                    .builtin_function_for_symbol(call.target_symbol)?;
                let arguments = expressions.expression_handles(call.arguments);
                let level = |child| expression_level(typed, child, parameter);
                match (function, arguments) {
                    (BuiltinFunction::LevelMaximum, [a, b]) => Some(level(*a)?.maximum(level(*b)?)),
                    (BuiltinFunction::LevelSuccessor, [a]) => level(*a)?.successor(),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    match argument {
        TypeReferenceNode::Named { symbol, .. } => parameter(*symbol),
        TypeReferenceNode::ConstExpression(expression) => {
            expression_level(typed, *expression, &parameter)
        }
        _ => None,
    }
}

pub(in crate::read) fn closed_level(
    typed: &crate::source_state::TypedTrees,
    argument: &TypeReferenceNode,
) -> Option<u32> {
    match sort_level(typed, argument, &[])? {
        mathematical_kernel::Level::Constant(level) => Some(level),
        _ => None,
    }
}

pub(in crate::read) fn universe(
    typed: &crate::source_state::TypedTrees,
    reference: TypeReferenceHandle,
) -> Option<u32> {
    let (FixedCoreDeclaration::Type, argument) = typed.mathematical_sort_argument(reference)?
    else {
        return None;
    };
    closed_level(typed, argument)
}

pub(in crate::read) fn type_reference_sort_with_levels(
    typed: &crate::source_state::TypedTrees,
    reference: TypeReferenceHandle,
    level_binders: &[SymbolHandle],
) -> Option<FixedCoreDeclaration> {
    let (sort, argument) = typed.mathematical_sort_argument(reference)?;
    let valid = match argument {
        TypeReferenceNode::Named { symbol, .. } => level_binders.contains(symbol),
        _ => closed_level(typed, argument) == Some(0),
    };
    valid.then_some(sort)
}

pub(in crate::read) fn mathematical_sort_with_levels(
    typed: &crate::source_state::TypedTrees,
    ty: crate::source_state::mathematical::MathematicalTypeHandle,
    level_binders: &[SymbolHandle],
) -> Option<FixedCoreDeclaration> {
    if !typed.mathematical_types.is_valid(ty) {
        return None;
    }
    let MathematicalType::Ordinary(reference) = typed.mathematical_type(ty) else {
        return None;
    };
    type_reference_sort_with_levels(typed, *reference, level_binders)
}

impl<'t> Program<'t> {
    pub(in crate::read) fn mathematical_definition(
        &self,
        symbol: SymbolHandle,
    ) -> Option<(usize, &'t MathematicalDefinition)> {
        if !self.typed.symbols.symbols().nodes().is_valid(symbol)
            || self.typed.symbols.get(symbol).kind != symbols::SymbolKind::MathematicalDefinition
        {
            return None;
        }
        let position = self
            .typed
            .mathematical_definition_position_by_symbol(symbol)?;
        Some((position, self.typed.mathematical_definitions().at(position)))
    }

    /// A prepared definition spends exactly its retained type arguments.
    /// Calls keep their authored selection; relation-family uses may already
    /// name the selected definition without a separate call application.
    fn closed_mathematical_application(
        &self,
        id: MachineId,
        definition: &MathematicalDefinition,
        call: &TableCallExpression,
    ) -> Checked<()> {
        let invalid = || {
            foreign(
                id,
                "mathematical application differs from its retained type arguments",
            )
        };
        let applied = definition.application.as_ref().ok_or_else(invalid)?;
        if !definition.binders.is_empty() {
            return Err(invalid());
        }
        let table = &self.typed.expression_table;
        if call.machine_arguments.is_empty() && !call.authored_machine_application.is_valid() {
            return Ok(());
        }
        let matches = |arguments: &[crate::source_state::expression::StaticMachineArgument]| {
            arguments.len() == applied.arguments.len() && arguments.iter().zip(applied.arguments.iter()).all(|(actual, expected)| {
                let TypeReferenceNode::Named { symbol, .. } = self.typed.type_reference_table.type_reference(*expected) else { return false; };
                actual.symbol == *symbol && actual.const_literal.is_none()
                    && actual.application.is_none() && actual.evidence_projection.is_none()
                    && self.typed.contains_type_reference(actual.type_reference)
                    && matches!(self.typed.type_reference_table.type_reference(actual.type_reference),
                        TypeReferenceNode::Named { symbol: selected, .. } if selected == symbol)
            })
        };
        if !matches(&call.machine_arguments)
            || !table.static_machine_application_is_valid(call.authored_machine_application)
        {
            return Err(invalid());
        }
        let written = table.static_machine_application(call.authored_machine_application);
        if written.registration_operation != applied.template
            || !matches(
                table.static_machine_application_arguments(call.authored_machine_application),
            )
            || written.callable_contract_source.is_valid()
            || written.source_record_receiver.is_some()
            || written.lifetime_binding_declaration.is_valid()
            || written.binding_declaration.is_valid()
            || written.conformance_selection.is_some()
            || !written.input_selections.is_empty()
            || !written.selected_machine_arguments.is_empty()
            || !written.bindings.is_empty()
            || !written.lifetime_bindings.is_empty()
        {
            return Err(invalid());
        }
        for argument in &call.machine_arguments {
            self.static_argument_selections(id, argument)?;
        }
        Ok(())
    }

    pub(in crate::read) fn address_bound(&self, expression: ExpressionHandle) -> bool {
        let symbol = match self.typed.expression_table.expression(expression) {
            ExpressionNode::Name(name) => name.symbol,
            ExpressionNode::Member(member) => member.selection.field_symbol(),
            _ => return false,
        };
        self.typed.symbols.builtin_type_member(symbol) == Some(BuiltinTypeMember::AddressBound)
    }

    pub(in crate::read) fn is_mathematical_term(&self, expression: ExpressionHandle) -> bool {
        if !expression.is_valid() {
            return false;
        }
        match self.typed.expression_table.expression(expression) {
            ExpressionNode::Name(name) => {
                self.typed.symbols.builtin_type_member(name.symbol)
                    == Some(BuiltinTypeMember::AddressBound)
                    || self.mathematical_definition(name.symbol).is_some()
            }
            ExpressionNode::Member(member) => {
                self.typed
                    .symbols
                    .builtin_type_member(member.selection.field_symbol())
                    == Some(BuiltinTypeMember::AddressBound)
            }
            ExpressionNode::Call(call) => {
                self.typed
                    .symbols
                    .builtin_function_for_symbol(call.target_symbol)
                    == Some(BuiltinFunction::IntegerEmbed)
                    || self.integer_math_operation(call).is_some()
                    || self.mathematical_definition(call.target_symbol).is_some()
            }
            ExpressionNode::Unary(unary) => self.is_mathematical_term(unary.operand),
            ExpressionNode::Binary(binary) => {
                self.is_mathematical_term(binary.left) || self.is_mathematical_term(binary.right)
            }
            ExpressionNode::Match(matched) => self
                .typed
                .expression_table
                .match_arms(matched.arms)
                .iter()
                .any(|arm| self.is_mathematical_term(arm.value)),
            _ => false,
        }
    }

    pub(in crate::read) fn applied_definition(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        call: &TableCallExpression,
    ) -> Checked<MathematicalPredicateBody> {
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let no_span = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let (definition_index, definition) = self
            .mathematical_definition(call.target_symbol)
            .ok_or_else(|| {
                unserved("call in a premise without a transparent mathematical declaration")
            })?;
        if let Some((binders, body)) = self.universal_definition(definition) {
            return self.universal_application(id, scope, call, definition, &binders, body);
        }
        // A definition typing could not finish holds a deferred request
        // (`crate::source_state::deferred_refusals`); its body is never read through.
        self.served(id, definition.symbol)?;
        if call.receiver.is_valid() {
            return Err(crate::reject(
                id,
                no_span,
                "mathematical definition cannot be called with a receiver",
            ));
        }
        if !call.evidence_arguments.is_empty() {
            return Err(unserved("open mathematical premise application"));
        }
        // Each binder stands for the static argument the call writes for it,
        // which is bound before the ordinary formals.
        let binders = self.definition_binders(id, definition)?;
        let level_binders: Vec<SymbolHandle> = binders
            .iter()
            .filter_map(|binder| match binder {
                DefinitionBinder::Level(symbol) => Some(*symbol),
                _ => None,
            })
            .collect();
        let mut actual_inputs = MathematicalInputs::empty();
        let mut bound = if definition.application.is_some() {
            self.closed_mathematical_application(id, definition, call)?;
            Vec::new()
        } else if binders.is_empty() {
            if !call.machine_arguments.is_empty() {
                return Err(crate::reject(
                    id,
                    no_span,
                    "mathematical definition takes no static arguments",
                ));
            }
            self.applies_nothing(
                id,
                call.target_symbol,
                call.authored_machine_application,
                &call.machine_arguments,
            )?;
            Vec::new()
        } else {
            // Leading `|proof|::Level` binders may be elided at the call site
            // (e.g. `IsMere(R(a, b))`). Every remaining binder receives an
            // explicit static argument in written order.
            let leading_levels = binders
                .iter()
                .take_while(|binder| matches!(binder, DefinitionBinder::Level(_)))
                .count();
            let elided = binders
                .len()
                .checked_sub(call.machine_arguments.len())
                .filter(|&missing| missing <= leading_levels)
                .ok_or_else(|| {
                    crate::reject(
                        id,
                        no_span,
                        "mathematical premise without an argument for each binder",
                    )
                })?;
            let matched_binders = &binders[elided..];
            let mut bound = Vec::with_capacity(matched_binders.len());
            for (binder, argument) in matched_binders.iter().zip(&call.machine_arguments) {
                match binder {
                    DefinitionBinder::Level(_) => {
                        if argument
                            .const_literal
                            .as_ref()
                            .is_some_and(|literal| literal.is_negative())
                        {
                            return Err(crate::reject(
                                id,
                                no_span,
                                "mathematical universe level argument cannot be negative",
                            ));
                        }
                        let valid_level = argument
                            .const_literal
                            .as_ref()
                            .is_some_and(|literal| literal.value_u64() == Some(0))
                            || (argument.symbol.is_valid()
                                && self
                                    .typed
                                    .symbols
                                    .symbols()
                                    .nodes()
                                    .is_valid(argument.symbol)
                                && self.typed.symbols.get(argument.symbol).kind
                                    == symbols::SymbolKind::TypeParameter)
                            || (argument.type_reference.is_valid()
                                && self
                                    .typed
                                    .type_reference_table
                                    .contains_type_reference(argument.type_reference)
                                && matches!(
                                    sort_level(
                                        self.typed,
                                        self.typed
                                            .type_reference_table
                                            .type_reference(argument.type_reference),
                                        &level_binders,
                                    ),
                                    Some(
                                        mathematical_kernel::Level::Constant(0)
                                            | mathematical_kernel::Level::Parameter(_)
                                    )
                                ));
                        if !valid_level {
                            return Err(unserved(
                                "mathematical premise level binder without a level argument",
                            ));
                        }
                    }
                    DefinitionBinder::Value(symbol, scalar) => {
                        let resolved = if argument.const_literal.is_none()
                            && argument.application.is_none()
                            && argument.evidence_projection.is_none()
                        {
                            let arg_symbol = if argument.symbol.is_valid() {
                                argument.symbol
                            } else if argument.type_reference.is_valid()
                                && self
                                    .typed
                                    .type_reference_table
                                    .contains_type_reference(argument.type_reference)
                            {
                                match self
                                    .typed
                                    .type_reference_table
                                    .type_reference(argument.type_reference)
                                {
                                    TypeReferenceNode::Named { symbol, .. } => *symbol,
                                    _ => SymbolHandle::invalid(),
                                }
                            } else {
                                SymbolHandle::invalid()
                            };
                            if arg_symbol.is_valid() {
                                if let Some((_, term)) = scope
                                    .bound
                                    .iter()
                                    .rev()
                                    .find(|(bound, _)| *bound == arg_symbol)
                                {
                                    if term.scalar_type() != *scalar {
                                        return Err(crate::reject(
                                            id,
                                            no_span,
                                            "mathematical premise value binder carrier differs",
                                        ));
                                    }
                                    Some(term.clone())
                                } else if let Some(logical) = scope.logical
                                    && let Some((value, leaf_scalar)) =
                                        logical.symbol_input(arg_symbol)?
                                {
                                    if leaf_scalar != *scalar {
                                        return Err(crate::reject(
                                            id,
                                            no_span,
                                            "mathematical premise value binder carrier differs",
                                        ));
                                    }
                                    Some(semantic_vocabulary::ScalarTerm::value(value, leaf_scalar))
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        let term = match resolved {
                            Some(term) => term,
                            None => self.bound_scalar_value(id, *scalar, argument, true)?,
                        };
                        bound.push((*symbol, term));
                    }
                    DefinitionBinder::Type(symbol) => {
                        if argument.const_literal.is_some()
                            || (!argument.symbol.is_valid()
                                && !argument.type_reference.is_valid()
                                && argument.application.is_none())
                        {
                            return Err(crate::reject(
                                id,
                                no_span,
                                "mathematical premise type binder without a type argument",
                            ));
                        }
                        let arg_symbol = if argument.symbol.is_valid() {
                            argument.symbol
                        } else if argument.type_reference.is_valid()
                            && self
                                .typed
                                .type_reference_table
                                .contains_type_reference(argument.type_reference)
                        {
                            match self
                                .typed
                                .type_reference_table
                                .type_reference(argument.type_reference)
                            {
                                TypeReferenceNode::Named { symbol, .. } => *symbol,
                                _ => SymbolHandle::invalid(),
                            }
                        } else {
                            SymbolHandle::invalid()
                        };
                        let mut bound_carrier = false;
                        if arg_symbol.is_valid()
                            && let Some(logical) = scope.logical
                        {
                            if let Some(body) = logical.type_argument(arg_symbol) {
                                actual_inputs.bind_type(*symbol, body.clone());
                            }
                            if let Some(carrier) = logical.carrier_argument(arg_symbol) {
                                actual_inputs.bind_carrier(*symbol, carrier);
                                bound_carrier = true;
                            }
                        }
                        if !bound_carrier {
                            if argument.type_reference.is_valid()
                                && let Ok(scalar) = crate::read::logical::scalar_type(
                                    self.typed,
                                    id,
                                    argument.type_reference,
                                    self.scope_address_context(scope),
                                )
                            {
                                actual_inputs
                                    .bind_carrier(*symbol, MathematicalCarrier::Scalar(scalar));
                            } else if argument.type_reference.is_valid()
                                && let Ok(value_type @ crate::body::ValueType::Record(..)) =
                                    self.value_type(id, argument.type_reference)
                            {
                                actual_inputs
                                    .bind_carrier(*symbol, MathematicalCarrier::Record(value_type));
                            } else if arg_symbol.is_valid()
                                && self.typed.symbols.symbols().nodes().is_valid(arg_symbol)
                                && let Some(atom) = self.typed.symbols.builtin_type_atom(arg_symbol)
                            {
                                let scalar = if atom == symbols::BuiltinTypeAtom::Address {
                                    semantic_vocabulary::ScalarType::Integer(
                                        self.scope_address_context(scope)
                                            .carrier(id)?
                                            .as_checking(),
                                    )
                                } else {
                                    crate::read::types::atom_type(atom, id)?
                                };
                                actual_inputs
                                    .bind_carrier(*symbol, MathematicalCarrier::Scalar(scalar));
                            }
                        }
                    }
                }
            }
            bound
        };
        self.direct_selection(
            id,
            call.target_symbol,
            call.authored_call_selection,
            call.authored_call_binding,
        )?;
        if call
            .operational_acknowledgement
            .has_waiting_acknowledgement()
        {
            return Err(crate::reject(
                id,
                no_span,
                "mathematical premise application cannot acknowledge suspend or block",
            ));
        }
        if call.requirement_application.is_valid()
            || call.exact_coercion_target.is_valid()
            || call.build_selection.is_valid()
            || call.static_machine_parameter.is_valid()
            || call.static_requirement_dispatch.is_some()
            || call.quotient_operation.is_some()
            || call.private_layout_operation.is_some()
            || call.installed_interrupt_operation.is_some()
            || call.layout_query.is_some()
            || call.native_code_layout.is_some()
        {
            return Err(foreign(
                id,
                "mathematical premise has an unformed special application",
            ));
        }
        let parameters = self.typed.mathematical_parameters(definition.parameters);
        let arguments = self
            .typed
            .expression_table
            .expression_handles(call.arguments);
        if parameters.len() != definition.parameters.len()
            || arguments.len() != call.arguments.len()
        {
            return Err(foreign(id, "mathematical premise span is out of bounds"));
        }
        if parameters.len() != arguments.len() {
            return Err(crate::reject(
                id,
                no_span,
                "mathematical premise applied to the wrong number of arguments",
            ));
        }
        if let Some(equation) = self.natural_equation(id, scope, definition, arguments)? {
            return Ok(MathematicalPredicateBody::Proposition(equation));
        }
        bound.reserve(parameters.len());
        let mut record_arguments = Vec::new();
        for (parameter, argument) in parameters.iter().zip(arguments) {
            if !self.typed.mathematical_types.is_valid(parameter.ty) {
                return Err(foreign(id, "mathematical premise input has no formed type"));
            }
            let MathematicalType::Ordinary(reference) = self.typed.mathematical_type(parameter.ty)
            else {
                return Err(unserved("higher-order mathematical premise input"));
            };
            if mathematical_sort_with_levels(self.typed, parameter.ty, &level_binders)
                == Some(FixedCoreDeclaration::Type)
            {
                // Form both endpoints even if the callee discards this type.
                let actual = self
                    .clause_term(id, scope, *argument, ClauseUse::ProofRelevantType)?
                    .type_body(id)?;
                match &actual {
                    MathematicalPredicateBody::TypeParameter(_) => {}
                    MathematicalPredicateBody::Proposition(Proposition::DeclarationIdentity(
                        identity,
                    )) => {
                        // Every scalar the Identity names, in a scalar operand
                        // or as a float meaning's source.
                        let scalars = identity
                            .values
                            .iter()
                            .filter_map(|value| match &value.operand {
                                semantic_vocabulary::ClauseOperand::Scalar(term) => Some(term),
                                _ => None,
                            })
                            .chain(identity.float_sources())
                            .cloned();
                        self.retain_term_formation(id, scalars)?;
                    }
                    MathematicalPredicateBody::Proposition(_)
                        if parameter.relevance == language_core::BindingRelevance::Relevant => {}
                    MathematicalPredicateBody::Proposition(_) => {
                        return Err(unserved("erased type argument has no type formation"));
                    }
                }
                actual_inputs.bind_type(parameter.symbol, actual);
                continue;
            }
            let carrier = if self
                .typed
                .type_reference_table
                .contains_type_reference(*reference)
                && let TypeReferenceNode::Named { symbol, .. } =
                    self.typed.type_reference_table.type_reference(*reference)
                && let Some(bound_carrier) = actual_inputs.carrier_argument(*symbol)
            {
                bound_carrier
            } else if let value_type @ crate::body::ValueType::Record(..) =
                self.value_type(id, *reference)?
            {
                MathematicalCarrier::Record(value_type)
            } else {
                MathematicalCarrier::Scalar(crate::read::logical::scalar_type(
                    self.typed,
                    id,
                    *reference,
                    self.scope_address_context(scope),
                )?)
            };
            match carrier {
                MathematicalCarrier::Record(value_type) => {
                    self.clause_term(
                        id,
                        scope,
                        *argument,
                        ClauseUse::Operand(value_type, &mut Vec::new()),
                    )?;
                    record_arguments.push((parameter.symbol, *argument));
                }
                MathematicalCarrier::Scalar(scalar) => {
                    let (term, actual) = self
                        .clause_term(id, scope, *argument, ClauseUse::Scalar(Some(scalar)))?
                        .scalar(id)?;
                    if actual
                        != crate::body::ValueType::Scalar(scalar, crate::body::Qualification::NONE)
                    {
                        return Err(self.mistyped(
                            id,
                            crate::SourceOrigin::of(
                                self.typed.expression_table.source_span(*argument),
                            ),
                            crate::read::rejections::Destination::Parameter,
                            Some(crate::body::ValueType::plain(scalar)),
                            Some(actual),
                            "qualified mathematical premise input",
                        ));
                    }
                    bound.push((parameter.symbol, term));
                }
                MathematicalCarrier::Abstract(expected_type) => {
                    let actual_type = match self.typed.expression_table.expression(*argument) {
                        ExpressionNode::Name(path)
                            if path.symbol.is_valid()
                                && !path.reserved_result_of.is_valid()
                                && !path.static_application.is_valid()
                                && self
                                    .typed
                                    .expression_table
                                    .name_path_members(path.members)
                                    .len()
                                    == 1 =>
                        {
                            scope
                                .logical
                                .and_then(|logical| logical.abstract_value(path.symbol))
                        }
                        _ => None,
                    };
                    if actual_type != Some(expected_type) {
                        return Err(crate::reject(
                            id,
                            crate::SourceOrigin::of(
                                self.typed.expression_table.source_span(*argument),
                            ),
                            "mathematical premise abstract input differs",
                        ));
                    }
                    actual_inputs.bind_abstract_value(parameter.symbol, expected_type);
                }
            }
        }
        let address = self.scope_address_context(scope);
        let expanding = scope.logical.map_or(&[][..], |logical| logical.expanding);
        let body =
            self.mathematical_predicate_definition(id, definition_index, address, expanding)?;
        let mut expanding = expanding.to_vec();
        expanding.push(definition.symbol);
        bound.extend_from_slice(scope.bound);
        let argument_owner = scope.owner;
        let scope = ClauseScope {
            slots: scope.slots,
            values: scope.values,
            bound: &bound,
            owner: definition.symbol,
            result: scope.result,
            subject: scope.subject,
            formal_fields: true,
            logical: Some(actual_inputs.scope(id, address, &expanding)),
        };
        self.applied_propositions
            .push(crate::read::contracts::AppliedProposition {
                declaration: Some(definition.symbol),
                argument_owner: Some(argument_owner),
                arguments: record_arguments,
            });
        let result = self.definition_body(id, &scope, definition, body);
        self.applied_propositions.pop();
        result
    }

    /// Read the codomain of an explicitly typed mathematical-evidence field
    /// (`positive [erased]: (value: u32) -> positive_number(encode(value));`)
    /// as a checked `Proposition` under `scope` (which binds the arrow's
    /// formals and any active sibling operation selections).
    pub(in crate::read) fn read_mathematical_codomain_proposition(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        codomain: crate::source_state::mathematical::MathematicalTypeHandle,
    ) -> Checked<Proposition> {
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let no_span = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        if !self.typed.mathematical_types.is_valid(codomain) {
            return Err(foreign(
                id,
                "mathematical evidence field has no formed codomain",
            ));
        }
        match self.typed.mathematical_type(codomain).clone() {
            MathematicalType::Application { callee, arguments } => {
                let MathematicalType::Ordinary(callee_ref) = *self.typed.mathematical_type(callee)
                else {
                    return Err(crate::reject(
                        id,
                        no_span,
                        "mathematical evidence codomain callee is not a named predicate",
                    ));
                };
                let (callee_symbol, static_args) =
                    match self.typed.type_reference_table.type_reference(callee_ref) {
                        TypeReferenceNode::Named { symbol, .. } => (*symbol, Vec::new()),
                        TypeReferenceNode::Generic {
                            base_symbol,
                            arguments,
                            ..
                        } => (
                            *base_symbol,
                            self.typed
                                .type_reference_table
                                .type_reference_handles(*arguments)
                                .to_vec(),
                        ),
                        _ => {
                            return Err(crate::reject(
                                id,
                                no_span,
                                "mathematical evidence codomain callee is not a named predicate",
                            ));
                        }
                    };
                let (definition_index, definition) =
                    self.mathematical_definition(callee_symbol).ok_or_else(|| {
                        crate::reject(
                            id,
                            no_span,
                            "mathematical evidence codomain must name a transparent mathematical predicate",
                        )
                    })?;
                self.served(id, definition.symbol)?;
                let binders = self.definition_binders(id, definition)?;
                let level_binders: Vec<SymbolHandle> = binders
                    .iter()
                    .filter_map(|binder| match binder {
                        DefinitionBinder::Level(symbol) => Some(*symbol),
                        _ => None,
                    })
                    .collect();
                let mut actual_inputs = MathematicalInputs::empty();
                let mut bound = Vec::new();
                if binders.is_empty() {
                    if !static_args.is_empty() {
                        return Err(crate::reject(
                            id,
                            no_span,
                            "mathematical evidence codomain predicate takes no static arguments",
                        ));
                    }
                } else {
                    let leading_levels = binders
                        .iter()
                        .take_while(|binder| matches!(binder, DefinitionBinder::Level(_)))
                        .count();
                    let elided = binders
                        .len()
                        .checked_sub(static_args.len())
                        .filter(|&missing| missing <= leading_levels)
                        .ok_or_else(|| {
                            crate::reject(
                                id,
                                no_span,
                                "mathematical evidence codomain without an argument for each binder",
                            )
                        })?;
                    for (binder, &arg_ref) in binders[elided..].iter().zip(&static_args) {
                        match binder {
                            DefinitionBinder::Level(_) => {
                                let valid_level = self
                                    .typed
                                    .type_reference_table
                                    .contains_type_reference(arg_ref)
                                    && matches!(
                                        sort_level(
                                            self.typed,
                                            self.typed.type_reference_table.type_reference(arg_ref),
                                            &level_binders,
                                        ),
                                        Some(
                                            mathematical_kernel::Level::Constant(0)
                                                | mathematical_kernel::Level::Parameter(_)
                                        )
                                    );
                                if !valid_level {
                                    return Err(unserved(
                                        "mathematical evidence codomain level binder without a level argument",
                                    ));
                                }
                            }
                            DefinitionBinder::Type(symbol) => {
                                if let Ok(scalar) = crate::read::logical::scalar_type(
                                    self.typed,
                                    id,
                                    arg_ref,
                                    MathematicalAddressContext::of(scope),
                                ) {
                                    actual_inputs
                                        .bind_carrier(*symbol, MathematicalCarrier::Scalar(scalar));
                                } else if let Ok(value_type @ crate::body::ValueType::Record(..)) =
                                    self.value_type(id, arg_ref)
                                {
                                    actual_inputs.bind_carrier(
                                        *symbol,
                                        MathematicalCarrier::Record(value_type),
                                    );
                                } else {
                                    return Err(unserved(
                                        "mathematical evidence codomain type argument is not a scalar or record",
                                    ));
                                }
                            }
                            DefinitionBinder::Value(..) => {
                                return Err(unserved(
                                    "mathematical evidence codomain value binder is not yet served",
                                ));
                            }
                        }
                    }
                }
                let parameters = self.typed.mathematical_parameters(definition.parameters);
                let arg_handles = self
                    .typed
                    .expression_table
                    .expression_handles(arguments)
                    .to_vec();
                if parameters.len() != definition.parameters.len()
                    || arg_handles.len() != arguments.len()
                {
                    return Err(foreign(
                        id,
                        "mathematical evidence codomain span is out of bounds",
                    ));
                }
                if parameters.len() != arg_handles.len() {
                    return Err(crate::reject(
                        id,
                        no_span,
                        "mathematical evidence codomain argument count differs from predicate",
                    ));
                }
                bound.reserve(parameters.len());
                let mut record_arguments = Vec::new();
                for (parameter, argument) in parameters.iter().zip(arg_handles) {
                    if !self.typed.mathematical_types.is_valid(parameter.ty) {
                        return Err(foreign(
                            id,
                            "mathematical predicate input has no formed type",
                        ));
                    }
                    let MathematicalType::Ordinary(reference) =
                        self.typed.mathematical_type(parameter.ty)
                    else {
                        return Err(unserved("higher-order mathematical predicate input"));
                    };
                    let carrier = if self
                        .typed
                        .type_reference_table
                        .contains_type_reference(*reference)
                        && let TypeReferenceNode::Named { symbol, .. } =
                            self.typed.type_reference_table.type_reference(*reference)
                        && let Some(bound_carrier) = actual_inputs.carrier_argument(*symbol)
                    {
                        bound_carrier
                    } else if let value_type @ crate::body::ValueType::Record(..) =
                        self.value_type(id, *reference)?
                    {
                        MathematicalCarrier::Record(value_type)
                    } else {
                        MathematicalCarrier::Scalar(crate::read::logical::scalar_type(
                            self.typed,
                            id,
                            *reference,
                            MathematicalAddressContext::of(scope),
                        )?)
                    };
                    match carrier {
                        MathematicalCarrier::Record(value_type) => {
                            self.clause_term(
                                id,
                                scope,
                                argument,
                                ClauseUse::Operand(value_type, &mut Vec::new()),
                            )?;
                            record_arguments.push((parameter.symbol, argument));
                        }
                        MathematicalCarrier::Scalar(scalar) => {
                            let (term, actual) = self
                                .clause_term(id, scope, argument, ClauseUse::Scalar(Some(scalar)))?
                                .scalar(id)?;
                            if actual
                                != crate::body::ValueType::Scalar(
                                    scalar,
                                    crate::body::Qualification::NONE,
                                )
                            {
                                return Err(self.mistyped(
                                    id,
                                    crate::SourceOrigin::of(
                                        self.typed.expression_table.source_span(argument),
                                    ),
                                    crate::read::rejections::Destination::Parameter,
                                    Some(crate::body::ValueType::plain(scalar)),
                                    Some(actual),
                                    "qualified mathematical predicate input",
                                ));
                            }
                            bound.push((parameter.symbol, term));
                        }
                        MathematicalCarrier::Abstract(_) => {
                            return Err(unserved(
                                "mathematical evidence codomain abstract predicate input",
                            ));
                        }
                    }
                }
                let address = self.scope_address_context(scope);
                let expanding = scope.logical.map_or(&[][..], |logical| logical.expanding);
                let body = self.mathematical_predicate_definition(
                    id,
                    definition_index,
                    address,
                    expanding,
                )?;
                let mut expanding = expanding.to_vec();
                expanding.push(definition.symbol);
                bound.extend_from_slice(scope.bound);
                let argument_owner = scope.owner;
                let inner_scope = ClauseScope {
                    slots: scope.slots,
                    values: scope.values,
                    bound: &bound,
                    owner: definition.symbol,
                    result: ResultTerm::Absent("result in a mathematical evidence codomain"),
                    subject: scope.subject,
                    formal_fields: true,
                    logical: Some(actual_inputs.scope(id, address, &expanding)),
                };
                self.applied_propositions
                    .push(crate::read::contracts::AppliedProposition {
                        declaration: Some(definition.symbol),
                        argument_owner: Some(argument_owner),
                        arguments: record_arguments,
                    });
                let result = self.definition_body(id, &inner_scope, definition, body);
                self.applied_propositions.pop();
                match result? {
                    MathematicalPredicateBody::Proposition(proposition) => Ok(proposition),
                    MathematicalPredicateBody::TypeParameter(_) => Err(crate::reject(
                        id,
                        no_span,
                        "mathematical evidence codomain is an abstract type parameter",
                    )),
                }
            }
            MathematicalType::Ordinary(_) | MathematicalType::Arrow { .. } => Err(crate::reject(
                id,
                no_span,
                "mathematical evidence field codomain must apply a mathematical predicate",
            )),
        }
    }

    pub(in crate::read) fn definition_body(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        definition: &MathematicalDefinition,
        body: MathematicalBody,
    ) -> Checked<MathematicalPredicateBody> {
        let sort = self.predicate_result(definition).ok_or_else(|| {
            crate::reject(
                id,
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "mathematical body without a predicate result",
            )
        })?;
        match body {
            MathematicalBody::Definition(expression) => {
                self.predicate_expression(id, scope, expression, sort)
            }
            MathematicalBody::DependentArrow { binders, body } => {
                // The scalar arrow reader forms a family of identities between
                // witnesses. Its codomain keeps identity's proof-relevant sort.
                let formed = self.dependent_arrow_body(id, scope, binders, body)?;
                self.check_predicate_sort(id, body, FixedCoreDeclaration::Type, sort)?;
                Ok(formed)
            }
            MathematicalBody::Assumption => Err(refuse_at(
                id,
                Unserved::Contract("uninterpreted mathematical premise theory"),
            )),
        }
    }

    pub(in crate::read) fn predicate_expression(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        expected: FixedCoreDeclaration,
    ) -> Checked<MathematicalPredicateBody> {
        let table = &self.typed.expression_table;
        let callee = match table.expression(expression) {
            ExpressionNode::Call(call) => Some(call.target_symbol),
            ExpressionNode::Name(name) if name.static_application.is_valid() => Some(name.symbol),
            _ => None,
        };
        if let Some(actual) = callee.and_then(|symbol| self.application_result_sort(symbol)) {
            self.check_predicate_sort(id, expression, actual, expected)?;
        }
        if expected == FixedCoreDeclaration::Strict {
            return self
                .clause(id, scope, expression)
                .map(MathematicalPredicateBody::Proposition);
        }
        self.clause_term(id, scope, expression, ClauseUse::ProofRelevantType)?
            .type_body(id)
    }

    /// Reads the dependent-arrow body `(p: P) -> (q: P) -> |proof|::Identity::<P>(p, q)`
    /// of `IsMere`. When `P` is bound to a concrete proposition, produces
    /// `Proposition::IsMere`; during declaration validation when `P` is a
    /// type parameter slot, retains that slot.
    fn dependent_arrow_body(
        &self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        binders: arena::HandleSpan<crate::source_state::mathematical::MathematicalParameter>,
        body: ExpressionHandle,
    ) -> Checked<MathematicalPredicateBody> {
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let typed = self.typed;
        let arrow_binders = typed.mathematical_parameters(binders);
        let mut arrow_iter = arrow_binders.iter();
        let (Some(first), Some(second), None) =
            (arrow_iter.next(), arrow_iter.next(), arrow_iter.next())
        else {
            return Err(unserved(
                "dependent-arrow mathematical definition other than IsMere",
            ));
        };
        let domain_symbol = |ty| match typed.mathematical_type(ty) {
            MathematicalType::Ordinary(reference) => {
                match typed.type_reference_table.type_reference(*reference) {
                    TypeReferenceNode::Named { symbol, .. } => Some(*symbol),
                    _ => None,
                }
            }
            _ => None,
        };
        let (Some(first_domain), Some(second_domain)) =
            (domain_symbol(first.ty), domain_symbol(second.ty))
        else {
            return Err(unserved(
                "dependent-arrow mathematical definition with non-named domain",
            ));
        };
        if first_domain != second_domain {
            return Err(unserved(
                "dependent-arrow mathematical definition with distinct domains",
            ));
        }
        let ExpressionNode::Call(call) = typed.expression_table.expression(body) else {
            return Err(unserved(
                "dependent-arrow mathematical definition body is not core\\Identity",
            ));
        };
        if typed
            .symbols
            .fixed_core_declaration_for_symbol(call.target_symbol)
            != Some(FixedCoreDeclaration::Identity)
            || call.receiver.is_valid()
            || !call.evidence_arguments.is_empty()
            || call.machine_arguments.len() != 1
            || call.machine_arguments[0].symbol != first_domain
        {
            return Err(unserved(
                "dependent-arrow mathematical definition body is not core\\Identity::<P>(p, q)",
            ));
        }
        let args = typed.expression_table.expression_handles(call.arguments);
        let [left, right] = args else {
            return Err(crate::reject(
                id,
                crate::SourceOrigin::of(typed.expression_table.source_span(body)),
                "dependent-arrow core\\Identity must take two witnesses",
            ));
        };
        let is_binder = |expr, expected| {
            matches!(
                typed.expression_table.expression(expr),
                ExpressionNode::Name(name) if name.symbol == expected
            )
        };
        if !is_binder(*left, first.symbol) || !is_binder(*right, second.symbol) {
            return Err(unserved(
                "dependent-arrow core\\Identity must equate its two binders",
            ));
        }
        let bound_type = scope
            .logical
            .and_then(|logical| logical.type_argument(first_domain))
            .ok_or_else(|| unserved("dependent-arrow domain is not a bound type parameter"))?;
        match bound_type {
            MathematicalPredicateBody::Proposition(proposition) => {
                Ok(MathematicalPredicateBody::Proposition(Proposition::IsMere(
                    Box::new(proposition.clone()),
                )))
            }
            MathematicalPredicateBody::TypeParameter(slot) => {
                Ok(MathematicalPredicateBody::TypeParameter(*slot))
            }
        }
    }

    /// Contracts may state either sort as a proposition. Read the result of
    /// an application from its declaration before expansion erases that sort.
    fn application_result_sort(&self, callee: SymbolHandle) -> Option<FixedCoreDeclaration> {
        match self.typed.symbols.fixed_core_declaration_for_symbol(callee) {
            Some(FixedCoreDeclaration::Identity | FixedCoreDeclaration::Box) => {
                Some(FixedCoreDeclaration::Type)
            }
            Some(FixedCoreDeclaration::Squash) => Some(FixedCoreDeclaration::Strict),
            _ => self.mathematical_definition_sort(callee),
        }
    }

    pub(in crate::read) fn check_predicate_sort(
        &self,
        id: MachineId,
        expression: ExpressionHandle,
        actual: FixedCoreDeclaration,
        expected: FixedCoreDeclaration,
    ) -> Checked<()> {
        if actual == expected {
            return Ok(());
        }
        Err(crate::reject(
            id,
            crate::SourceOrigin::of(self.typed.expression_table.source_span(expression)),
            format!("mathematical expression has sort {actual:?}, expected {expected:?}"),
        ))
    }

    pub(in crate::read) fn mathematical_definition_sort(
        &self,
        symbol: SymbolHandle,
    ) -> Option<FixedCoreDeclaration> {
        self.mathematical_definition(symbol)
            .and_then(|(_, definition)| self.predicate_result(definition))
    }

    /// Retain a transparent predicate under its own formals before unfolding
    /// it at a caller. The checker judges these operands independently of
    /// caller facts, including when the subject never uses the declaration.
    pub(in crate::read) fn mathematical_predicate_definition(
        &mut self,
        id: MachineId,
        definition_index: usize,
        address: MathematicalAddressContext<'_>,
        expanding: &[SymbolHandle],
    ) -> Checked<MathematicalBody> {
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let definition = self
            .typed
            .mathematical_definitions()
            .get(definition_index)
            .ok_or_else(|| foreign(id, "mathematical predicate has no source declaration"))?;
        if !self
            .typed
            .symbols
            .symbols()
            .nodes()
            .is_valid(definition.symbol)
            || self.typed.symbols.get(definition.symbol).kind
                != symbols::SymbolKind::MathematicalDefinition
        {
            return Err(foreign(
                id,
                "mathematical predicate has no exact declaration",
            ));
        }
        // A for-every definition is read where it is applied, with the
        // written arguments for its formals (`universal_application`).
        if self.universal_definition(definition).is_some() {
            return Ok(definition.body.clone());
        }
        let binders = self.definition_binders(id, definition)?;
        let parameters = self.typed.mathematical_parameters(definition.parameters);
        if parameters.len() != definition.parameters.len() {
            return Err(foreign(id, "mathematical predicate formal correspondence"));
        }
        let no_span = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        if self.predicate_result(definition).is_none() {
            return Err(crate::reject(
                id,
                no_span,
                "mathematical premise needs a formed Core Strict<0> or Type<0> result",
            ));
        }
        let body = definition.body.clone();
        if matches!(body, MathematicalBody::Assumption) {
            return Err(unserved("uninterpreted mathematical premise theory"));
        }
        if expanding.contains(&definition.symbol) {
            return Err(unserved("recursive mathematical premise theory"));
        }
        let mut expanding = expanding.to_vec();
        expanding.push(definition.symbol);
        // This environment has only the declaration's binders and formals.
        // Actual argument terms enter later by exact symbol substitution,
        // without caller assumptions.
        let level_binders = binders
            .iter()
            .filter_map(|binder| match binder {
                DefinitionBinder::Level(symbol) => Some(*symbol),
                _ => None,
            })
            .collect::<Vec<_>>();
        let mut records = Vec::new();
        let mut record_symbols = Vec::new();
        for parameter in parameters.iter() {
            let MathematicalType::Ordinary(reference) = self.typed.mathematical_type(parameter.ty)
            else {
                continue;
            };
            if mathematical_sort_with_levels(self.typed, parameter.ty, &level_binders).is_some() {
                continue;
            }
            if let TypeReferenceNode::Named { symbol, .. } =
                self.typed.type_reference_table.type_reference(*reference)
                && binders.iter().any(
                    |binder| matches!(binder, DefinitionBinder::Type(bound) if bound == symbol),
                )
            {
                continue;
            }
            if let value_type @ crate::body::ValueType::Record(carrier, ..) =
                self.value_type(id, *reference)?
            {
                let depth = u64::try_from(records.len())
                    .map_err(|_| foreign(id, "mathematical formal depth"))?;
                let place = semantic_vocabulary::PlaceId::new(UNIVERSAL_BINDER_PLACE - depth)
                    .ok_or_else(|| foreign(id, "mathematical formal place"))?;
                record_symbols.push(parameter.symbol);
                records.push((parameter.symbol, place, value_type, carrier));
            }
        }
        let formal_inputs = MathematicalInputs::with_binders(
            self.typed,
            id,
            &binders,
            parameters,
            &record_symbols,
            address,
        )?;
        let declaration_scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: definition.symbol,
            result: ResultTerm::Absent("result in a mathematical predicate"),
            subject: None,
            formal_fields: true,
            logical: Some(formal_inputs.scope(id, address, &expanding)),
        };
        // Retained formals have the same identities at every use, including
        // validation from inside another definition's quantified body.
        let outer_binders = std::mem::take(&mut self.universal_binders);
        self.universal_binders.extend(
            records
                .iter()
                .map(|&(symbol, place, ty, _)| (symbol, place, ty)),
        );
        let outer_applications = std::mem::take(&mut self.applied_propositions);
        let formed = self.definition_body(id, &declaration_scope, definition, body.clone());
        self.applied_propositions = outer_applications;
        self.universal_binders = outer_binders;
        let mut formed = formed?;
        if let MathematicalPredicateBody::Proposition(proposition) = formed {
            formed = MathematicalPredicateBody::Proposition(records.iter().rev().fold(
                proposition,
                |body, &(_, binder, _, carrier)| Proposition::Universal {
                    carrier,
                    binder,
                    body: Box::new(body),
                },
            ));
        }
        let parameters = formal_inputs.validate_body(id, &formed)?;
        let type_parameters = formal_inputs.type_parameter_ordinals();
        let output = self
            .predicate_definitions
            .get_mut(definition_index)
            .ok_or_else(|| foreign(id, "mathematical predicate has no declaration output slot"))?;
        if let Some(retained) = output {
            if retained.symbol != definition.symbol
                || retained.parameters != parameters
                || retained.type_parameters != type_parameters
                || retained.body != formed
            {
                return Err(foreign(
                    id,
                    "mathematical definition has inconsistent formal meaning",
                ));
            }
        } else {
            *output = Some(crate::read::PredicateDefinition {
                symbol: definition.symbol,
                diagnostic: id,
                parameters,
                type_parameters,
                body: formed,
            });
        }
        Ok(body)
    }

    /// The binders and the body of a for-every definition: a definition with
    /// no static binders whose body is a dependent arrow over values of
    /// named data, `let agree(x: D, y: D): |proof|::Type<0> = (n: E) -> P`.
    /// The dependent arrow of `IsMere` ranges over a type parameter instead.
    pub(in crate::read) fn universal_definition(
        &self,
        definition: &MathematicalDefinition,
    ) -> Option<(
        Vec<crate::source_state::mathematical::MathematicalParameter>,
        ExpressionHandle,
    )> {
        let typed = self.typed;
        if !typed
            .data_type_parameters
            .span_or_empty(definition.binders)
            .is_empty()
            || self.predicate_result(definition) != Some(FixedCoreDeclaration::Type)
        {
            return None;
        }
        let MathematicalBody::DependentArrow { binders, body } = &definition.body else {
            return None;
        };
        let arrow_binders: Vec<_> = typed
            .mathematical_parameters(*binders)
            .iter()
            .cloned()
            .collect();
        let over_data = |binder: &crate::source_state::mathematical::MathematicalParameter| {
            let MathematicalType::Ordinary(reference) = typed.mathematical_type(binder.ty) else {
                return false;
            };
            let TypeReferenceNode::Named { symbol, .. } =
                typed.type_reference_table.type_reference(*reference)
            else {
                return false;
            };
            typed.symbols.symbols().nodes().is_valid(*symbol)
                && typed.symbols.get(*symbol).kind != symbols::SymbolKind::TypeParameter
        };
        (!arrow_binders.is_empty() && arrow_binders.iter().all(over_data))
            .then_some((arrow_binders, *body))
    }

    /// A for-every definition applied in a clause: its body read with the
    /// written arguments for its formals, as a named proposition's formula
    /// is, and its binder named by a place no formal occupies.
    fn universal_application(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        call: &TableCallExpression,
        definition: &MathematicalDefinition,
        binders: &[crate::source_state::mathematical::MathematicalParameter],
        body: ExpressionHandle,
    ) -> Checked<MathematicalPredicateBody> {
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let no_span = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let typed = self.typed;
        if !call.machine_arguments.is_empty() {
            return Err(crate::reject(
                id,
                no_span,
                "for-every definition takes no static arguments",
            ));
        }
        if call.receiver.is_valid() {
            return Err(crate::reject(
                id,
                no_span,
                "for-every definition cannot be called with a receiver",
            ));
        }
        if !call.evidence_arguments.is_empty() {
            return Err(unserved(
                "for-every definition applied with an evidence argument",
            ));
        }
        let parameters = typed.mathematical_parameters(definition.parameters);
        let arguments = typed.expression_table.expression_handles(call.arguments);
        if parameters.len() != definition.parameters.len()
            || arguments.len() != call.arguments.len()
        {
            return Err(foreign(id, "for-every definition span is out of bounds"));
        }
        if parameters.len() != arguments.len() {
            return Err(crate::reject(
                id,
                no_span,
                "for-every definition applied to the wrong number of arguments",
            ));
        }
        if self
            .applied_propositions
            .iter()
            .any(|applied| applied.declaration == Some(definition.symbol))
        {
            return Err(unserved("recursive for-every definition"));
        }
        let mut bound = Vec::with_capacity(binders.len());
        for (position, binder) in binders.iter().enumerate() {
            let MathematicalType::Ordinary(reference) = typed.mathematical_type(binder.ty) else {
                return Err(foreign(
                    id,
                    "for-every definition binder lost its verified ordinary type",
                ));
            };
            let value_type = self.value_type(id, *reference)?;
            let crate::body::ValueType::Record(carrier, _, _) = value_type else {
                return Err(unserved(
                    "for-every definition over a value other than data",
                ));
            };
            let depth = u64::try_from(self.universal_binders.len() + position)
                .map_err(|_| foreign(id, "for-every binder depth"))?;
            let place = semantic_vocabulary::PlaceId::new(UNIVERSAL_BINDER_PLACE - depth)
                .ok_or_else(|| foreign(id, "for-every binder place"))?;
            bound.push((binder.symbol, place, value_type, carrier));
        }
        self.applied_propositions
            .push(crate::read::contracts::AppliedProposition {
                declaration: Some(definition.symbol),
                argument_owner: Some(scope.owner),
                arguments: parameters
                    .iter()
                    .zip(arguments)
                    .map(|(parameter, &argument)| (parameter.symbol, argument))
                    .collect(),
            });
        let depth = self.universal_binders.len();
        self.universal_binders.extend(
            bound
                .iter()
                .map(|&(symbol, place, value_type, _)| (symbol, place, value_type)),
        );
        let read = self.clause(id, scope, body);
        self.universal_binders.truncate(depth);
        self.applied_propositions.pop();
        let body = bound
            .iter()
            .rev()
            .fold(read?, |body, &(_, place, _, carrier)| {
                Proposition::Universal {
                    carrier,
                    binder: place,
                    body: Box::new(body),
                }
            });
        Ok(MathematicalPredicateBody::Proposition(body))
    }

    /// The place a clause names a binder of a for-every definition by.
    pub(in crate::read) fn universal_binder(
        &self,
        symbol: SymbolHandle,
    ) -> Option<(semantic_vocabulary::PlaceId, crate::body::ValueType)> {
        self.universal_binders
            .iter()
            .rev()
            .find(|(bound, _, _)| *bound == symbol)
            .map(|&(_, place, value_type)| (place, value_type))
    }

    /// The level, value, and type binders of a definition, in declared order.
    pub(in crate::read) fn definition_binders(
        &self,
        id: MachineId,
        definition: &MathematicalDefinition,
    ) -> Checked<Vec<DefinitionBinder>> {
        use crate::source_state::data::TypeParameterKind;
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let typed = self.typed;
        let declared = typed.data_type_parameters.span_or_empty(definition.binders);
        let mut binders = Vec::with_capacity(declared.len());
        let mut level_binders = Vec::new();
        for binder in declared.iter() {
            match binder.kind {
                TypeParameterKind::Type => binders.push(DefinitionBinder::Type(binder.symbol)),
                TypeParameterKind::Value { type_reference }
                | TypeParameterKind::Const { type_reference } => {
                    if is_level_type_reference(typed, type_reference) {
                        level_binders.push(binder.symbol);
                        binders.push(DefinitionBinder::Level(binder.symbol));
                    } else if type_reference_sort_with_levels(typed, type_reference, &level_binders)
                        == Some(FixedCoreDeclaration::Type)
                    {
                        binders.push(DefinitionBinder::Type(binder.symbol));
                    } else {
                        binders.push(DefinitionBinder::Value(
                            binder.symbol,
                            self.scalar_type(id, type_reference)?,
                        ));
                    }
                }
                _ => {
                    return Err(unserved(
                        "open mathematical predicate declaration over an unsupported binder",
                    ));
                }
            }
        }
        Ok(binders)
    }

    fn definition_level_binders(
        &self,
        definition: &MathematicalDefinition,
    ) -> impl Iterator<Item = SymbolHandle> {
        use crate::source_state::data::TypeParameterKind;
        self.typed
            .data_type_parameters
            .span_or_empty(definition.binders)
            .iter()
            .filter_map(|binder| match binder.kind {
                TypeParameterKind::Value { type_reference }
                | TypeParameterKind::Const { type_reference }
                    if is_level_type_reference(self.typed, type_reference) =>
                {
                    Some(binder.symbol)
                }
                _ => None,
            })
    }

    /// A closed definition can be the only user of an imported inductive
    /// type and its operations. Read them before the signature is frozen,
    /// just as we do for the dependencies of proof machines.
    pub(crate) fn read_definition_inputs(
        &mut self,
        id: MachineId,
        definition: &MathematicalDefinition,
    ) -> Checked<()> {
        use crate::source_state::references::{TypeReferenceInputs, visit_expression};
        let MathematicalBody::Definition(body) = definition.body else {
            return Ok(());
        };
        if !definition.binders.is_empty() {
            return Ok(());
        }
        let typed = self.typed;
        for parameter in typed.mathematical_parameters(definition.parameters).iter() {
            if let MathematicalType::Ordinary(reference) = typed.mathematical_type(parameter.ty)
                && self.proof_only_type(*reference)
                && matches!(
                    typed.type_reference_table.type_reference(*reference),
                    TypeReferenceNode::Named { .. }
                )
            {
                self.value_type(id, *reference)?;
            }
        }
        let mut inputs = TypeReferenceInputs::default();
        visit_expression(typed, &mut inputs, body);
        for expression in inputs.expressions {
            if let Some(call) = typed.expression_table.call_node(expression)
                && let Some(machine) = self.called_machine(call)
                && !self.is_generic_template(machine)
                && self.proof_machine(machine)
            {
                self.mathematical_root(machine.symbol)?;
            }
        }
        Ok(())
    }

    /// Only a closed level-zero sort can be checked as a scalar predicate.
    /// Check a universe-polymorphic definition in the kernel under its own
    /// level binders, including when its result is written at a fixed level.
    pub(crate) fn kernel_mathematical_definition(
        &self,
        definition: &MathematicalDefinition,
    ) -> bool {
        self.definition_level_binders(definition).next().is_some()
            || mathematical_sort_with_levels(self.typed, definition.result, &[]).is_none()
            || self.kernel_term_proposition(definition)
    }

    pub(crate) fn predicate_result(
        &self,
        definition: &MathematicalDefinition,
    ) -> Option<FixedCoreDeclaration> {
        let levels = self
            .definition_level_binders(definition)
            .collect::<Vec<_>>();
        mathematical_sort_with_levels(self.typed, definition.result, &levels)
    }
}

#[cfg(test)]
mod address_context_tests {
    use super::*;
    use crate::body::ValueType;
    use crate::read::Slot;
    use crate::source_state::TypedTrees;
    use crate::source_state::expression::BinaryOperator;
    use crate::source_state::expression::{TableBinaryExpression, TableNamePath};
    use crate::source_state::mathematical::{MathematicalParameter, MathematicalType};
    use crate::source_symbols::{
        SymbolTableBuilder, builtin_function_symbols, builtin_type_member_symbols,
        builtin_type_symbols, fixed_core_declaration_symbols,
    };
    use numeric_literals::IntegerLiteral;
    use numeric_literals::{IntegerLanding, IntegerRadix, LandedIntegerType};
    use semantic_vocabulary::{ClosedIntegerType, IntegerSign, ScalarAddressModel, ValueId};
    use semantic_vocabulary::{IntegerMathLiteral, IntegerMathTerm, IntegerValue, ScalarType};
    use symbols::{
        BuiltinFunction, BuiltinTypeAtom, FixedCoreDeclaration, SymbolKind, SymbolNameRef,
    };

    fn fixture() -> (
        TypedTrees,
        [SymbolHandle; 2],
        ExpressionHandle,
        ExpressionHandle,
    ) {
        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols()
                .into_iter()
                .chain(builtin_function_symbols())
                .chain(fixed_core_declaration_symbols())
                .chain([
                    (
                        SymbolKind::MathematicalDefinition,
                        SymbolNameRef::Static("within"),
                    ),
                    (
                        SymbolKind::MathematicalDefinition,
                        SymbolNameRef::Static("outer"),
                    ),
                    (SymbolKind::Machine, SymbolNameRef::Static("caller")),
                ]),
        );
        let first = u32::try_from(
            symbols::BUILTIN_TYPE_COUNT + BuiltinFunction::COUNT + FixedCoreDeclaration::COUNT,
        )
        .unwrap();
        let inner = children.handle_at(first);
        let outer = children.handle_at(first + 1);
        let caller = children.handle_at(first + 2);
        let address_symbol =
            children.handle_at(u32::try_from(BuiltinTypeAtom::Address.ordinal()).unwrap());
        let bound = builder
            .insert_children(
                address_symbol,
                builtin_type_member_symbols(BuiltinTypeAtom::Address),
            )
            .start();
        let parameters = [inner, outer, caller].map(|owner| {
            let rows = builder.insert_children(
                owner,
                [
                    (SymbolKind::Parameter, SymbolNameRef::Static("base")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("length")),
                ],
            );
            [rows.handle_at(0), rows.handle_at(1)]
        });
        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let address = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: address_symbol,
            name: "address".into(),
        });
        let count_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::U64)
            .unwrap();
        let count = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: count_symbol,
            name: "u64".into(),
        });
        let address_type = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(address));
        let count_type = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(count));
        let zero = typed
            .expression_table
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
        let zero_type = typed
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(zero));
        let arguments = typed
            .type_reference_table
            .insert_type_reference_handles([zero_type]);
        let strict_symbol = typed
            .symbols
            .fixed_core_declaration_symbol(FixedCoreDeclaration::Strict)
            .unwrap();
        let strict = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: strict_symbol,
                base_name: "core::Strict".into(),
                lifetime_arguments: Vec::new(),
                arguments,
            });
        let result = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(strict));
        fn name(typed: &mut TypedTrees, symbol: SymbolHandle, spelling: &str) -> ExpressionHandle {
            let mut members = Default::default();
            typed
                .expression_table
                .push_name_path_member(&mut members, spelling.into());
            typed
                .expression_table
                .insert(ExpressionNode::Name(TableNamePath {
                    symbol,
                    head_symbol: symbol,
                    members,
                    ..Default::default()
                }))
        }
        fn call(
            typed: &mut TypedTrees,
            target: SymbolHandle,
            actuals: &[ExpressionHandle],
        ) -> ExpressionHandle {
            let arguments = typed
                .expression_table
                .insert_expression_handles(actuals.iter().copied());
            let target_name = typed.symbols.name(target).into();
            typed
                .expression_table
                .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                    target_symbol: target,
                    target: target_name,
                    arguments,
                    ..Default::default()
                })))
        }
        let bound = name(&mut typed, bound, "Bound");
        let embed = typed
            .symbols
            .builtin_function_symbol(BuiltinFunction::IntegerEmbed)
            .unwrap();
        let base = name(&mut typed, parameters[0][0], "base");
        let length = name(&mut typed, parameters[0][1], "length");
        let base = call(&mut typed, embed, &[base]);
        let length = call(&mut typed, embed, &[length]);
        let endpoint =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    left: base,
                    operator: BinaryOperator::Add,
                    right: length,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));
        let body = typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                left: endpoint,
                operator: BinaryOperator::LessOrEqual,
                right: bound,
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
            }));
        let base = name(&mut typed, parameters[1][0], "base");
        let length = name(&mut typed, parameters[1][1], "length");
        let outer_body = call(&mut typed, inner, &[base, length]);
        for (symbol, inputs, expression) in [
            (inner, parameters[0], body),
            (outer, parameters[1], outer_body),
        ] {
            let parameters = typed.mathematical_parameters.insert_many([
                MathematicalParameter {
                    symbol: inputs[0],
                    name: "base".into(),
                    ty: address_type,
                    ..Default::default()
                },
                MathematicalParameter {
                    symbol: inputs[1],
                    name: "length".into(),
                    ty: count_type,
                    ..Default::default()
                },
            ]);
            typed.push_mathematical_definition(MathematicalDefinition {
                symbol,
                name: typed.symbols.name(symbol).into(),
                parameters,
                result,
                body: MathematicalBody::Definition(expression),
                ..Default::default()
            });
        }
        let base = name(&mut typed, parameters[2][0], "base");
        let length = name(&mut typed, parameters[2][1], "length");
        let application = call(&mut typed, outer, &[base, length]);
        (typed, parameters[2], application, bound)
    }

    fn expected_predicate(address: semantic_vocabulary::IntegerType) -> Proposition {
        Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::Add(
                Box::new(IntegerMathTerm::MathValue {
                    source_type: address,
                    value: ValueId::new(1).unwrap(),
                }),
                Box::new(IntegerMathTerm::MathValue {
                    source_type: semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 64)
                        .unwrap(),
                    value: ValueId::new(2).unwrap(),
                }),
            ),
            IntegerMathTerm::literal(IntegerValue::Unsigned(1_u128 << address.bits().unwrap())),
        )
    }

    #[test]
    fn ordinary_address_predicates_keep_their_context_through_nested_definitions() {
        let (typed, inputs, application, _) = fixture();
        let id = MachineId::new(1).unwrap();
        let slots = inputs
            .into_iter()
            .zip([
                ScalarType::Integer(
                    semantic_vocabulary::IntegerType::supported_address_representation(),
                ),
                ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                ),
            ])
            .map(|(symbol, scalar)| Slot {
                symbol,
                value_type: ValueType::plain(scalar),
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            })
            .collect::<Vec<_>>();
        let values = [ValueId::new(1), ValueId::new(2)];
        let scope = ClauseScope {
            slots: &slots,
            values: &values,
            bound: &[],
            owner: SymbolHandle::invalid(),
            result: ResultTerm::Absent("entry"),
            subject: None,
            formal_fields: true,
            logical: None,
        };
        let mut program = Program::new(&typed, false);
        let proposition = program.clause(id, &scope, application).unwrap();
        assert_eq!(
            proposition,
            expected_predicate(
                semantic_vocabulary::IntegerType::supported_address_representation()
            )
        );
        assert_eq!(
            program
                .predicate_definitions
                .iter()
                .filter(|row| row.is_some())
                .count(),
            2
        );
        assert!(program.symbols.is_empty());
    }

    #[test]
    fn callable_premises_preserve_the_exact_magnitude_of_proof_literals() {
        let (mut typed, _, _, _) = fixture();
        let term = |typed: &mut TypedTrees, literal| {
            let expression = typed
                .expression_table
                .insert(ExpressionNode::Integer(literal));
            let id = MachineId::new(1).unwrap();
            let inputs = MathematicalInputs::empty();
            let scope = ClauseScope {
                slots: &[],
                values: &[],
                bound: &[],
                owner: SymbolHandle::invalid(),
                result: ResultTerm::Absent("entry"),
                subject: None,
                formal_fields: true,
                logical: Some(inputs.scope(id, MathematicalAddressContext::Ordinary, &[])),
            };
            Program::new(typed, false)
                .clause_term(id, &scope, expression, ClauseUse::Integer)
                .and_then(|term| term.integer(id))
        };
        let bound =
            IntegerLiteral::from_parts(false, IntegerRadix::Decimal, "18446744073709551616")
                .unwrap();
        assert_eq!(
            term(&mut typed, bound).unwrap(),
            IntegerMathTerm::literal(IntegerValue::Unsigned(1u128 << 64))
        );

        let maximum = IntegerLiteral::from_parts(
            true,
            IntegerRadix::Hexadecimal,
            "ffffffffffffffffffffffffffffffff",
        )
        .unwrap();
        assert_eq!(
            term(&mut typed, maximum).unwrap(),
            IntegerMathTerm::IntegerLiteral(IntegerMathLiteral::new(true, u128::MAX).unwrap())
        );
        let too_wide = IntegerLiteral::from_parts(
            false,
            IntegerRadix::Hexadecimal,
            "100000000000000000000000000000000",
        )
        .unwrap();
        assert!(
            term(&mut typed, too_wide)
                .unwrap_err()
                .detail
                .contains("magnitude exceeds 128 bits")
        );

        let typed_literal = IntegerLiteral::from_value(1).with_landing(IntegerLanding {
            landed_type: LandedIntegerType::U8,
            domain: numerics::arithmetic::ArithmeticDomain::Exact,
        });
        assert!(
            term(&mut typed, typed_literal)
                .unwrap_err()
                .detail
                .contains("typed literal in a mathematical term without embed")
        );
    }

    #[test]
    fn binding_address_scalars_and_bound_only_terms_require_the_actual_model() {
        let (typed, caller_parameters, application, bound) = fixture();
        let id = MachineId::new(1).unwrap();
        let address_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Address)
            .unwrap();
        let mut typed = typed;
        let reference = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: address_symbol,
            name: "address".into(),
        });
        // Distinct 32-bit fixture facts make accidental use of the ordinary
        // 64-bit carrier observable. They provide no native target authority.
        let model = ScalarAddressModel {
            target: "test-address-model".into(),
            carrier: ClosedIntegerType::address(32).unwrap(),
            semantics_version: 1,
            commitment: [7; 32],
        };
        let mut malformed = Vec::new();
        let mut invalid = model.clone();
        invalid.carrier = ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        malformed.push(invalid);
        let mut invalid = model.clone();
        invalid.semantics_version = 0;
        malformed.push(invalid);
        let mut invalid = model.clone();
        invalid.commitment = [0; 32];
        malformed.push(invalid);
        for supplied in std::iter::once(None).chain(malformed.iter().map(Some)) {
            let context = MathematicalAddressContext::Binding(supplied);
            assert!(crate::read::logical::scalar_type(&typed, id, reference, context).is_err());
            let inputs = MathematicalInputs::empty();
            let scope = ClauseScope {
                slots: &[],
                values: &[],
                bound: &[],
                owner: SymbolHandle::invalid(),
                result: ResultTerm::Absent("entry"),
                subject: None,
                formal_fields: true,
                logical: Some(inputs.scope(id, context, &[])),
            };
            let mut program = Program::new(&typed, false);
            let refusal = program
                .clause_term(id, &scope, bound, ClauseUse::Integer)
                .and_then(|term| term.integer(id))
                .unwrap_err();
            assert!(
                refusal
                    .detail
                    .contains("address without its binding's mathematical model")
            );
        }
        let context = MathematicalAddressContext::Binding(Some(&model));
        assert_eq!(
            crate::read::logical::scalar_type(&typed, id, reference, context).unwrap(),
            ScalarType::Integer(model.carrier.as_checking())
        );
        let inputs = MathematicalInputs::empty();
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: SymbolHandle::invalid(),
            result: ResultTerm::Absent("entry"),
            subject: None,
            formal_fields: true,
            logical: Some(inputs.scope(id, context, &[])),
        };
        let mut program = Program::new(&typed, false);
        assert_eq!(
            program
                .clause_term(id, &scope, bound, ClauseUse::Integer)
                .and_then(|term| term.integer(id))
                .unwrap(),
            IntegerMathTerm::literal(IntegerValue::Unsigned(1_u128 << 32))
        );
        assert!(program.symbols.is_empty());

        let source_parameters =
            typed.mathematical_parameters(typed.mathematical_definitions()[0].parameters);
        let parameters = source_parameters
            .iter()
            .zip(caller_parameters)
            .map(|(formal, symbol)| MathematicalParameter {
                symbol,
                ..formal.clone()
            })
            .collect::<Vec<_>>();
        let inputs =
            MathematicalInputs::new(&typed, id, parameters.as_slice().into(), context).unwrap();
        let scope = ClauseScope {
            logical: Some(inputs.scope(id, context, &[])),
            ..scope
        };
        let mut program = Program::new(&typed, false);
        assert_eq!(
            program.clause(id, &scope, application).unwrap(),
            expected_predicate(model.carrier.as_checking())
        );
        assert!(program.symbols.is_empty());
    }

    #[test]
    fn mathematical_definition_classifies_handoff_violations_and_unsupported() {
        use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported, Violation};

        let (typed, _, _, _) = fixture();
        let id = MachineId::new(1).unwrap();
        let inputs = MathematicalInputs::empty();
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: SymbolHandle::invalid(),
            result: ResultTerm::Absent("entry"),
            subject: None,
            formal_fields: true,
            logical: Some(inputs.scope(id, MathematicalAddressContext::Ordinary, &[])),
        };
        let within_symbol = typed.mathematical_definitions()[0].symbol;

        // Out-of-bounds definition index reports ForeignIdentity.
        let mut program = Program::new(&typed, false);
        assert_eq!(
            program
                .mathematical_predicate_definition(
                    id,
                    99,
                    MathematicalAddressContext::Ordinary,
                    &[]
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // Invalid codomain handle reports ForeignIdentity.
        assert_eq!(
            program
                .read_mathematical_codomain_proposition(
                    id,
                    &scope,
                    crate::source_state::mathematical::MathematicalTypeHandle::invalid(),
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // Recursive predicate unfolding stays honestly Unsupported.
        assert_eq!(
            program
                .mathematical_predicate_definition(
                    id,
                    0,
                    MathematicalAddressContext::Ordinary,
                    &[within_symbol],
                )
                .unwrap_err()
                .reason,
            Unsupported
        );

        // Wrong argument count and suspend/block acknowledgement reject as Violation.
        let wrong_arity_call = TableCallExpression {
            target_symbol: within_symbol,
            target: "within".into(),
            ..Default::default()
        };
        assert_eq!(
            program
                .applied_definition(id, &scope, &wrong_arity_call)
                .unwrap_err()
                .reason,
            Violation
        );

        let mut blocking_call = TableCallExpression {
            target_symbol: within_symbol,
            target: "within".into(),
            ..Default::default()
        };
        blocking_call.operational_acknowledgement.block_modality =
            language_core::OperationalModality::May;
        assert_eq!(
            program
                .applied_definition(id, &scope, &blocking_call)
                .unwrap_err()
                .reason,
            Violation
        );

        // Unexpected static arguments on a binderless mathematical definition reject as Violation.
        let static_arg_call = TableCallExpression {
            target_symbol: within_symbol,
            target: "within".into(),
            machine_arguments: vec![Default::default()].into(),
            ..Default::default()
        };
        assert_eq!(
            program
                .applied_definition(id, &scope, &static_arg_call)
                .unwrap_err()
                .reason,
            Violation
        );

        // Conflicting special-operation tag on a mathematical definition call reports ForeignIdentity.
        let conflicting_call = TableCallExpression {
            target_symbol: within_symbol,
            target: "within".into(),
            static_machine_parameter: within_symbol,
            ..Default::default()
        };
        assert_eq!(
            program
                .applied_definition(id, &scope, &conflicting_call)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
    }

    #[test]
    fn evidence_codomain_lowers_record_arguments_generic_type_binders_and_rejects_violations() {
        use crate::source_state::data::{
            DataDefinition, DataField, DataMember, TypeParameter, TypeParameterKind,
        };
        use crate::source_state::expression::{
            MemberSelection, NamePath, StaticMachineArgument, TableMemberExpression,
        };
        use crate::source_state::name::Identifier;
        use terminal_check_tables::RefusalReason::Violation;

        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols()
                .into_iter()
                .chain(builtin_function_symbols())
                .chain(fixed_core_declaration_symbols())
                .chain([
                    (SymbolKind::Data, SymbolNameRef::Static("Pair")),
                    (SymbolKind::Field, SymbolNameRef::Static("x")),
                    (SymbolKind::Field, SymbolNameRef::Static("y")),
                    (
                        SymbolKind::MathematicalDefinition,
                        SymbolNameRef::Static("eq_pair"),
                    ),
                    (SymbolKind::Parameter, SymbolNameRef::Static("q")),
                    (
                        SymbolKind::MathematicalDefinition,
                        SymbolNameRef::Static("eq_gen"),
                    ),
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("u")),
                    (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("a")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("b")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("witness")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("p")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("lhs")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("rhs")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("wrap_lhs")),
                ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let base =
            symbols::BUILTIN_TYPE_COUNT + BuiltinFunction::COUNT + FixedCoreDeclaration::COUNT;
        let pair_sym = handles[base];
        let pair_x = handles[base + 1];
        let pair_y = handles[base + 2];
        let eq_pair_sym = handles[base + 3];
        let param_q = handles[base + 4];
        let eq_gen_sym = handles[base + 5];
        let level_u = handles[base + 6];
        let type_t = handles[base + 7];
        let param_a = handles[base + 8];
        let param_b = handles[base + 9];
        let param_witness = handles[base + 10];
        let caller_p = handles[base + 11];
        let caller_lhs = handles[base + 12];
        let caller_rhs = handles[base + 13];
        let caller_wrap = handles[base + 14];

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let u32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(
                numerics::integer_carrier::FixedInteger::unsigned(32),
            ))
            .unwrap();
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let pair_members = typed.data_members.insert_many([
            DataMember::Field(DataField {
                symbol: pair_x,
                name: Identifier::generated("x"),
                type_reference: u32_ref,
                relevance: language_core::BindingRelevance::Relevant,
                ..Default::default()
            }),
            DataMember::Field(DataField {
                symbol: pair_y,
                name: Identifier::generated("y"),
                type_reference: u32_ref,
                relevance: language_core::BindingRelevance::Relevant,
                ..Default::default()
            }),
        ]);
        typed.push_data_definition(DataDefinition {
            symbol: pair_sym,
            name: Identifier::generated("Pair"),
            members: pair_members,
            ..Default::default()
        });
        let pair_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: pair_sym,
            name: Identifier::generated("Pair"),
        });

        let zero = typed
            .expression_table
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
        let zero_type = typed
            .type_reference_table
            .insert(TypeReferenceNode::ConstExpression(zero));
        let zero_args = typed
            .type_reference_table
            .insert_type_reference_handles([zero_type]);
        let strict_symbol = typed
            .symbols
            .fixed_core_declaration_symbol(FixedCoreDeclaration::Strict)
            .unwrap();
        let level_symbol = typed
            .symbols
            .fixed_core_declaration_symbol(FixedCoreDeclaration::Level)
            .unwrap();
        let strict_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: strict_symbol,
                base_name: Identifier::generated("core::Strict"),
                lifetime_arguments: Vec::new(),
                arguments: zero_args,
            });
        let strict_math = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(strict_ref));
        let level_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: level_symbol,
            name: Identifier::generated("core::Level"),
        });
        let u32_math = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(u32_ref));
        let pair_math = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(pair_ref));
        let t_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: type_t,
            name: Identifier::generated("T"),
        });
        let t_math = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(t_ref));

        let name_expr = |typed: &mut TypedTrees, symbol, text: &str| {
            typed.expression_table.insert_name_path(&NamePath::resolved(
                vec![Identifier::generated(text)],
                symbol,
                symbol,
            ))
        };

        // `let eq_pair(q: Pair): Strict<0> = q.x == q.y;`
        let q1 = name_expr(&mut typed, param_q, "q");
        let q2 = name_expr(&mut typed, param_q, "q");
        let qx = typed
            .expression_table
            .insert(ExpressionNode::Member(TableMemberExpression {
                receiver: q1,
                selection: MemberSelection::Field(pair_x),
                member: Identifier::generated("x"),
                case_variant: None,
            }));
        let qy = typed
            .expression_table
            .insert(ExpressionNode::Member(TableMemberExpression {
                receiver: q2,
                selection: MemberSelection::Field(pair_y),
                member: Identifier::generated("y"),
                case_variant: None,
            }));
        let eq_pair_body =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::Equal,
                    left: qx,
                    right: qy,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));
        let eq_pair_params = typed
            .mathematical_parameters
            .insert_many([MathematicalParameter {
                symbol: param_q,
                name: Identifier::generated("q"),
                relevance: language_core::BindingRelevance::Relevant,
                ty: pair_math,
            }]);
        typed.push_mathematical_definition(MathematicalDefinition {
            symbol: eq_pair_sym,
            name: Identifier::generated("eq_pair"),
            parameters: eq_pair_params,
            result: strict_math,
            body: MathematicalBody::Definition(eq_pair_body),
            ..Default::default()
        });

        // `let eq_gen<u: Level, T>(a: u32, b: u32, witness: T): Strict<0> = a == b;`
        let a_expr = name_expr(&mut typed, param_a, "a");
        let b_expr = name_expr(&mut typed, param_b, "b");
        let eq_gen_body =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::Equal,
                    left: a_expr,
                    right: b_expr,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));
        let eq_gen_binders = typed.data_type_parameters.insert_many([
            TypeParameter {
                symbol: level_u,
                name: Identifier::generated("u"),
                kind: TypeParameterKind::Const {
                    type_reference: level_ref,
                },
                ..Default::default()
            },
            TypeParameter {
                symbol: type_t,
                name: Identifier::generated("T"),
                kind: TypeParameterKind::Type,
                ..Default::default()
            },
        ]);
        let eq_gen_params = typed.mathematical_parameters.insert_many([
            MathematicalParameter {
                symbol: param_a,
                name: Identifier::generated("a"),
                relevance: language_core::BindingRelevance::Relevant,
                ty: u32_math,
            },
            MathematicalParameter {
                symbol: param_b,
                name: Identifier::generated("b"),
                relevance: language_core::BindingRelevance::Relevant,
                ty: u32_math,
            },
            MathematicalParameter {
                symbol: param_witness,
                name: Identifier::generated("witness"),
                relevance: language_core::BindingRelevance::Relevant,
                ty: t_math,
            },
        ]);
        typed.push_mathematical_definition(MathematicalDefinition {
            symbol: eq_gen_sym,
            name: Identifier::generated("eq_gen"),
            binders: eq_gen_binders,
            parameters: eq_gen_params,
            result: strict_math,
            body: MathematicalBody::Definition(eq_gen_body),
            ..Default::default()
        });

        // Build codomain types:
        // 1) `eq_pair(p)` (record argument)
        let eq_pair_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: eq_pair_sym,
            name: Identifier::generated("eq_pair"),
        });
        let eq_pair_callee = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(eq_pair_ref));
        let p_arg = name_expr(&mut typed, caller_p, "p");
        let eq_pair_args = typed.expression_table.insert_expression_handles([p_arg]);
        let eq_pair_codomain = typed
            .mathematical_types
            .insert(MathematicalType::Application {
                callee: eq_pair_callee,
                arguments: eq_pair_args,
            });

        // 2) `eq_gen::<u32>(lhs, rhs, lhs)` and `eq_gen::<Pair>(lhs, rhs, p)`
        let u32_static_args = typed
            .type_reference_table
            .insert_type_reference_handles([u32_ref]);
        let pair_static_args = typed
            .type_reference_table
            .insert_type_reference_handles([pair_ref]);
        let eq_gen_u32_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: eq_gen_sym,
                base_name: Identifier::generated("eq_gen"),
                lifetime_arguments: Vec::new(),
                arguments: u32_static_args,
            });
        let eq_gen_pair_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: eq_gen_sym,
                base_name: Identifier::generated("eq_gen"),
                lifetime_arguments: Vec::new(),
                arguments: pair_static_args,
            });
        let eq_gen_u32_callee = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(eq_gen_u32_ref));
        let eq_gen_pair_callee = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(eq_gen_pair_ref));
        let lhs_arg = name_expr(&mut typed, caller_lhs, "lhs");
        let rhs_arg = name_expr(&mut typed, caller_rhs, "rhs");
        let wrap_arg = name_expr(&mut typed, caller_wrap, "wrap_lhs");
        let gen_args = typed
            .expression_table
            .insert_expression_handles([lhs_arg, rhs_arg, lhs_arg]);
        let gen_pair_args = typed
            .expression_table
            .insert_expression_handles([lhs_arg, rhs_arg, p_arg]);
        let eq_gen_codomain = typed
            .mathematical_types
            .insert(MathematicalType::Application {
                callee: eq_gen_u32_callee,
                arguments: gen_args,
            });
        let eq_gen_pair_codomain = typed
            .mathematical_types
            .insert(MathematicalType::Application {
                callee: eq_gen_pair_callee,
                arguments: gen_pair_args,
            });
        // Negative twin: unexpected static args on binderless `eq_pair::<u32>(p)` -> Violation.
        let bad_static_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: eq_pair_sym,
                base_name: Identifier::generated("eq_pair"),
                lifetime_arguments: Vec::new(),
                arguments: u32_static_args,
            });
        let bad_static_callee = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(bad_static_ref));
        let bad_static_codomain = typed
            .mathematical_types
            .insert(MathematicalType::Application {
                callee: bad_static_callee,
                arguments: eq_pair_args,
            });
        // Negative twin: policy-qualified scalar passed to plain `u32` -> Violation.
        let qual_args = typed
            .expression_table
            .insert_expression_handles([wrap_arg, rhs_arg, lhs_arg]);
        let qual_codomain = typed
            .mathematical_types
            .insert(MathematicalType::Application {
                callee: eq_gen_u32_callee,
                arguments: qual_args,
            });

        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        let pair_ty = program.value_type(id, pair_ref).unwrap();
        let u32_scalar = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        );
        let wrap_qual = crate::body::Qualification {
            policy: Some(crate::body::Policy::Wrapping),
            ..crate::body::Qualification::NONE
        };
        let slots = [
            Slot {
                symbol: caller_p,
                value_type: pair_ty,
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
            Slot {
                symbol: caller_wrap,
                value_type: ValueType::Scalar(u32_scalar, wrap_qual),
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
        ];
        let values = [None, Some(ValueId::new(3).unwrap())];
        let bound = [
            (
                caller_lhs,
                semantic_vocabulary::ScalarTerm::value(ValueId::new(1).unwrap(), u32_scalar),
            ),
            (
                caller_rhs,
                semantic_vocabulary::ScalarTerm::value(ValueId::new(2).unwrap(), u32_scalar),
            ),
        ];
        let scope = ClauseScope {
            slots: &slots,
            values: &values,
            bound: &bound,
            owner: root,
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: true,
            logical: None,
        };

        // Positive twin 1: `eq_pair(p)` unfolds record fields cleanly in evidence codomain.
        let pair_prop = program
            .read_mathematical_codomain_proposition(id, &scope, eq_pair_codomain)
            .expect("record argument in mathematical evidence codomain must unfold cleanly");
        assert!(matches!(pair_prop, Proposition::Equal(_, _)));

        // Positive twin 2: `eq_gen::<u32>(lhs, rhs, lhs)` and `eq_gen::<Pair>(lhs, rhs, p)`
        // bind scalar and record type parameters in evidence codomains and `applied_definition`.
        let gen_prop = program
            .read_mathematical_codomain_proposition(id, &scope, eq_gen_codomain)
            .expect("generic scalar type binder in mathematical evidence codomain must unfold");
        assert!(matches!(gen_prop, Proposition::Equal(_, _)));
        let gen_pair_prop = program
            .read_mathematical_codomain_proposition(id, &scope, eq_gen_pair_codomain)
            .expect("generic record type binder in mathematical evidence codomain must unfold");
        assert!(matches!(gen_pair_prop, Proposition::Equal(_, _)));
        let applied_record_call = TableCallExpression {
            target_symbol: eq_gen_sym,
            arguments: gen_pair_args,
            machine_arguments: Box::new([StaticMachineArgument {
                symbol: pair_sym,
                type_reference: pair_ref,
                ..Default::default()
            }]),
            ..Default::default()
        };
        let applied_record_body = program
            .applied_definition(id, &scope, &applied_record_call)
            .expect("applied_definition must bind Record carrier through DefinitionBinder::Type");
        assert!(matches!(
            applied_record_body,
            MathematicalPredicateBody::Proposition(Proposition::Equal(_, _))
        ));

        // Negative twin 1: unexpected static arg on binderless predicate -> Violation.
        let bad_static_err = program
            .read_mathematical_codomain_proposition(id, &scope, bad_static_codomain)
            .expect_err("extra static argument on binderless codomain predicate must reject");
        assert_eq!(bad_static_err.reason, Violation);

        // Negative twin 2: policy-qualified scalar passed to plain `u32` -> Violation.
        let qual_err = program
            .read_mathematical_codomain_proposition(id, &scope, qual_codomain)
            .expect_err("policy-qualified scalar passed to plain mathematical input must reject");
        assert_eq!(qual_err.reason, Violation);

        // Negative twin 3: receiver on mathematical definition call -> Violation.
        let recv_call = TableCallExpression {
            target_symbol: eq_pair_sym,
            receiver: p_arg,
            arguments: eq_pair_args,
            ..Default::default()
        };
        let recv_err = program
            .applied_definition(id, &scope, &recv_call)
            .expect_err("receiver on mathematical definition call must reject");
        assert_eq!(recv_err.reason, Violation);

        // Negative twin 4: negative universe level literal -> Violation.
        let neg_level_call = TableCallExpression {
            target_symbol: eq_gen_sym,
            arguments: gen_args,
            machine_arguments: Box::new([
                StaticMachineArgument {
                    const_literal: Some(IntegerLiteral::from_value(-1)),
                    ..Default::default()
                },
                StaticMachineArgument {
                    symbol: u32_symbol,
                    type_reference: u32_ref,
                    ..Default::default()
                },
            ]),
            ..Default::default()
        };
        let neg_level_err = program
            .applied_definition(id, &scope, &neg_level_call)
            .expect_err("negative universe level argument must reject as Violation");
        assert_eq!(neg_level_err.reason, Violation);
    }

    #[test]
    fn evidence_codomain_and_non_predicate_results_reject_as_violation() {
        use crate::source_state::TypedTrees;
        use crate::source_state::expression::ExpressionNode;
        use crate::source_state::mathematical::{
            MathematicalBody, MathematicalDefinition, MathematicalType,
        };
        use crate::source_state::name::Identifier;
        use crate::source_state::types::TypeReferenceNode;
        use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
        use numeric_literals::IntegerLiteral;
        use numerics::integer_carrier::FixedInteger;
        use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};
        use terminal_check_tables::RefusalReason::Violation;

        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (
                    SymbolKind::MathematicalDefinition,
                    SymbolNameRef::Static("value_def"),
                ),
                (SymbolKind::Machine, SymbolNameRef::Static("not_math")),
            ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let base = symbols::BUILTIN_TYPE_COUNT;
        let value_def_sym = handles[base];
        let non_math_sym = handles[base + 1];

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let u32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
            .unwrap();

        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let zero_expr = typed
            .expression_table
            .insert(ExpressionNode::Integer(IntegerLiteral::from_value(0)));
        let u32_math = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(u32_ref));
        let non_math_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: non_math_sym,
            name: Identifier::generated("not_math"),
        });
        let non_math_callee = typed
            .mathematical_types
            .insert(MathematicalType::Ordinary(non_math_ref));
        let empty_args = typed.expression_table.insert_expression_handles([]);
        let bad_callee_app = typed
            .mathematical_types
            .insert(MathematicalType::Application {
                callee: non_math_callee,
                arguments: empty_args,
            });

        typed.push_mathematical_definition(MathematicalDefinition {
            symbol: value_def_sym,
            name: Identifier::generated("value_def"),
            binders: arena::HandleSpan::empty(),
            parameters: arena::HandleSpan::empty(),
            result: u32_math,
            body: MathematicalBody::Definition(zero_expr),
            application: None,
            is_public: false,
        });

        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: root,
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: true,
            logical: None,
        };

        // Non-application codomain (`u32`) -> Violation.
        let ord_err = program
            .read_mathematical_codomain_proposition(id, &scope, u32_math)
            .unwrap_err();
        assert_eq!(ord_err.reason, Violation);

        // Application codomain targeting a non-mathematical declaration -> Violation.
        let callee_err = program
            .read_mathematical_codomain_proposition(id, &scope, bad_callee_app)
            .unwrap_err();
        assert_eq!(callee_err.reason, Violation);

        // Non-predicate result sort (`u32` instead of `Strict<0>`/`Type<0>`) -> Violation.
        let sort_err = program
            .mathematical_predicate_definition(id, 0, MathematicalAddressContext::of(&scope), &[])
            .unwrap_err();
        assert_eq!(sort_err.reason, Violation);
    }
}
