// Tracks erased evidence applications across locals, formals, constructors, and identity transfers, recording `Construction` obligations for Stage 06.

use super::super::bodies::SlotScope;
use super::*;
use crate::read::families::{Construction, EvidenceTerm, EvidenceUse};
use syntax_trees::item::{MathematicalDefinitionBody, MathematicalTypeNode};
use syntax_trees::statement::StatementNode;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in super::super) struct Application {
    family: usize,                   // Index into `context.indexed.records`.
    at: Vec<EvidenceTerm>, // Concrete literal or enclosing parameter index for each value index.
    types: Vec<std::sync::Arc<str>>, // Written type-parameter names in declaration order.
}

#[derive(Default)]
pub(in super::super) struct EvidenceScope {
    pub(in super::super) held: Vec<(usize, Application)>, // (local/formal slot index, proved application).
    usage: Option<usize>, // Index into `context.indexed.uses` when active.
}

fn literal(syntax: &SyntaxTrees, expression: ExpressionHandle) -> Option<i128> {
    let ExpressionNode::Integer(value) = syntax.expressions.expression(expression) else {
        return None;
    };
    value.value_u64().map(i128::from)
}

impl EvidenceScope {
    pub(in super::super) fn new(
        context: &mut SideTableContext<'_>,
        id: MachineId,
        machine: &Machine,
        state: &State,
    ) -> Checked<Self> {
        let syntax = context.syntax;
        let mut scope = Self::default();
        if context.indexed.records.is_empty() {
            return Ok(scope);
        }
        let formals = syntax.items.state_parameters(state.parameters);
        let locals = syntax.items.statements(state.statements);
        if !formals.iter().any(|&handle|family(context,syntax.items.state_parameter(handle).type_reference).is_some())
            && !locals.iter().any(|&handle| matches!(syntax.statements.statement(handle), StatementNode::LocalData(local_handle) if family(context, syntax.statements.local_data(*local_handle).type_reference).is_some())){
            return Ok(scope);
        }
        let values = parameters(context, id, machine.type_parameters)?;
        // The evidence laws quantify the machine's original value parameters.
        // A homonymous local or a write cannot stand for that entry value.
        for value in &values {
            if formals.iter().any(|&handle| {
                syntax.items.state_parameter(handle).name.as_str(syntax) == value.name.as_ref()
            }) || locals
                .iter()
                .any(|&handle| match syntax.statements.statement(handle) {
                    StatementNode::LocalData(local_handle) => {
                        syntax
                            .statements
                            .local_data(*local_handle)
                            .name
                            .as_str(syntax)
                            == value.name.as_ref()
                    }
                    StatementNode::Assignment(assignment) => {
                        name(syntax, assignment.target) == Some(value.name.as_ref())
                    }
                    _ => false,
                })
            {
                return Err(unsupported(id, "shadowed or reassigned evidence index"));
            }
        }
        let requires = if values.is_empty() {
            Vec::new()
        } else {
            contracts::indexed_clauses(context, id, &values, None, None, Some((machine, state)))?
        };
        scope.usage = Some(context.indexed.uses.len());
        context.indexed.uses.push(EvidenceUse {
            machine: machine_symbol(id),
            name: std::sync::Arc::from(machine.name.as_str(syntax)),
            parameters: values,
            requires,
            constructions: Vec::new(),
            index_equalities: Vec::new(),
        });
        for (slot, &handle) in formals.iter().enumerate() {
            let parameter = syntax.items.state_parameter(handle);
            if family(context, parameter.type_reference).is_some() {
                if machine.is_public || parameter.relevance != BindingRelevance::Erased {
                    return Err(unsupported(id, "open indexed evidence source"));
                }
                let applied = scope.application(context, id, parameter.type_reference, &[])?;
                scope.held.push((slot, applied));
            }
        }
        Ok(scope)
    }

    fn term(
        &self,
        context: &SideTableContext<'_>,
        id: MachineId,
        ident: Option<&str>,
        number: Option<i128>,
        expected: semantic_vocabulary::IntegerType,
    ) -> Checked<EvidenceTerm> {
        let invalid = || unsupported(id, "unbound indexed value or incorrect carrier");
        if let Some(number) = number {
            semantic_vocabulary::ScalarTerm::integer_literal(
                expected,
                bignum::BigInt::from_i128(number),
            )
            .map_err(|_| invalid())?;
            return Ok(EvidenceTerm::Literal(number));
        }
        let usage = &context.indexed.uses[self.usage.ok_or_else(invalid)?];
        let index = usage
            .parameters
            .iter()
            .position(|param| {
                Some(param.name.as_ref()) == ident && param.integer() == Some(expected)
            })
            .ok_or_else(invalid)?;
        Ok(EvidenceTerm::Parameter(index as u32))
    }

    fn application(
        &self,
        context: &SideTableContext<'_>,
        id: MachineId,
        reference: TypeReferenceHandle,
        bindings: &[(&str, &StaticMachineArgument)],
    ) -> Checked<Application> {
        let invalid = || unsupported(id, "incomplete indexed data application");
        let index = family(context, reference).ok_or_else(invalid)?;
        self.apply(context, id, index, reference, bindings)
    }

    fn apply(
        &self,
        context: &SideTableContext<'_>,
        id: MachineId,
        index: usize,
        reference: TypeReferenceHandle,
        bindings: &[(&str, &StaticMachineArgument)],
    ) -> Checked<Application> {
        let syntax = context.syntax;
        let invalid = || unsupported(id, "invalid indexed data arguments");
        let record = &context.indexed.records[index];
        let args = arguments(syntax, reference).ok_or_else(invalid)?;
        if args.len() != record.indices.len() + record.types.len() {
            return Err(invalid());
        }
        let mut applied = Application {
            family: index,
            at: Vec::new(),
            types: Vec::new(),
        };
        for (position, &arg) in args.iter().enumerate() {
            let mut ident = argument_name(syntax, arg);
            let mut number = match syntax.type_references.type_reference(arg) {
                TypeReferenceNode::ConstExpression(handle) => literal(syntax, *handle),
                _ => None,
            };
            if let Some((_, actual)) = bindings.iter().find(|(key, _)| Some(*key) == ident) {
                ident = static_name(syntax, actual);
                number = actual
                    .const_literal
                    .as_ref()
                    .and_then(|number| number.value_u64())
                    .map(i128::from);
            } else if !bindings.is_empty() && ident.is_some() {
                return Err(invalid());
            }
            if record
                .types
                .iter()
                .any(|&(ordinal, _)| ordinal as usize == position)
            {
                applied
                    .types
                    .push(std::sync::Arc::from(ident.ok_or_else(invalid)?));
            } else {
                let expected = record.indices[applied.at.len()]
                    .integer()
                    .ok_or_else(invalid)?;
                applied
                    .at
                    .push(self.term(context, id, ident, number, expected)?);
            }
        }
        Ok(applied)
    }

    fn require(
        &self,
        syntax: &SyntaxTrees,
        scope: &SlotScope,
        id: MachineId,
        expression: ExpressionHandle,
        expected: &Application,
    ) -> Checked<usize> {
        let invalid = || unsupported(id, "evidence does not have the required family and indices");
        let slot = name(syntax, expression)
            .and_then(|ident| scope.lookup_name(ident))
            .ok_or_else(invalid)?;
        if !self
            .held
            .iter()
            .any(|(held, applied)| *held == slot && applied == expected)
        {
            return Err(invalid());
        }
        Ok(slot)
    }

    pub(in super::super) fn argument(
        &self,
        context: &SideTableContext<'_>,
        scope: &SlotScope,
        id: MachineId,
        target: MachineId,
        call: &TableCallExpression,
        position: usize,
        argument: ExpressionHandle,
    ) -> Checked<Option<usize>> {
        if context.indexed.records.is_empty() {
            return Ok(None);
        }
        let syntax = context.syntax;
        let invalid = || unsupported(id, "unresolved indexed evidence call");
        let Some(plan) = context.machine_plan(target) else {
            return Ok(None);
        };
        let Some(machine) = context.machine_decl(plan.source) else {
            return Ok(None);
        };
        let Some(state) = single_state(syntax, machine) else {
            return Ok(None);
        };
        let Some(&formal) = syntax
            .items
            .state_parameters(state.parameters)
            .get(position)
        else {
            return Ok(None);
        };
        let reference = syntax.items.state_parameter(formal).type_reference;
        if family(context, reference).is_none() {
            return Ok(None);
        }
        let parameters = syntax.items.type_parameters(machine.type_parameters);
        let arguments = static_arguments(syntax, call);
        if arguments.len() != parameters.len() {
            return Err(invalid());
        }
        let bindings: Vec<_> = parameters
            .iter()
            .map(|param| param.name.as_str(syntax))
            .zip(arguments)
            .collect();
        let applied = self.application(context, id, reference, &bindings)?;
        self.require(syntax, scope, id, argument, &applied)
            .map(Some)
    }

    pub(in super::super) fn initialize(
        &self,
        context: &mut SideTableContext<'_>,
        scope: &SlotScope,
        id: MachineId,
        reference: TypeReferenceHandle,
        expression: ExpressionHandle,
    ) -> Checked<Application> {
        let syntax = context.syntax;
        let invalid = || unsupported(id, "malformed indexed evidence constructor");
        let applied = self.application(context, id, reference, &[])?;
        let record = &context.indexed.records[applied.family];
        let fields = match syntax.expressions.expression(expression) {
            ExpressionNode::Name { members, .. } => {
                if members.len() == 1
                    && case_position(context, applied.family, expression).is_none()
                {
                    self.require(syntax, scope, id, expression, &applied)?;
                    return Ok(applied);
                }
                &[][..]
            }
            ExpressionNode::StructLiteral(literal_handle) => syntax
                .expressions
                .struct_fields(syntax.expressions.struct_literal(*literal_handle).fields),
            ExpressionNode::Call(call) => {
                self.identity(context, scope, id, call, &applied)?;
                return Ok(applied);
            }
            _ => return Err(invalid()),
        };
        let position = case_position(context, applied.family, expression).ok_or_else(invalid)?;
        let case = &record.cases[position];
        let variant = variant(context, applied.family, position).ok_or_else(invalid)?;
        let declared = syntax.items.data_payload_fields(variant.payload);
        if fields.len() != declared.len() {
            return Err(invalid());
        }
        let mut payload = Vec::new();
        let mut children = case.children.iter();
        for field in declared {
            let field_name = field.name.as_str(syntax);
            let written = fields
                .iter()
                .find(|written| written.name.as_str(syntax) == field_name)
                .ok_or_else(invalid)?;
            if family(context, field.type_reference) == Some(applied.family) {
                let child = children.next().ok_or_else(invalid)?;
                let mut required = Application {
                    family: applied.family,
                    types: applied.types.clone(),
                    at: Vec::new(),
                };
                for term in &child.at {
                    let FamilyTerm::Payload(index) = term else {
                        return Err(invalid());
                    };
                    required
                        .at
                        .push(payload.get(*index as usize).cloned().ok_or_else(invalid)?);
                }
                self.require(syntax, scope, id, written.value, &required)?;
            } else if let Some(value) = case
                .payload
                .iter()
                .find(|value| value.name.as_ref() == field_name)
            {
                payload.push(self.term(
                    context,
                    id,
                    name(syntax, written.value),
                    literal(syntax, written.value),
                    value.integer().ok_or_else(invalid)?,
                )?);
            } else {
                let data = declaration(context, applied.family).ok_or_else(invalid)?;
                let parameters = syntax.items.type_parameters(data.type_parameters);
                let type_index = record
                    .types
                    .iter()
                    .position(|&(position, _)| {
                        argument_name(syntax, field.type_reference)
                            == Some(parameters[position as usize].name.as_str(syntax))
                    })
                    .ok_or_else(invalid)?;
                let expected = applied.types[type_index].as_ref();
                let valid = match syntax.expressions.expression(written.value) {
                    ExpressionNode::Boolean(_) => expected
                        .strip_prefix("bool")
                        .and_then(numerics::integer_carrier::positive_decimal_width)
                        .is_some(),
                    ExpressionNode::Name { .. } => {
                        let machine = context
                            .machine_plan(id)
                            .and_then(|plan| context.machine_decl(plan.source))
                            .ok_or_else(invalid)?;
                        let state = single_state(syntax, machine).ok_or_else(invalid)?;
                        let slot = name(syntax, written.value)
                            .and_then(|ident| scope.lookup_name(ident))
                            .ok_or_else(invalid)?;
                        let formal = syntax
                            .items
                            .state_parameters(state.parameters)
                            .get(slot)
                            .ok_or_else(invalid)?;
                        argument_name(syntax, syntax.items.state_parameter(*formal).type_reference)
                            == Some(expected)
                    }
                    _ => false,
                };
                if !valid {
                    return Err(unsupported(id, "indexed payload type argument mismatch"));
                }
            }
        }
        let usage = self.usage.ok_or_else(invalid)?;
        let construction = Construction {
            record: record.record,
            case: position,
            at: applied.at.clone(),
            payload,
            source: Some(syntax.expressions.source_span(expression)),
        };
        context.indexed.uses[usage].constructions.push(construction);
        Ok(applied)
    }

    fn identity(
        &self,
        context: &SideTableContext<'_>,
        scope: &SlotScope,
        id: MachineId,
        call: &TableCallExpression,
        expected: &Application,
    ) -> Checked<()> {
        let syntax = context.syntax;
        let invalid = || unsupported(id, "unproved indexed evidence transfer");
        let mut definitions = syntax
            .root_mathematical_definition_handles()
            .iter()
            .map(|&handle| syntax.root_mathematical_definition(handle))
            .filter(|definition| definition.name.as_str(syntax) == call.target.as_str(syntax));
        let (Some(definition), None) = (definitions.next(), definitions.next()) else {
            return Err(invalid());
        };
        let [param] = syntax.items.mathematical_parameters(definition.parameters) else {
            return Err(invalid());
        };
        let param = syntax.items.mathematical_parameter(*param);
        let MathematicalDefinitionBody::Definition(body) = definition.body else {
            return Err(invalid());
        };
        if name(syntax, body) != Some(param.name.as_str(syntax)) {
            return Err(invalid());
        }
        let arguments = static_arguments(syntax, call);
        let parameters = syntax.items.type_parameters(definition.type_parameters);
        if arguments.len() != parameters.len() {
            return Err(invalid());
        }
        let bindings: Vec<_> = parameters
            .iter()
            .map(|param| param.name.as_str(syntax))
            .zip(arguments)
            .collect();
        for value_type in [param.ty, definition.result] {
            let MathematicalTypeNode::Ordinary(reference) =
                syntax.items.mathematical_type(value_type)
            else {
                return Err(invalid());
            };
            // Mathematical annotations may have no runtime type row. Check
            // both ends of the identity against the unique family in scope.
            let TypeReferenceNode::Generic { .. } =
                syntax.type_references.type_reference(*reference)
            else {
                return Err(invalid());
            };
            let family = &context.indexed.records[expected.family];
            let owner = owner(context, *reference).or_else(|| {
                context
                    .resolved
                    .type_symbol(context.dense_index, *reference)
                    .map(|symbol| symbol.raw())
            });
            if owner != Some(family.declaration.arena_index())
                || self.apply(context, id, expected.family, *reference, &bindings)? != *expected
            {
                return Err(invalid());
            }
        }
        let [input] = syntax.expressions.expression_handles(call.arguments) else {
            return Err(invalid());
        };
        self.require(syntax, scope, id, *input, expected)?;
        Ok(())
    }
}
