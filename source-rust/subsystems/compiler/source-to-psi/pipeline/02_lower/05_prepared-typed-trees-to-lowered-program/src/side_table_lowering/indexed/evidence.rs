//! Track which erased locals and formals hold evidence at each application.
//! A constructor also owes a kernel law for its payload and indices.

use super::super::bodies::SlotScope;
use super::*;
use crate::read::families::{Construction, EvidenceTerm, EvidenceUse};
use syntax_trees::item::{MathematicalDefinitionBody, MathematicalTypeNode};
use syntax_trees::statement::StatementNode;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in super::super) struct Application {
    family: usize,
    at: Vec<EvidenceTerm>,
    types: Vec<String>,
}

#[derive(Default)]
pub(in super::super) struct EvidenceScope {
    pub(in super::super) held: Vec<(usize, Application)>,
    usage: Option<usize>,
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
            && !locals.iter().any(|&handle|matches!(syntax.statements.statement(handle), StatementNode::LocalData(local) if family(context,local.type_reference).is_some())){
            return Ok(scope);
        }
        let values = parameters(context, id, machine.type_parameters)?;
        // The evidence laws quantify the machine's original value parameters.
        // A homonymous local or a write cannot stand for that entry value.
        for value in &values {
            if formals.iter().any(|&handle| {
                syntax.items.state_parameter(handle).name.as_str(syntax) == value.name
            }) || locals
                .iter()
                .any(|&handle| match syntax.statements.statement(handle) {
                    StatementNode::LocalData(local) => local.name.as_str(syntax) == value.name,
                    StatementNode::Assignment(assignment) => {
                        name(syntax, assignment.target) == Some(&value.name)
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
            name: machine.name.as_str(syntax).to_owned(),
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
                Some(param.name.as_str()) == ident && param.integer() == Some(expected)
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
                applied.types.push(ident.ok_or_else(invalid)?.to_owned());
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

    #[allow(clippy::too_many_arguments)]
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
        let Some(plan) = context
            .machine_plans
            .iter()
            .find(|plan| plan.machine_id == target)
        else {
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
        let args = static_arguments(syntax, call);
        if args.len() != parameters.len() {
            return Err(invalid());
        }
        let bindings: Vec<_> = parameters
            .iter()
            .map(|param| param.name.as_str(syntax))
            .zip(args)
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
        let (qualifier, tag, fields) = match syntax.expressions.expression(expression) {
            ExpressionNode::Name { members, .. } => {
                match syntax.expressions.identifier_path_members(*members) {
                    [_] => {
                        self.require(syntax, scope, id, expression, &applied)?;
                        return Ok(applied);
                    }
                    [qualifier, case] => (qualifier.as_str(syntax), case.as_str(syntax), &[][..]),
                    _ => return Err(invalid()),
                }
            }
            ExpressionNode::StructLiteral(literal) => {
                let (qualifier, case) = literal
                    .constructor_name
                    .as_str(syntax)
                    .rsplit_once("::")
                    .ok_or_else(invalid)?;
                (
                    qualifier,
                    case,
                    syntax.expressions.struct_fields(literal.fields),
                )
            }
            ExpressionNode::Call(call) => {
                self.identity(context, scope, id, call, &applied)?;
                return Ok(applied);
            }
            _ => return Err(invalid()),
        };
        if qualifier != context.indexed.names[applied.family] {
            return Err(invalid());
        }
        let position = record
            .cases
            .iter()
            .position(|case| case.name == tag)
            .ok_or_else(invalid)?;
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
            } else if let Some(value) = case.payload.iter().find(|value| value.name == field_name) {
                payload.push(self.term(
                    context,
                    id,
                    name(syntax, written.value),
                    literal(syntax, written.value),
                    value.integer().ok_or_else(invalid)?,
                )?);
            } else {
                let data = declaration(context, applied.family).ok_or_else(invalid)?;
                let params = syntax.items.type_parameters(data.type_parameters);
                let type_index = record
                    .types
                    .iter()
                    .position(|&(position, _)| {
                        argument_name(syntax, field.type_reference)
                            == Some(params[position as usize].name.as_str(syntax))
                    })
                    .ok_or_else(invalid)?;
                let expected = &applied.types[type_index];
                let valid = match syntax.expressions.expression(written.value) {
                    ExpressionNode::Boolean(_) => expected == "bool",
                    ExpressionNode::Name { .. } => {
                        let machine = context
                            .machine_plans
                            .iter()
                            .find(|plan| plan.machine_id == id)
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
        let args = static_arguments(syntax, call);
        let params = syntax.items.type_parameters(definition.type_parameters);
        if args.len() != params.len() {
            return Err(invalid());
        }
        let bindings: Vec<_> = params
            .iter()
            .map(|param| param.name.as_str(syntax))
            .zip(args)
            .collect();
        for ty in [param.ty, definition.result] {
            let MathematicalTypeNode::Ordinary(reference) = syntax.items.mathematical_type(ty)
            else {
                return Err(invalid());
            };
            // Mathematical annotations may have no runtime type row. Check
            // both ends of the identity against the unique family in scope.
            let TypeReferenceNode::Generic { base_name, .. } =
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
            if owner.is_some_and(|symbol| symbol != family.declaration.arena_index())
                || context.indexed.names[expected.family] != base_name.as_str(syntax)
                || context
                    .indexed
                    .names
                    .iter()
                    .filter(|name| *name == base_name.as_str(syntax))
                    .count()
                    != 1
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
