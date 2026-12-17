//! Lower constructor equalities over proof-only recursive data into the same
//! mathematical signature the lowered-form checker uses for structural laws.
use mathematical_kernel::{Declaration, PlainData, PlainField, Term, TermHandle, shift};
use symbols::SymbolHandle;
use terminal_check_tables::mathematics::{
    Law, LawCase, LawProof, MathematicalSignature, SignatureEntry, SignatureEntryKind,
};

#[derive(Clone, PartialEq, Eq)]
enum Operand {
    Formal(usize),
    Constructor(usize, Vec<Operand>),
}

struct Inductive<'syntax> {
    symbol: u32,
    data: u32,
    shape: PlainData,
    cases: Vec<&'syntax str>,
    field_name_offsets: Vec<u32>,
    field_names: Vec<&'syntax str>,
}

impl<'syntax> Inductive<'syntax> {
    fn case_fields(&self, case: usize) -> &[&'syntax str] {
        let start = self.field_name_offsets[case] as usize;
        let end = self.field_name_offsets[case + 1] as usize;
        &self.field_names[start..end]
    }

    fn term(
        &self,
        signature: &mut MathematicalSignature,
        operand: &Operand,
        count: usize,
    ) -> TermHandle {
        match operand {
            Operand::Formal(slot) => signature
                .arena
                .insert(Term::Variable((count - 1 - slot) as u32)),
            Operand::Constructor(case, fields) => {
                let mut function = signature.arena.insert(Term::Constant {
                    declaration: self.shape.constructor_entry(self.data, *case),
                    levels: Vec::new(),
                });
                for field in fields {
                    let argument = self.term(signature, field, count);
                    function = signature.arena.insert(Term::Apply { function, argument });
                }
                function
            }
        }
    }

    fn equation(
        &self,
        signature: &mut MathematicalSignature,
        equation: &(Operand, Operand),
        count: usize,
    ) -> TermHandle {
        let ty = signature.arena.insert(Term::Constant {
            declaration: self.data,
            levels: Vec::new(),
        });
        let left = self.term(signature, &equation.0, count);
        let right = self.term(signature, &equation.1, count);
        signature.arena.insert(Term::Id { ty, left, right })
    }
}

fn statement(
    signature: &mut MathematicalSignature,
    formals: &[TermHandle],
    premises: &[TermHandle],
    goal: TermHandle,
) -> TermHandle {
    let arena = &mut signature.arena;
    let mut body = shift(arena, goal, 0, premises.len() as u32);
    for (index, &premise) in premises.iter().enumerate().rev() {
        let domain = shift(arena, premise, 0, index as u32);
        body = arena.insert(Term::Pi {
            domain,
            codomain: body,
        });
    }
    for &domain in formals.iter().rev() {
        body = arena.insert(Term::Pi {
            domain,
            codomain: body,
        });
    }
    body
}

use super::context::SideTableContext;
use crate::{Unserved, refuse};
use semantic_vocabulary::MachineId;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern,
};
use syntax_trees::item::{CapabilityContractKind, DataMember, Item, Machine, ProofFact, State};
use syntax_trees::statement::{StatementNode, TransitionGuardNode};
use syntax_trees::types::TypeReferenceHandle;
use terminal_check_tables::{Checked, Construct};
use typed_trees::side_table::TypeKind;

fn data_symbol(context: &SideTableContext<'_>, reference: TypeReferenceHandle) -> Option<u32> {
    if !reference.is_valid() {
        return None;
    }
    let row = context
        .typed
        .type_pool
        .row(context.type_reference_type(reference)?)?;
    matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance).then_some(row.data_first)
}

impl<'syntax> Inductive<'syntax> {
    fn declare(
        context: &SideTableContext<'syntax>,
        symbol: u32,
        signature: &mut MathematicalSignature,
    ) -> Option<Self> {
        let Item::Data(definition) = context.syntax.items.item(context.item_for_symbol(symbol)?)
        else {
            return None;
        };
        let name = definition.name.as_str(context.syntax);
        let mut cases = Vec::new();
        let mut field_name_offsets = vec![0u32];
        let mut field_names = Vec::new();
        let mut fields = Vec::new();
        for member in context.syntax.items.data_members(definition.members) {
            let DataMember::Variant(variant) = member else {
                return None;
            };
            if !variant.requires_facts.is_empty() {
                return None;
            }
            let payload = context.syntax.items.data_payload_fields(variant.payload);
            if !payload
                .iter()
                .all(|field| data_symbol(context, field.type_reference) == Some(symbol))
            {
                return None;
            }
            field_names.extend(
                payload
                    .iter()
                    .map(|field| field.name.as_str(context.syntax)),
            );
            field_name_offsets.push(u32::try_from(field_names.len()).ok()?);
            cases.push(variant.name.as_str(context.syntax));
            fields.push(vec![PlainField::Recursive; payload.len()]);
        }
        let shape = PlainData::new(fields)?;
        let data = u32::try_from(signature.declarations.len()).ok()?;
        if let Some(position) = signature.entries.iter().position(|entry| {
            matches!(&entry.kind, SignatureEntryKind::Data { declaration, .. } if *declaration == SymbolHandle::from_parts(symbol, 1))
        }) {
            return Some(Self {
                symbol,
                data: u32::try_from(position).ok()?,
                shape,
                cases,
                field_name_offsets,
                field_names,
            });
        }
        let declarations = shape.declarations(&mut signature.arena, data);
        for declaration in declarations {
            let position = signature.declarations.len() as u32;
            let (kind, label) = if position == data {
                (
                    SignatureEntryKind::Data {
                        declaration: SymbolHandle::from_parts(symbol, 1),
                        shape: shape.clone(),
                        type_identity: name.to_owned(),
                    },
                    name.to_owned(),
                )
            } else if let Some(case) =
                (0..cases.len()).find(|&case| shape.constructor_entry(data, case) == position)
            {
                (
                    SignatureEntryKind::Constructor {
                        data,
                        case: case as u32,
                    },
                    cases[case].to_owned(),
                )
            } else {
                (
                    SignatureEntryKind::Encoding { data },
                    format!("{name} induction"),
                )
            };
            signature.entries.push(SignatureEntry { kind, name: label });
            signature.declarations.push(declaration);
        }
        Some(Self {
            symbol,
            data,
            shape,
            cases,
            field_name_offsets,
            field_names,
        })
    }
}

#[derive(Clone, PartialEq, Eq)]
enum Value {
    Term(Operand),
    Input(usize),
    Case { owner: u32, ordinal: u32 },
}

struct Reader<'a, 'syntax> {
    context: &'a SideTableContext<'syntax>,
    carrier: &'a Inductive<'syntax>,

    binders: Vec<String>,
    // Each opaque application is universally quantified. Reuse the variable
    // only at an identical declaration and identical immutable inputs.
    applications: Vec<(source_text::SourceSpan, Vec<Value>, usize)>,
}

fn entry<'a>(syntax: &'a syntax_trees::SyntaxTrees, machine: &Machine) -> Option<&'a State> {
    let [handle] = syntax.items.state_handles(machine.states) else {
        return None;
    };
    Some(syntax.items.state(*handle))
}

fn proof_facts(
    syntax: &syntax_trees::SyntaxTrees,
    machine: &Machine,
    state: &State,
) -> Option<Vec<(CapabilityContractKind, ExpressionHandle)>> {
    let mut facts = Vec::new();
    for contract in syntax
        .items
        .capability_contracts(machine.contracts)
        .iter()
        .chain(syntax.items.capability_contracts(state.contracts))
    {
        if !matches!(
            contract.kind,
            CapabilityContractKind::Requires | CapabilityContractKind::Ensures
        ) {
            return None;
        }
        for fact in syntax.items.proof_facts(contract.facts) {
            let ProofFact::Expression(expression) = fact else {
                return None;
            };
            facts.push((contract.kind.clone(), *expression));
        }
    }
    Some(facts)
}

impl Reader<'_, '_> {
    fn variant(&self, expression: ExpressionHandle) -> Option<(u32, u32)> {
        let symbol = self
            .context
            .resolved
            .expression_symbol(self.context.dense_index, expression)?;
        let (owner, ordinal) = self.context.resolved.variant_owner(symbol)?;
        Some((owner.raw(), ordinal))
    }

    fn proof_value(
        &mut self,
        expression: ExpressionHandle,
        bindings: &[(String, Value)],
        depth: u32,
    ) -> Option<Value> {
        if depth >= 64 {
            return None;
        }
        let context = self.context;
        let syntax = context.syntax;
        match syntax.expressions.expression(expression) {
            ExpressionNode::Name { members, .. } => {
                if let Some((owner, ordinal)) = self.variant(expression) {
                    if owner != self.carrier.symbol {
                        return Some(Value::Case { owner, ordinal });
                    }
                    let case = ordinal as usize;
                    self.carrier.cases.get(case)?;
                    if self.carrier.shape.arity(case) != 0 {
                        return None;
                    }
                    return Some(Value::Term(Operand::Constructor(case, Vec::new())));
                }
                let [name] = syntax.expressions.identifier_path_members(*members) else {
                    return None;
                };
                bindings
                    .iter()
                    .rev()
                    .find(|(parameter, _)| parameter == name.as_str(syntax))
                    .map(|(_, value)| value.clone())
            }
            ExpressionNode::Member(member) => {
                let ExpressionNode::SavedSubject(saved) =
                    syntax.expressions.expression(member.receiver)
                else {
                    return None;
                };
                let subject = syntax.expressions.match_subject(saved.capture).subject;
                let Value::Term(Operand::Constructor(case, fields)) =
                    self.proof_value(subject, bindings, depth + 1)?
                else {
                    return None;
                };
                let index = self
                    .carrier
                    .case_fields(case)
                    .iter()
                    .position(|&field| field == member.member.as_str(syntax))?;
                Some(Value::Term(fields.get(index)?.clone()))
            }
            ExpressionNode::StructLiteral(literal) => {
                let symbol = context
                    .resolved
                    .expression_symbol(context.dense_index, expression)?;
                let (owner, ordinal) = context.resolved.variant_owner(symbol)?;
                if owner.raw() != self.carrier.symbol {
                    return None;
                }
                let case = ordinal as usize;
                self.carrier.cases.get(case)?;
                let fields = syntax.expressions.struct_fields(literal.fields);
                if fields.len() != self.carrier.shape.arity(case) as usize {
                    return None;
                }
                let mut terms = Vec::new();
                for &expected in self.carrier.case_fields(case) {
                    let field = fields
                        .iter()
                        .find(|field| field.name.as_str(syntax) == expected)?;
                    let Value::Term(term) = self.proof_value(field.value, bindings, depth + 1)?
                    else {
                        return None;
                    };
                    terms.push(term);
                }
                Some(Value::Term(Operand::Constructor(case, terms)))
            }
            ExpressionNode::Call(call) => {
                let function = super::contracts::resolved_inline_machine(
                    context,
                    None,
                    &[],
                    expression,
                    call,
                )?;
                let state = entry(syntax, function)?;
                if data_symbol(context, state.return_type) != Some(self.carrier.symbol)
                    || !function.service_reaches.is_empty()
                    || !function.invokes.is_empty()
                    || proof_facts(syntax, function, state)?
                        .iter()
                        .any(|(kind, _)| *kind == CapabilityContractKind::Requires)
                {
                    return None;
                }
                let mut arguments = Vec::new();
                for &argument in syntax.expressions.expression_handles(call.arguments) {
                    arguments.push(self.proof_value(argument, bindings, depth + 1)?);
                }
                let parameters = syntax.items.state_parameters(state.parameters);
                if arguments.len() != parameters.len() {
                    return None;
                }
                let mut locals: Vec<_> = parameters
                    .iter()
                    .zip(&arguments)
                    .map(|(&handle, value)| {
                        (
                            syntax
                                .items
                                .state_parameter(handle)
                                .name
                                .as_str(syntax)
                                .to_owned(),
                            value.clone(),
                        )
                    })
                    .collect();
                if !function.boundary {
                    let [statement] = syntax.items.statements(state.statements) else {
                        return None;
                    };
                    let StatementNode::Dispatch(handle) = syntax.statements.statement(*statement)
                    else {
                        return None;
                    };
                    let dispatch = syntax.statements.dispatch(*handle);
                    let [subject] = syntax.statements.expression_handles(dispatch.subjects) else {
                        return None;
                    };
                    let subject = self.proof_value(*subject, &locals, depth + 1)?;
                    let selection = match &subject {
                        Value::Case { owner, ordinal } => Some(((*owner, *ordinal), &[][..])),
                        Value::Term(Operand::Constructor(case, fields)) => Some((
                            (self.carrier.symbol, u32::try_from(*case).ok()?),
                            fields.as_slice(),
                        )),
                        _ => None,
                    };
                    if let Some((selected, fields)) = selection {
                        for arm in &dispatch.arms {
                            let [pattern] = arm.patterns.as_ref() else {
                                return None;
                            };
                            if !matches!(arm.guard, TransitionGuardNode::Always) {
                                return None;
                            }
                            match &pattern.pattern {
                                MatchPattern::Value(head)
                                    if self.variant(*head)? == selected && fields.is_empty() => {}
                                MatchPattern::Destructure(pattern)
                                    if self.variant(pattern.head)? == selected =>
                                {
                                    let captures = syntax.expressions.match_fields(pattern.fields);
                                    if pattern.guard.is_valid() || captures.len() != fields.len() {
                                        return None;
                                    }
                                    for (capture, field) in captures.iter().zip(fields) {
                                        let MatchFieldAction::Bind(name) = &capture.action else {
                                            return None;
                                        };
                                        locals.push((
                                            name.as_str(syntax).to_owned(),
                                            Value::Term(field.clone()),
                                        ));
                                    }
                                }
                                _ => continue,
                            }
                            return self.proof_value(
                                syntax
                                    .statements
                                    .transition_target(arm.target)
                                    .expression()?,
                                &locals,
                                depth + 1,
                            );
                        }
                        return None;
                    }
                }
                let span = function.name.source_span();
                if let Some((_, _, slot)) = self
                    .applications
                    .iter()
                    .find(|(source, inputs, _)| *source == span && inputs == &arguments)
                {
                    return Some(Value::Term(Operand::Formal(*slot)));
                }
                let slot = self.binders.len();
                self.binders.push(function.name.as_str(syntax).to_owned());
                self.applications.push((span, arguments, slot));
                Some(Value::Term(Operand::Formal(slot)))
            }
            _ => None,
        }
    }
}

fn carrier_for(context: &SideTableContext<'_>, expression: ExpressionHandle) -> Option<u32> {
    let syntax = context.syntax;
    let operands = match syntax.expressions.expression(expression) {
        ExpressionNode::Call(call) if super::contracts::is_identity(context, expression, call) => {
            let [left, right] = syntax.expressions.expression_handles(call.arguments) else {
                return None;
            };
            [*left, *right]
        }
        ExpressionNode::Binary(comparison) if comparison.operator == BinaryOperator::Equal => {
            [comparison.left, comparison.right]
        }
        _ => return None,
    };
    operands.into_iter().find_map(|operand| {
        if let ExpressionNode::Call(call) = syntax.expressions.expression(operand)
            && let Some(function) =
                super::contracts::resolved_inline_machine(context, None, &[], operand, call)
            && let Some(state) = entry(syntax, function)
        {
            return data_symbol(context, state.return_type);
        }
        let row = context
            .typed
            .type_pool
            .row(context.effective_expression_type(None, operand)?)?;
        matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance).then_some(row.data_first)
    })
}

pub(super) fn recursive_result(context: &SideTableContext<'_>, machine: &Machine) -> Option<u32> {
    let symbol = data_symbol(context, entry(context.syntax, machine)?.return_type)?;
    is_recursive(context, symbol).then_some(symbol)
}

fn is_recursive(context: &SideTableContext<'_>, symbol: u32) -> bool {
    context.item_for_symbol(symbol).is_some_and(|handle|matches!(context.syntax.items.item(handle),Item::Data(definition) if super::declarations::is_directly_recursive_proof_data(context,symbol,definition)))
}

pub(super) fn lower<'syntax>(
    context: &mut SideTableContext<'syntax>,
    machine: &'syntax Machine,
    owner: u32,
    id: MachineId,
) -> Checked<bool> {
    if owner == 0
        || !machine.type_parameters.is_empty()
        || machine.boundary
        || machine.is_public
        || !machine.service_reaches.is_empty()
        || !machine.invokes.is_empty()
        || machine.blocks
        || machine.suspends
        || !machine.nested_machines.is_empty()
    {
        return Ok(false);
    }
    let syntax = context.syntax;
    let Some(state) = entry(syntax, machine) else {
        return Ok(false);
    };
    let Some(facts) = proof_facts(syntax, machine, state) else {
        return Ok(false);
    };
    if !facts
        .iter()
        .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
    {
        return Ok(false);
    }
    let Some(symbol) = recursive_result(context, machine)
        .or_else(|| {
            syntax
                .items
                .state_parameters(state.parameters)
                .iter()
                .find_map(|&handle| {
                    data_symbol(context, syntax.items.state_parameter(handle).type_reference)
                        .filter(|&key| is_recursive(context, key))
                })
        })
        .or_else(|| {
            facts.iter().find_map(|(_, expression)| {
                carrier_for(context, *expression).filter(|&key| is_recursive(context, key))
            })
        })
    else {
        return Ok(false);
    };
    context.structural_laws.push((machine, owner, id, symbol));
    Ok(true)
}

pub(super) fn append(
    context: &SideTableContext<'_>,
    signature: &mut MathematicalSignature,
) -> Checked<()> {
    for &(machine, owner, id, symbol) in &context.structural_laws {
        append_law(context, signature, machine, owner, id, symbol)?;
    }
    Ok(())
}
fn append_law(
    context: &SideTableContext<'_>,
    signature: &mut MathematicalSignature,
    machine: &Machine,
    owner: u32,
    id: MachineId,
    symbol: u32,
) -> Checked<()> {
    let syntax = context.syntax;
    let state = entry(syntax, machine).expect("planned single-state law");
    let facts = proof_facts(syntax, machine, state).expect("planned equality clauses");
    let invalid = || {
        refuse(
            id,
            Construct::Machine,
            Unserved::Contract("unsupported recursive data law"),
        )
    };

    let carrier = Inductive::declare(context, symbol, signature).ok_or_else(invalid)?;
    let mut reader = Reader {
        context,
        carrier: &carrier,
        binders: Vec::new(),
        applications: Vec::new(),
    };
    let mut bindings = Vec::new();
    for &handle in syntax.items.state_parameters(state.parameters) {
        let parameter = syntax.items.state_parameter(handle);
        if parameter.is_mutable {
            return Err(invalid());
        }
        let name = parameter.name.as_str(syntax).to_owned();
        let value = if data_symbol(context, parameter.type_reference) == Some(symbol) {
            let slot = reader.binders.len();
            reader.binders.push(name.clone());
            Value::Term(Operand::Formal(slot))
        } else {
            Value::Input(bindings.len())
        };
        bindings.push((name, value));
    }
    let mut result = None;
    for &handle in syntax.items.statements(state.statements) {
        if result.is_some() {
            return Err(invalid());
        }
        let expression = match syntax.statements.statement(handle) {
            StatementNode::Call(call) if call.discards_result => {
                reader
                    .proof_value(call.expression, &bindings, 0)
                    .ok_or_else(invalid)?;
                continue;
            }
            StatementNode::Transition(transfer)
                if matches!(transfer.guard, TransitionGuardNode::Always)
                    && transfer.patterns.is_empty() =>
            {
                syntax
                    .statements
                    .transition_target(transfer.target)
                    .expression()
            }
            StatementNode::Dispatch(handle) => {
                let dispatch = syntax.statements.dispatch(*handle);
                let [arm] = dispatch.arms.as_ref() else {
                    return Err(invalid());
                };
                if !dispatch.subjects.is_empty()
                    || !matches!(arm.guard, TransitionGuardNode::Always)
                {
                    return Err(invalid());
                }
                syntax.statements.transition_target(arm.target).expression()
            }
            _ => return Err(invalid()),
        }
        .ok_or_else(invalid)?;
        let value = reader
            .proof_value(expression, &bindings, 0)
            .ok_or_else(invalid)?;
        result = Some(value);
    }
    if result.is_some() != (data_symbol(context, state.return_type) == Some(symbol)) {
        return Err(invalid());
    }
    let mut premises = Vec::new();
    let mut conclusions = Vec::new();
    for (kind, expression) in facts {
        let (left, right) = match syntax.expressions.expression(expression) {
            ExpressionNode::Call(call)
                if super::contracts::is_identity(context, expression, call) =>
            {
                let [left, right] = syntax.expressions.expression_handles(call.arguments) else {
                    return Err(invalid());
                };
                (*left, *right)
            }
            ExpressionNode::Binary(comparison) if comparison.operator == BinaryOperator::Equal => {
                (comparison.left, comparison.right)
            }
            _ => return Err(invalid()),
        };
        if kind == CapabilityContractKind::Ensures
            && let Some(value) = &result
        {
            bindings.push(("result".to_owned(), value.clone()))
        }
        let Some(Value::Term(left)) = reader.proof_value(left, &bindings, 0) else {
            return Err(invalid());
        };
        let Some(Value::Term(right)) = reader.proof_value(right, &bindings, 0) else {
            return Err(invalid());
        };
        if kind == CapabilityContractKind::Ensures {
            if result.is_some() {
                bindings.pop();
            }
            conclusions.push((left, right));
        } else {
            premises.push((left, right));
        }
    }
    let count = reader.binders.len();
    let ty = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let formals = vec![ty; count];
    let premises: Vec<_> = premises
        .iter()
        .map(|fact| carrier.equation(signature, fact, count))
        .collect();
    for (clause, equation) in conclusions.iter().enumerate() {
        let goal = carrier.equation(signature, equation, count);
        let proposition = statement(signature, &formals, &premises, goal);
        let position = signature.declarations.len() as u32;
        let law = signature.laws.len() as u32;
        let name = machine.name.as_str(syntax).to_owned();
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Statement { law },
            name: name.clone(),
        });
        signature
            .declarations
            .push(Declaration::assumption(0, proposition));
        signature.laws.push(Law {
            machine: SymbolHandle::from_parts(owner, 1),
            clause: clause as u32,
            statement: position,
            formals: formals.clone(),
            premises: premises.clone(),
            goal,
            declared: None,
            proof: LawProof::Direct(LawCase::default()),
            formal_names: reader.binders.clone(),
            machine_name: name,
            text: String::new(),
            source: Some(machine.name.source_span()),
        });
    }
    Ok(())
}
