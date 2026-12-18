//! Lower constructor equalities over proof-only recursive data into the same
//! mathematical signature the lowered-form checker uses for structural laws.
use mathematical_kernel::{Declaration, PlainData, PlainField, Term, TermHandle, shift};
use symbols::SymbolHandle;
use terminal_check_tables::mathematics::{
    Citation, Evidence, FunctionCases, Law, LawCase, LawProof, MathematicalSignature, OperandLaw,
    OperandLicense, SignatureEntry, SignatureEntryKind, operand_law,
};

#[derive(Clone, PartialEq, Eq)]
enum Operand {
    Formal(usize),
    CaseField(usize),
    Constructor(usize, Vec<Operand>),
    Apply(u32, Vec<Operand>),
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
        self.term_with_extra(signature, operand, count, 0)
    }

    fn term_with_extra(
        &self,
        signature: &mut MathematicalSignature,
        operand: &Operand,
        count: usize,
        extra_fields: usize,
    ) -> TermHandle {
        match operand {
            Operand::Formal(slot) => signature
                .arena
                .insert(Term::Variable((count + extra_fields - 1 - slot) as u32)),
            Operand::CaseField(field_index) => signature
                .arena
                .insert(Term::Variable((extra_fields - 1 - field_index) as u32)),
            Operand::Constructor(case, fields) => {
                let mut function = signature.arena.insert(Term::Constant {
                    declaration: self.shape.constructor_entry(self.data, *case),
                    levels: Vec::new(),
                });
                for field in fields {
                    let argument = self.term_with_extra(signature, field, count, extra_fields);
                    function = signature.arena.insert(Term::Apply { function, argument });
                }
                function
            }
            Operand::Apply(declaration, arguments) => {
                let mut function = signature.arena.insert(Term::Constant {
                    declaration: *declaration,
                    levels: Vec::new(),
                });
                for argument in arguments {
                    let argument = self.term_with_extra(signature, argument, count, extra_fields);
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
    signature: &'a mut MathematicalSignature,

    binders: Vec<String>,
    // Each opaque application is universally quantified. Reuse the variable
    // only at an identical declaration and identical immutable inputs.
    applications: Vec<(source_text::SourceSpan, Vec<Value>, usize)>,
    declared_functions: Vec<(u32, u32)>,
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
                if let Some(Value::Term(Operand::Constructor(case, fields))) =
                    self.proof_value(subject, bindings, depth + 1)
                {
                    let index = self
                        .carrier
                        .case_fields(case)
                        .iter()
                        .position(|&field| field == member.member.as_str(syntax))?;
                    return Some(Value::Term(fields.get(index)?.clone()));
                }
                let field_name = member.member.as_str(syntax);
                bindings
                    .iter()
                    .rev()
                    .find(|(parameter, _)| parameter == field_name)
                    .map(|(_, value)| value.clone())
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
                if !function.boundary
                    && let [statement] = syntax.items.statements(state.statements)
                    && let StatementNode::Dispatch(handle) = syntax.statements.statement(*statement)
                    && let dispatch = syntax.statements.dispatch(*handle)
                    && let [subject] = syntax.statements.expression_handles(dispatch.subjects)
                    && let Some(subject) = self.proof_value(*subject, &locals, depth + 1)
                {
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
                if let Some(function_symbol) = call_target_machine_symbol(context, expression, call)
                    && let Some(operand_args) = arguments
                        .iter()
                        .map(|value| match value {
                            Value::Term(operand) => Some(operand.clone()),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()
                    && let Some(declaration) = declare_carrier_function(
                        context,
                        self.carrier,
                        self.signature,
                        function_symbol,
                        function,
                        &mut Vec::new(),
                    )
                {
                    if !self
                        .declared_functions
                        .iter()
                        .any(|&(sym, _)| sym == function_symbol)
                    {
                        self.declared_functions.push((function_symbol, declaration));
                    }
                    return Some(Value::Term(Operand::Apply(declaration, operand_args)));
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

fn has_proof_signature(machine: &Machine) -> bool {
    machine.type_parameters.is_empty()
        && machine.service_reaches.is_empty()
        && machine.invokes.is_empty()
        && !machine.blocks
        && !machine.suspends
}

pub(super) fn law_carrier(context: &SideTableContext<'_>, machine: &Machine) -> Option<u32> {
    if !has_proof_signature(machine) || machine.boundary || machine.is_public {
        return None;
    }
    let syntax = context.syntax;
    let state = entry(syntax, machine)?;
    let facts = proof_facts(syntax, machine, state)?;
    if !facts
        .iter()
        .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
    {
        return None;
    }
    if !machine.nested_machines.is_empty() {
        // Only an inductive result can transfer to a proof-only step.
        return recursive_result(context, machine);
    }
    recursive_result(context, machine)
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
}

pub(super) fn lower<'syntax>(
    context: &mut SideTableContext<'syntax>,
    machine: &'syntax Machine,
    owner: u32,
    id: MachineId,
) -> Checked<bool> {
    if owner == 0 {
        return Ok(false);
    }
    let Some(symbol) = law_carrier(context, machine) else {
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
        signature,
        binders: Vec::new(),
        applications: Vec::new(),
        declared_functions: Vec::new(),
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
    let mut cited = Vec::new();
    let result = if machine.boundary {
        // Admission applies only to the exact, bodyless boundary contract.
        // An opaque application would add a universally quantified variable
        // and thereby strengthen the assumption.
        if !machine.bodyless
            || !has_proof_signature(machine)
            || !machine.nested_machines.is_empty()
            || !state.statements.is_empty()
            || recursive_result(context, machine) != Some(symbol)
            || bindings.len() != reader.binders.len()
            || facts.is_empty()
            || facts
                .iter()
                .any(|(kind, _)| *kind != CapabilityContractKind::Ensures)
        {
            return Err(invalid());
        }
        None
    } else {
        let value = reader
            .direct_body(machine, state, &bindings, id, &mut cited)
            .ok_or_else(invalid)?;
        if value.is_some() != (data_symbol(context, state.return_type) == Some(symbol)) {
            return Err(invalid());
        }
        value
    };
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
    if machine.boundary && !reader.applications.is_empty() {
        return Err(invalid());
    }
    let count = reader.binders.len();
    let formal_names = reader.binders;
    let declared_functions = reader.declared_functions;
    let proof = if machine.boundary {
        LawProof::Assumed
    } else {
        let citations = cited
            .into_iter()
            .map(|(statement, operands)| Citation {
                evidence: Evidence::Statement(statement),
                arguments: operands
                    .iter()
                    .map(|operand| carrier.term(signature, operand, count))
                    .collect(),
                descent: None,
            })
            .collect();
        LawProof::Direct(LawCase {
            citations,
            ..LawCase::default()
        })
    };
    if !machine.boundary && !declared_functions.is_empty() {
        ensure_conformance_licenses(context, &carrier, signature, &declared_functions);
    }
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
            proof: proof.clone(),
            formal_names: formal_names.clone(),
            machine_name: name,
            text: String::new(),
            source: Some(machine.name.source_span()),
        });
    }
    Ok(())
}

impl<'syntax> Reader<'_, 'syntax> {
    fn direct_call(
        &mut self,
        expression: ExpressionHandle,
        discards_result: bool,
        bindings: &[(String, Value)],
        id: MachineId,
        cited: &mut Vec<(u32, Vec<Operand>)>,
    ) -> Option<()> {
        let context = self.context;
        let syntax = context.syntax;
        let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
            return None;
        };
        let owner = call_target_machine_symbol(context, expression, call)?;
        let Item::Machine(target) = syntax.items.item(context.item_for_symbol(owner)?) else {
            return None;
        };
        let target_state = entry(syntax, target)?;
        if !target.boundary || proof_facts(syntax, target, target_state)?.is_empty() {
            if !discards_result {
                return None;
            }
            self.proof_value(expression, bindings, 0)?;
            return Some(());
        }
        // Only a resolved call can introduce a boundary statement. Retain the
        // operands until all formal slots (including opaque terms) are known.
        let operands = syntax
            .expressions
            .expression_handles(call.arguments)
            .iter()
            .map(|&argument| match self.proof_value(argument, bindings, 0)? {
                Value::Term(term) => Some(term),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        if operands.len() != target_state.parameters.len() {
            return None;
        }
        if find_existing_law_statement(self.signature, owner).is_none() {
            append_law(
                context,
                self.signature,
                target,
                owner,
                id,
                self.carrier.symbol,
            )
            .ok()?;
        }
        for law in &self.signature.laws {
            if law.machine == SymbolHandle::from_parts(owner, 1) {
                cited.push((law.statement, operands.clone()));
            }
        }
        Some(())
    }

    // Read the actual tail transfer before binding a nested step. Never infer
    // a citation from a helper name or from an unexecuted declaration.
    fn direct_body(
        &mut self,
        machine: &Machine,
        state: &State,
        bindings: &[(String, Value)],
        id: MachineId,
        cited: &mut Vec<(u32, Vec<Operand>)>,
    ) -> Option<Option<Value>> {
        let context = self.context;
        let syntax = context.syntax;
        let statements = syntax.items.statements(state.statements);
        for (position, &handle) in statements.iter().enumerate() {
            let expression = match syntax.statements.statement(handle) {
                StatementNode::Call(statement) => {
                    self.direct_call(
                        statement.expression,
                        statement.discards_result,
                        bindings,
                        id,
                        cited,
                    )?;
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
                        return None;
                    };
                    if !dispatch.subjects.is_empty()
                        || !matches!(arm.guard, TransitionGuardNode::Always)
                    {
                        return None;
                    }
                    syntax.statements.transition_target(arm.target).expression()
                }
                _ => return None,
            }?;

            if position + 1 != statements.len() {
                return None;
            }
            if machine.nested_machines.is_empty() {
                return self.proof_value(expression, bindings, 0).map(Some);
            }
            let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
                return None;
            };
            let target =
                context.item_for_symbol(call_target_machine_symbol(context, expression, call)?)?;
            let Item::Machine(step) = syntax.items.item(target) else {
                return None;
            };
            let step_state = entry(syntax, step)?;
            let parameters = syntax.items.state_parameters(step_state.parameters);
            let arguments = syntax.expressions.expression_handles(call.arguments);
            if !machine.nested_machines.handles().eq([target])
                || !has_proof_signature(step)
                || step.boundary
                || step.bodyless
                || step.is_public
                || !step.nested_machines.is_empty()
                || !proof_facts(syntax, step, step_state)?.is_empty()
                || recursive_result(context, step) != Some(self.carrier.symbol)
                || parameters.len() != arguments.len()
            {
                return None;
            }
            let mut locals = Vec::with_capacity(parameters.len());
            for (&parameter, &argument) in parameters.iter().zip(arguments) {
                let parameter = syntax.items.state_parameter(parameter);
                if parameter.is_mutable
                    || data_symbol(context, parameter.type_reference) != Some(self.carrier.symbol)
                {
                    return None;
                }
                let value = self.proof_value(argument, bindings, 0)?;
                locals.push((parameter.name.as_str(syntax).to_owned(), value));
            }
            return self.direct_body(step, step_state, &locals, id, cited);
        }
        machine.nested_machines.is_empty().then_some(None)
    }
}

fn call_target_machine_symbol(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<u32> {
    if let Some(slot) = context.dense_index.expression_slot(expression)
        && let Some(symbol) = context.typed.call_target_for_expression(slot)
    {
        return Some(symbol);
    }
    let symbol = context
        .resolved
        .expression_symbol(context.dense_index, expression)
        .or_else(|| {
            call.callee
                .is_valid()
                .then(|| {
                    context
                        .resolved
                        .expression_symbol(context.dense_index, call.callee)
                })
                .flatten()
        })?;
    Some(symbol.raw())
}

fn find_existing_function(signature: &MathematicalSignature, machine_symbol: u32) -> Option<u32> {
    let handle = SymbolHandle::from_parts(machine_symbol, 1);
    signature
        .entries
        .iter()
        .position(|entry| {
            matches!(
                &entry.kind,
                SignatureEntryKind::Function { machine, .. } if *machine == handle
            )
        })
        .and_then(|pos| u32::try_from(pos).ok())
}

fn find_existing_law_statement(
    signature: &MathematicalSignature,
    machine_symbol: u32,
) -> Option<u32> {
    let handle = SymbolHandle::from_parts(machine_symbol, 1);
    signature
        .laws
        .iter()
        .find(|law| law.machine == handle && law.clause == 0)
        .map(|law| law.statement)
}

#[derive(Clone)]
enum RecursionBinding {
    Term(TermHandle),
    CaseField { field_index: u32, term: TermHandle },
}

fn declare_carrier_function<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    machine_symbol: u32,
    machine: &'syntax Machine,
    in_progress: &mut Vec<u32>,
) -> Option<u32> {
    if let Some(existing) = find_existing_function(signature, machine_symbol) {
        return Some(existing);
    }
    if in_progress.contains(&machine_symbol)
        || !machine.type_parameters.is_empty()
        || machine.boundary
        || machine.bodyless
    {
        return None;
    }
    let syntax = context.syntax;
    let state = entry(syntax, machine)?;
    if data_symbol(context, state.return_type) != Some(carrier.symbol) {
        return None;
    }
    let parameters: Vec<_> = syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .map(|&handle| syntax.items.state_parameter(handle))
        .collect();
    if !parameters
        .iter()
        .all(|parameter| data_symbol(context, parameter.type_reference) == Some(carrier.symbol))
    {
        return None;
    }
    in_progress.push(machine_symbol);
    let declared = lower_carrier_function_body(
        context,
        carrier,
        signature,
        machine_symbol,
        machine,
        state,
        &parameters,
        in_progress,
    );
    in_progress.pop();
    declared
}

fn lower_carrier_function_body<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    machine_symbol: u32,
    machine: &'syntax Machine,
    state: &'syntax State,
    parameters: &[&'syntax syntax_trees::item::StateParameterNode],
    in_progress: &mut Vec<u32>,
) -> Option<u32> {
    let syntax = context.syntax;
    let count = parameters.len();
    let carrier_ty = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let statements = syntax.items.statements(state.statements);
    let [statement] = statements else {
        return None;
    };
    let (body_term, cases) = match syntax.statements.statement(*statement) {
        StatementNode::Dispatch(handle) => {
            let dispatch = syntax.statements.dispatch(*handle);
            if dispatch.subjects.is_empty() {
                let [arm] = dispatch.arms.as_ref() else {
                    return None;
                };
                if !matches!(arm.guard, TransitionGuardNode::Always) {
                    return None;
                }
                let expr = syntax
                    .statements
                    .transition_target(arm.target)
                    .expression()?;
                let bindings: Vec<(String, RecursionBinding)> = parameters
                    .iter()
                    .enumerate()
                    .map(|(index, parameter)| {
                        let term = signature
                            .arena
                            .insert(Term::Variable((count - 1 - index) as u32));
                        (
                            parameter.name.as_str(syntax).to_owned(),
                            RecursionBinding::Term(term),
                        )
                    })
                    .collect();
                let term = lower_function_expr(
                    context,
                    carrier,
                    signature,
                    expr,
                    &bindings,
                    None,
                    in_progress,
                    0,
                )?;
                (term, None)
            } else {
                let [subject_expr] = syntax.statements.expression_handles(dispatch.subjects) else {
                    return None;
                };
                let ExpressionNode::Name { members, .. } =
                    syntax.expressions.expression(*subject_expr)
                else {
                    return None;
                };
                let [subject_ident] = syntax.expressions.identifier_path_members(*members) else {
                    return None;
                };
                let subject = parameters.iter().position(|parameter| {
                    parameter.name.as_str(syntax) == subject_ident.as_str(syntax)
                })?;
                let others: Vec<usize> = (0..count).filter(|&idx| idx != subject).collect();
                let rest = others.len() as u32;
                let mut landing = carrier_ty;
                for _ in &others {
                    landing = signature.arena.insert(Term::Pi {
                        domain: carrier_ty,
                        codomain: landing,
                    });
                }
                let motive = signature.arena.insert(Term::Lambda {
                    domain: carrier_ty,
                    body: landing,
                });
                let mut branches = Vec::with_capacity(carrier.shape.cases());
                for case_index in 0..carrier.shape.cases() {
                    let expected_variant = (carrier.symbol, u32::try_from(case_index).ok()?);
                    let arm = dispatch.arms.iter().find(|arm| {
                        let [pattern] = arm.patterns.as_ref() else {
                            return false;
                        };
                        let head = match &pattern.pattern {
                            MatchPattern::Value(head) => *head,
                            MatchPattern::Destructure(destructure) => destructure.head,
                            _ => return false,
                        };
                        context
                            .resolved
                            .expression_symbol(context.dense_index, head)
                            .and_then(|sym| context.resolved.variant_owner(sym))
                            .is_some_and(|(owner, ordinal)| {
                                (owner.raw(), ordinal) == expected_variant
                            })
                    })?;
                    let target_expr = syntax
                        .statements
                        .transition_target(arm.target)
                        .expression()?;
                    let arity = carrier.shape.arity(case_index);
                    let field_terms: Vec<TermHandle> = (0..arity)
                        .map(|field_idx| {
                            carrier
                                .shape
                                .field(&mut signature.arena, case_index, field_idx, rest)
                        })
                        .collect();
                    let hypotheses: Vec<Option<TermHandle>> = (0..arity)
                        .map(|field_idx| {
                            carrier.shape.hypothesis(
                                &mut signature.arena,
                                case_index,
                                field_idx,
                                rest,
                            )
                        })
                        .collect();
                    let mut bindings: Vec<(String, RecursionBinding)> = Vec::new();
                    let case_value = carrier.shape.case_value(
                        &mut signature.arena,
                        carrier.data,
                        case_index,
                        rest,
                    );
                    bindings.push((
                        parameters[subject].name.as_str(syntax).to_owned(),
                        RecursionBinding::Term(case_value),
                    ));
                    for (position, &other_index) in others.iter().enumerate() {
                        let term = signature
                            .arena
                            .insert(Term::Variable(rest - 1 - position as u32));
                        bindings.push((
                            parameters[other_index].name.as_str(syntax).to_owned(),
                            RecursionBinding::Term(term),
                        ));
                    }
                    if let [pattern] = arm.patterns.as_ref()
                        && let MatchPattern::Destructure(destructure) = &pattern.pattern
                    {
                        let case_field_names = carrier.case_fields(case_index);
                        for (position, field_pattern) in syntax
                            .expressions
                            .match_fields(destructure.fields)
                            .iter()
                            .enumerate()
                        {
                            let field_name = field_pattern.member.as_str(syntax);
                            let field_idx = if field_name.is_empty() {
                                (position < case_field_names.len()).then_some(position)?
                            } else {
                                case_field_names
                                    .iter()
                                    .position(|&expected| expected == field_name)?
                            };
                            let MatchFieldAction::Bind(ident) = &field_pattern.action else {
                                continue;
                            };
                            bindings.push((
                                ident.as_str(syntax).to_owned(),
                                RecursionBinding::CaseField {
                                    field_index: field_idx as u32,
                                    term: field_terms[field_idx],
                                },
                            ));
                        }
                    }
                    let recursion_ctx = (machine_symbol, machine, subject, hypotheses.as_slice());
                    let mut branch_body = lower_function_expr(
                        context,
                        carrier,
                        signature,
                        target_expr,
                        &bindings,
                        Some(recursion_ctx),
                        in_progress,
                        0,
                    )?;
                    for _ in others.iter().rev() {
                        branch_body = signature.arena.insert(Term::Lambda {
                            domain: carrier_ty,
                            body: branch_body,
                        });
                    }
                    branches.push(carrier.shape.branch(
                        &mut signature.arena,
                        carrier.data,
                        motive,
                        case_index,
                        branch_body,
                    ));
                }
                let subject_var = signature
                    .arena
                    .insert(Term::Variable((count - 1 - subject) as u32));
                let induction = carrier.shape.induct(
                    &mut signature.arena,
                    carrier.data,
                    motive,
                    &branches,
                    subject_var,
                );
                let other_vars: Vec<TermHandle> = others
                    .iter()
                    .map(|&other_index| {
                        signature
                            .arena
                            .insert(Term::Variable((count - 1 - other_index) as u32))
                    })
                    .collect();
                let applied = signature.arena.apply_arguments(induction, &other_vars);
                (
                    applied,
                    Some(FunctionCases {
                        data: carrier.data,
                        subject: subject as u32,
                        arity: count as u32,
                        motive,
                        branches,
                    }),
                )
            }
        }
        StatementNode::Transition(transfer)
            if matches!(transfer.guard, TransitionGuardNode::Always)
                && transfer.patterns.is_empty() =>
        {
            let expr = syntax
                .statements
                .transition_target(transfer.target)
                .expression()?;
            let bindings: Vec<(String, RecursionBinding)> = parameters
                .iter()
                .enumerate()
                .map(|(index, parameter)| {
                    let term = signature
                        .arena
                        .insert(Term::Variable((count - 1 - index) as u32));
                    (
                        parameter.name.as_str(syntax).to_owned(),
                        RecursionBinding::Term(term),
                    )
                })
                .collect();
            let term = lower_function_expr(
                context,
                carrier,
                signature,
                expr,
                &bindings,
                None,
                in_progress,
                0,
            )?;
            (term, None)
        }
        StatementNode::Expression(expr) => {
            let bindings: Vec<(String, RecursionBinding)> = parameters
                .iter()
                .enumerate()
                .map(|(index, parameter)| {
                    let term = signature
                        .arena
                        .insert(Term::Variable((count - 1 - index) as u32));
                    (
                        parameter.name.as_str(syntax).to_owned(),
                        RecursionBinding::Term(term),
                    )
                })
                .collect();
            let term = lower_function_expr(
                context,
                carrier,
                signature,
                *expr,
                &bindings,
                None,
                in_progress,
                0,
            )?;
            (term, None)
        }
        _ => return None,
    };
    let mut full_term = body_term;
    let mut full_type = carrier_ty;
    for _ in 0..count {
        full_term = signature.arena.insert(Term::Lambda {
            domain: carrier_ty,
            body: full_term,
        });
        full_type = signature.arena.insert(Term::Pi {
            domain: carrier_ty,
            codomain: full_type,
        });
    }
    let position = u32::try_from(signature.declarations.len()).ok()?;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Function {
            machine: SymbolHandle::from_parts(machine_symbol, 1),
            cases,
        },
        name: machine.name.as_str(syntax).to_owned(),
    });
    signature
        .declarations
        .push(Declaration::definition(0, full_type, full_term));
    Some(position)
}

fn lower_function_expr<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    expression: ExpressionHandle,
    bindings: &[(String, RecursionBinding)],
    recursion: Option<(u32, &'syntax Machine, usize, &[Option<TermHandle>])>,
    in_progress: &mut Vec<u32>,
    depth: u32,
) -> Option<TermHandle> {
    if depth >= 64 {
        return None;
    }
    let syntax = context.syntax;
    match syntax.expressions.expression(expression) {
        ExpressionNode::Name { members, .. } => {
            if let Some(symbol) = context
                .resolved
                .expression_symbol(context.dense_index, expression)
                && let Some((owner, ordinal)) = context.resolved.variant_owner(symbol)
                && owner.raw() == carrier.symbol
            {
                let case_index = ordinal as usize;
                if carrier.shape.arity(case_index) != 0 {
                    return None;
                }
                return Some(signature.arena.insert(Term::Constant {
                    declaration: carrier.shape.constructor_entry(carrier.data, case_index),
                    levels: Vec::new(),
                }));
            }
            let [name] = syntax.expressions.identifier_path_members(*members) else {
                return None;
            };
            bindings
                .iter()
                .rev()
                .find(|(binding_name, _)| binding_name == name.as_str(syntax))
                .map(|(_, binding)| match binding {
                    RecursionBinding::Term(term) | RecursionBinding::CaseField { term, .. } => {
                        *term
                    }
                })
        }
        ExpressionNode::Member(member) => {
            let ExpressionNode::SavedSubject(_) = syntax.expressions.expression(member.receiver)
            else {
                return None;
            };
            let field_name = member.member.as_str(syntax);
            bindings
                .iter()
                .rev()
                .find(|(binding_name, _)| binding_name == field_name)
                .map(|(_, binding)| match binding {
                    RecursionBinding::Term(term) | RecursionBinding::CaseField { term, .. } => {
                        *term
                    }
                })
        }
        ExpressionNode::StructLiteral(literal) => {
            let symbol = context
                .resolved
                .expression_symbol(context.dense_index, expression)?;
            let (owner, ordinal) = context.resolved.variant_owner(symbol)?;
            if owner.raw() != carrier.symbol {
                return None;
            }
            let case_index = ordinal as usize;
            let fields = syntax.expressions.struct_fields(literal.fields);
            if fields.len() != carrier.shape.arity(case_index) as usize {
                return None;
            }
            let mut function = signature.arena.insert(Term::Constant {
                declaration: carrier.shape.constructor_entry(carrier.data, case_index),
                levels: Vec::new(),
            });
            for &expected in carrier.case_fields(case_index) {
                let field = fields
                    .iter()
                    .find(|field| field.name.as_str(syntax) == expected)?;
                let arg = lower_function_expr(
                    context,
                    carrier,
                    signature,
                    field.value,
                    bindings,
                    recursion,
                    in_progress,
                    depth + 1,
                )?;
                function = signature.arena.insert(Term::Apply {
                    function,
                    argument: arg,
                });
            }
            Some(function)
        }
        ExpressionNode::Call(call) => {
            let target_symbol_opt = call_target_machine_symbol(context, expression, call);
            let arg_handles = syntax.expressions.expression_handles(call.arguments);
            let is_self_call = if let Some((self_symbol, self_machine, _, _)) = recursion {
                target_symbol_opt == Some(self_symbol)
                    || super::contracts::resolved_inline_machine(
                        context,
                        None,
                        &[],
                        expression,
                        call,
                    )
                    .is_some_and(|callee| {
                        callee.name.source_span() == self_machine.name.source_span()
                    })
                    || (!call.receiver.is_valid()
                        && call_unqualified_name(syntax, call) == self_machine.name.as_str(syntax))
            } else {
                false
            };
            if is_self_call && let Some((_, _, subject, hypotheses)) = recursion {
                let subject_arg = *arg_handles.get(subject)?;
                let bound_name = match syntax.expressions.expression(subject_arg) {
                    ExpressionNode::Name { members, .. } => {
                        let [ident] = syntax.expressions.identifier_path_members(*members) else {
                            return None;
                        };
                        ident.as_str(syntax)
                    }
                    ExpressionNode::Member(member)
                        if matches!(
                            syntax.expressions.expression(member.receiver),
                            ExpressionNode::SavedSubject(_)
                        ) =>
                    {
                        member.member.as_str(syntax)
                    }
                    _ => return None,
                };
                let field_index = bindings
                    .iter()
                    .rev()
                    .find(|(binding_name, _)| binding_name == bound_name)
                    .and_then(|(_, binding)| match binding {
                        RecursionBinding::CaseField { field_index, .. } => Some(*field_index),
                        RecursionBinding::Term(_) => None,
                    })?;
                let mut result = (*hypotheses.get(field_index as usize)?)?;
                for (arg_pos, &arg_handle) in arg_handles.iter().enumerate() {
                    if arg_pos == subject {
                        continue;
                    }
                    let arg = lower_function_expr(
                        context,
                        carrier,
                        signature,
                        arg_handle,
                        bindings,
                        recursion,
                        in_progress,
                        depth + 1,
                    )?;
                    result = signature.arena.insert(Term::Apply {
                        function: result,
                        argument: arg,
                    });
                }
                return Some(result);
            }
            let callee_machine =
                super::contracts::resolved_inline_machine(context, None, &[], expression, call)?;
            let target_symbol = target_symbol_opt?;
            let declaration = declare_carrier_function(
                context,
                carrier,
                signature,
                target_symbol,
                callee_machine,
                in_progress,
            )?;
            let mut function = signature.arena.insert(Term::Constant {
                declaration,
                levels: Vec::new(),
            });
            for &arg_handle in arg_handles {
                let arg = lower_function_expr(
                    context,
                    carrier,
                    signature,
                    arg_handle,
                    bindings,
                    recursion,
                    in_progress,
                    depth + 1,
                )?;
                function = signature.arena.insert(Term::Apply {
                    function,
                    argument: arg,
                });
            }
            Some(function)
        }
        _ => None,
    }
}

#[derive(Clone, PartialEq, Eq)]
struct ConformanceKey {
    trait_source: Option<source_text::SourceId>,
    trait_name: String,
    carrier_symbol: u32,
}

fn machine_conformance_keys(
    context: &SideTableContext<'_>,
    machine: &Machine,
    carrier_symbol: u32,
) -> Vec<ConformanceKey> {
    let syntax = context.syntax;
    let mut keys = Vec::new();
    for clause in syntax.items.satisfies_clauses(machine.satisfies) {
        let type_args = syntax
            .type_references
            .type_reference_handles(clause.arguments);
        if type_args.len() != 1 || data_symbol(context, type_args[0]) != Some(carrier_symbol) {
            continue;
        }
        let raw_name = clause.trait_name.as_str(syntax);
        let source_id = clause.trait_name.source_span().source_id;
        let (trait_source, trait_name) = match context.resolved.product_path(source_id, raw_name) {
            Some(locator) => (locator.source, locator.declaration.to_owned()),
            None => (None, raw_name.to_owned()),
        };
        keys.push(ConformanceKey {
            trait_source,
            trait_name,
            carrier_symbol,
        });
    }
    keys
}

fn ensure_conformance_licenses<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    declared_functions: &[(u32, u32)],
) {
    let syntax = context.syntax;
    let mut active_keys: Vec<ConformanceKey> = Vec::new();
    let mut function_conformance_keys: Vec<(u32, ConformanceKey)> = Vec::new();

    for &(function_symbol, declaration) in declared_functions {
        let Some(item_handle) = context.item_for_symbol(function_symbol) else {
            continue;
        };
        let Item::Machine(function_machine) = syntax.items.item(item_handle) else {
            continue;
        };
        for key in machine_conformance_keys(context, function_machine, carrier.symbol) {
            if !active_keys.contains(&key) {
                active_keys.push(key.clone());
            }
            function_conformance_keys.push((declaration, key));
        }
    }
    if active_keys.is_empty() {
        return;
    }

    // Collect all operations in the same conformance(s) so `Distributes { over, .. }`
    // can also verify that `over` satisfies the same conformance.
    for &item_handle in &syntax.roots.items {
        let Item::Machine(candidate) = syntax.items.item(item_handle) else {
            continue;
        };
        let Some(symbol) = context
            .resolved
            .item_symbol(context.dense_index, item_handle)
        else {
            continue;
        };
        let keys = machine_conformance_keys(context, candidate, carrier.symbol);
        if !keys.iter().any(|key| active_keys.contains(key)) {
            continue;
        }
        if let Some(declaration) = declare_carrier_function(
            context,
            carrier,
            signature,
            symbol.raw(),
            candidate,
            &mut Vec::new(),
        ) {
            for key in keys {
                if active_keys.contains(&key)
                    && !function_conformance_keys
                        .iter()
                        .any(|(decl, existing)| *decl == declaration && *existing == key)
                {
                    function_conformance_keys.push((declaration, key));
                }
            }
        }
    }

    // Lower every law machine satisfying those conformances in source order so
    // earlier licenses (e.g., `add_comm`, `add_assoc`) are available when proving
    // later laws (e.g., `mul_distributes`, `mul_assoc`, `mul_comm`).
    let mut in_progress = Vec::new();
    for &item_handle in &syntax.roots.items {
        let Item::Machine(law_machine) = syntax.items.item(item_handle) else {
            continue;
        };
        let Some(symbol) = context
            .resolved
            .item_symbol(context.dense_index, item_handle)
        else {
            continue;
        };
        let keys = machine_conformance_keys(context, law_machine, carrier.symbol);
        if !keys.iter().any(|key| active_keys.contains(key)) {
            continue;
        }
        let Some(state) = entry(syntax, law_machine) else {
            continue;
        };
        let Some(facts) = proof_facts(syntax, law_machine, state) else {
            continue;
        };
        if !facts
            .iter()
            .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
        {
            continue;
        }
        let _ = lower_proof_law_machine(
            context,
            carrier,
            signature,
            symbol.raw(),
            law_machine,
            &function_conformance_keys,
            &mut in_progress,
        );
    }
    signature.licenses.sort_by_key(|license| license.statement);
}

fn lower_proof_law_machine<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    law_symbol: u32,
    machine: &'syntax Machine,
    function_conformance_keys: &[(u32, ConformanceKey)],
    in_progress: &mut Vec<u32>,
) -> Option<u32> {
    if let Some(existing) = find_existing_law_statement(signature, law_symbol) {
        return Some(existing);
    }
    if in_progress.contains(&law_symbol) || !machine.type_parameters.is_empty() || machine.boundary
    {
        return None;
    }
    let syntax = context.syntax;
    let state = entry(syntax, machine)?;
    let facts = proof_facts(syntax, machine, state)?;
    if !facts
        .iter()
        .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
    {
        return None;
    }
    let parameters: Vec<_> = syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .map(|&handle| syntax.items.state_parameter(handle))
        .collect();
    if !parameters
        .iter()
        .all(|parameter| data_symbol(context, parameter.type_reference) == Some(carrier.symbol))
    {
        return None;
    }

    in_progress.push(law_symbol);

    let mut binders = Vec::with_capacity(parameters.len());
    let mut bindings = Vec::with_capacity(parameters.len());
    for &parameter in &parameters {
        let slot = binders.len();
        let param_name = parameter.name.as_str(syntax).to_owned();
        binders.push(param_name.clone());
        bindings.push((param_name, Value::Term(Operand::Formal(slot))));
    }

    let mut premises = Vec::new();
    let mut conclusions = Vec::new();
    let mut reader = Reader {
        context,
        carrier,
        signature,
        binders,
        applications: Vec::new(),
        declared_functions: Vec::new(),
    };
    for &(ref kind, expression) in &facts {
        let (left_expr, right_expr) = match syntax.expressions.expression(expression) {
            ExpressionNode::Call(call)
                if super::contracts::is_identity(context, expression, call) =>
            {
                let [left, right] = syntax.expressions.expression_handles(call.arguments) else {
                    in_progress.pop();
                    return None;
                };
                (*left, *right)
            }
            ExpressionNode::Binary(comparison) if comparison.operator == BinaryOperator::Equal => {
                (comparison.left, comparison.right)
            }
            _ => {
                in_progress.pop();
                return None;
            }
        };
        let Some(Value::Term(left)) = reader.proof_value(left_expr, &bindings, 0) else {
            in_progress.pop();
            return None;
        };
        let Some(Value::Term(right)) = reader.proof_value(right_expr, &bindings, 0) else {
            in_progress.pop();
            return None;
        };
        if *kind == CapabilityContractKind::Ensures {
            conclusions.push((left, right));
        } else {
            premises.push((left, right));
        }
    }
    let count = reader.binders.len();
    let formal_names = reader.binders;

    let proof = lower_law_proof(
        context,
        carrier,
        signature,
        law_symbol,
        machine,
        state,
        &parameters,
        count,
        function_conformance_keys,
        in_progress,
    )?;

    let carrier_ty = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let formals = vec![carrier_ty; count];
    let premise_terms: Vec<_> = premises
        .iter()
        .map(|fact| carrier.equation(signature, fact, count))
        .collect();
    let law_keys = machine_conformance_keys(context, machine, carrier.symbol);
    let mut first_statement = None;
    for (clause_index, equation) in conclusions.iter().enumerate() {
        let goal = carrier.equation(signature, equation, count);
        let proposition = statement(signature, &formals, &premise_terms, goal);
        let position = signature.declarations.len() as u32;
        if first_statement.is_none() {
            first_statement = Some(position);
        }
        let law_index = signature.laws.len() as u32;
        let name = machine.name.as_str(syntax).to_owned();
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Statement { law: law_index },
            name: name.clone(),
        });
        signature
            .declarations
            .push(Declaration::assumption(0, proposition));
        signature.laws.push(Law {
            machine: SymbolHandle::from_parts(law_symbol, 1),
            clause: clause_index as u32,
            statement: position,
            formals: formals.clone(),
            premises: premise_terms.clone(),
            goal,
            declared: None,
            proof: proof.clone(),
            formal_names: formal_names.clone(),
            machine_name: name,
            text: String::new(),
            source: Some(machine.name.source_span()),
        });
        if let Some((operation, op_law)) = operand_law(&signature.arena, proposition) {
            let over = match op_law {
                OperandLaw::Distributes { over, .. } => Some(over),
                OperandLaw::Commutes | OperandLaw::Associates { .. } => None,
            };
            let licensed = law_keys.iter().any(|law_key| {
                let op_ok = function_conformance_keys
                    .iter()
                    .any(|(decl, key)| *decl == operation && key == law_key);
                let over_ok = over.is_none_or(|inner| {
                    function_conformance_keys
                        .iter()
                        .any(|(decl, key)| *decl == inner && key == law_key)
                });
                op_ok && over_ok
            });
            if licensed
                && !signature
                    .licenses
                    .iter()
                    .any(|existing| existing.statement == position)
            {
                signature.licenses.push(OperandLicense {
                    operation,
                    statement: position,
                    law: op_law,
                });
            }
        }
    }
    in_progress.pop();
    first_statement
}

fn lower_law_proof<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    law_symbol: u32,
    machine: &'syntax Machine,
    state: &'syntax State,
    parameters: &[&'syntax syntax_trees::item::StateParameterNode],
    formals_count: usize,
    function_conformance_keys: &[(u32, ConformanceKey)],
    in_progress: &mut Vec<u32>,
) -> Option<LawProof> {
    let syntax = context.syntax;
    let statements = syntax.items.statements(state.statements);
    let base_bindings: Vec<(String, Value)> = parameters
        .iter()
        .enumerate()
        .map(|(index, parameter)| {
            (
                parameter.name.as_str(syntax).to_owned(),
                Value::Term(Operand::Formal(index)),
            )
        })
        .collect();

    if let Some(last_statement) = statements.last()
        && let StatementNode::Dispatch(dispatch_handle) =
            syntax.statements.statement(*last_statement)
    {
        let dispatch = syntax.statements.dispatch(*dispatch_handle);
        if let [subject_expr] = syntax.statements.expression_handles(dispatch.subjects)
            && let ExpressionNode::Name { members, .. } =
                syntax.expressions.expression(*subject_expr)
            && let [subject_ident] = syntax.expressions.identifier_path_members(*members)
            && let Some(subject_index) = parameters
                .iter()
                .position(|parameter| parameter.name.as_str(syntax) == subject_ident.as_str(syntax))
        {
            let mut cases = Vec::with_capacity(carrier.shape.cases());
            for case_index in 0..carrier.shape.cases() {
                let expected_variant = (carrier.symbol, u32::try_from(case_index).ok()?);
                let arm = dispatch.arms.iter().find(|arm| {
                    let [pattern] = arm.patterns.as_ref() else {
                        return false;
                    };
                    let head = match &pattern.pattern {
                        MatchPattern::Value(head) => *head,
                        MatchPattern::Destructure(destructure) => destructure.head,
                        _ => return false,
                    };
                    context
                        .resolved
                        .expression_symbol(context.dense_index, head)
                        .and_then(|sym| context.resolved.variant_owner(sym))
                        .is_some_and(|(owner, ordinal)| (owner.raw(), ordinal) == expected_variant)
                })?;
                let arity = carrier.shape.arity(case_index) as usize;
                let mut arm_bindings = base_bindings.clone();
                let mut field_names = vec![String::new(); arity];
                if let [pattern] = arm.patterns.as_ref()
                    && let MatchPattern::Destructure(destructure) = &pattern.pattern
                {
                    let case_field_names = carrier.case_fields(case_index);
                    for (position, field_pattern) in syntax
                        .expressions
                        .match_fields(destructure.fields)
                        .iter()
                        .enumerate()
                    {
                        let field_name = field_pattern.member.as_str(syntax);
                        let field_idx = if field_name.is_empty() {
                            (position < case_field_names.len()).then_some(position)?
                        } else {
                            case_field_names
                                .iter()
                                .position(|&expected| expected == field_name)?
                        };
                        let MatchFieldAction::Bind(ident) = &field_pattern.action else {
                            continue;
                        };
                        let bound_name = ident.as_str(syntax).to_owned();
                        field_names[field_idx] = bound_name.clone();
                        arm_bindings.push((bound_name, Value::Term(Operand::CaseField(field_idx))));
                    }
                }
                let mut citations = Vec::new();
                if let Some(target_expr) =
                    syntax.statements.transition_target(arm.target).expression()
                {
                    collect_citations_from_expr(
                        context,
                        carrier,
                        signature,
                        law_symbol,
                        machine,
                        target_expr,
                        &arm_bindings,
                        formals_count,
                        arity,
                        Some(subject_index),
                        function_conformance_keys,
                        in_progress,
                        &mut citations,
                    );
                }
                cases.push(LawCase {
                    citations,
                    field_names,
                    source: None,
                    split: None,
                });
            }
            return Some(LawProof::Cases {
                formal: subject_index as u32,
                data: carrier.data,
                cases,
                mutual: Vec::new(),
            });
        }
    }

    let mut citations = Vec::new();
    for &stmt_handle in statements {
        collect_citations_from_statement(
            context,
            carrier,
            signature,
            law_symbol,
            machine,
            stmt_handle,
            &base_bindings,
            formals_count,
            0,
            None,
            function_conformance_keys,
            in_progress,
            &mut citations,
        );
    }
    Some(LawProof::Direct(LawCase {
        citations,
        field_names: Vec::new(),
        source: Some(machine.name.source_span()),
        split: None,
    }))
}

fn collect_citations_from_statement<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    law_symbol: u32,
    enclosing_machine: &'syntax Machine,
    statement_handle: syntax_trees::statement::StatementHandle,
    bindings: &[(String, Value)],
    formals_count: usize,
    extra_fields: usize,
    induction_subject: Option<usize>,
    function_conformance_keys: &[(u32, ConformanceKey)],
    in_progress: &mut Vec<u32>,
    citations: &mut Vec<Citation>,
) {
    let syntax = context.syntax;
    match syntax.statements.statement(statement_handle) {
        StatementNode::Call(call_stmt) => {
            collect_citations_from_expr(
                context,
                carrier,
                signature,
                law_symbol,
                enclosing_machine,
                call_stmt.expression,
                bindings,
                formals_count,
                extra_fields,
                induction_subject,
                function_conformance_keys,
                in_progress,
                citations,
            );
        }
        StatementNode::Assignment(assign) => {
            collect_citations_from_expr(
                context,
                carrier,
                signature,
                law_symbol,
                enclosing_machine,
                assign.value,
                bindings,
                formals_count,
                extra_fields,
                induction_subject,
                function_conformance_keys,
                in_progress,
                citations,
            );
        }
        StatementNode::ProofOutputBindingStatement(binding_stmt) => {
            collect_citations_from_expr(
                context,
                carrier,
                signature,
                law_symbol,
                enclosing_machine,
                binding_stmt.call,
                bindings,
                formals_count,
                extra_fields,
                induction_subject,
                function_conformance_keys,
                in_progress,
                citations,
            );
        }
        StatementNode::Expression(expr) => {
            collect_citations_from_expr(
                context,
                carrier,
                signature,
                law_symbol,
                enclosing_machine,
                *expr,
                bindings,
                formals_count,
                extra_fields,
                induction_subject,
                function_conformance_keys,
                in_progress,
                citations,
            );
        }
        StatementNode::Transition(transfer) => {
            if let Some(expr) = syntax
                .statements
                .transition_target(transfer.target)
                .expression()
            {
                collect_citations_from_expr(
                    context,
                    carrier,
                    signature,
                    law_symbol,
                    enclosing_machine,
                    expr,
                    bindings,
                    formals_count,
                    extra_fields,
                    induction_subject,
                    function_conformance_keys,
                    in_progress,
                    citations,
                );
            }
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = syntax.statements.dispatch(*dispatch_handle);
            if dispatch.subjects.is_empty()
                && let [arm] = dispatch.arms.as_ref()
                && let Some(expr) = syntax.statements.transition_target(arm.target).expression()
            {
                collect_citations_from_expr(
                    context,
                    carrier,
                    signature,
                    law_symbol,
                    enclosing_machine,
                    expr,
                    bindings,
                    formals_count,
                    extra_fields,
                    induction_subject,
                    function_conformance_keys,
                    in_progress,
                    citations,
                );
            }
        }
        _ => {}
    }
}

fn collect_citations_from_expr<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    law_symbol: u32,
    enclosing_machine: &'syntax Machine,
    expr_handle: ExpressionHandle,
    bindings: &[(String, Value)],
    formals_count: usize,
    extra_fields: usize,
    induction_subject: Option<usize>,
    function_conformance_keys: &[(u32, ConformanceKey)],
    in_progress: &mut Vec<u32>,
    citations: &mut Vec<Citation>,
) {
    let syntax = context.syntax;
    match syntax.expressions.expression(expr_handle) {
        ExpressionNode::StructLiteral(literal) => {
            for field in syntax.expressions.struct_fields(literal.fields) {
                collect_citations_from_expr(
                    context,
                    carrier,
                    signature,
                    law_symbol,
                    enclosing_machine,
                    field.value,
                    bindings,
                    formals_count,
                    extra_fields,
                    induction_subject,
                    function_conformance_keys,
                    in_progress,
                    citations,
                );
            }
        }
        ExpressionNode::Call(call) => {
            let arg_handles = syntax.expressions.expression_handles(call.arguments);
            // Check if this calls a nested helper state machine inside `enclosing_machine`
            // (e.g. `comm_base(b)`, `comm_step(prev, b)`, `msr_step(prev, b)`).
            let callee_name = if !call.target.as_str(syntax).is_empty() {
                call.target.as_str(syntax)
            } else if call.callee.is_valid()
                && let ExpressionNode::Name { members, .. } =
                    syntax.expressions.expression(call.callee)
                && let [ident] = syntax.expressions.identifier_path_members(*members)
            {
                ident.as_str(syntax)
            } else {
                ""
            };
            if !callee_name.is_empty()
                && let Some(nested) = enclosing_machine
                    .nested_machines
                    .handles()
                    .filter_map(|item_handle| match syntax.items.item(item_handle) {
                        Item::Machine(nested_machine) => Some(nested_machine),
                        _ => None,
                    })
                    .find(|nested| nested.name.as_str(syntax) == callee_name)
                && let Some(nested_state) = entry(syntax, nested)
            {
                let nested_params: Vec<_> = syntax
                    .items
                    .state_parameters(nested_state.parameters)
                    .iter()
                    .map(|&param_handle| syntax.items.state_parameter(param_handle))
                    .collect();
                if nested_params.len() == arg_handles.len() {
                    let mut nested_bindings = Vec::with_capacity(nested_params.len());
                    let mut reader = Reader {
                        context,
                        carrier,
                        signature,
                        binders: Vec::new(),
                        applications: Vec::new(),
                        declared_functions: Vec::new(),
                    };
                    let mut all_ok = true;
                    for (&param, &arg_expr) in nested_params.iter().zip(arg_handles.iter()) {
                        if let Some(val) = reader.proof_value(arg_expr, bindings, 0) {
                            nested_bindings.push((param.name.as_str(syntax).to_owned(), val));
                        } else {
                            all_ok = false;
                            break;
                        }
                    }
                    drop(reader);
                    if all_ok {
                        for &stmt_handle in syntax.items.statements(nested_state.statements) {
                            collect_citations_from_statement(
                                context,
                                carrier,
                                signature,
                                law_symbol,
                                enclosing_machine,
                                stmt_handle,
                                &nested_bindings,
                                formals_count,
                                extra_fields,
                                induction_subject,
                                function_conformance_keys,
                                in_progress,
                                citations,
                            );
                        }
                        return;
                    }
                }
            }

            let target_symbol_opt = call_target_machine_symbol(context, expr_handle, call);
            let mut reader = Reader {
                context,
                carrier,
                signature,
                binders: Vec::new(),
                applications: Vec::new(),
                declared_functions: Vec::new(),
            };
            let mut arg_operands = Vec::with_capacity(arg_handles.len());
            for &arg_handle in arg_handles {
                let Some(Value::Term(operand)) = reader.proof_value(arg_handle, bindings, 0) else {
                    return;
                };
                arg_operands.push(operand);
            }
            drop(reader);

            let is_self_law_call = target_symbol_opt == Some(law_symbol)
                || super::contracts::resolved_inline_machine(context, None, &[], expr_handle, call)
                    .is_some_and(|callee| {
                        callee.name.source_span() == enclosing_machine.name.source_span()
                    })
                || (!call.receiver.is_valid()
                    && call_unqualified_name(syntax, call)
                        == enclosing_machine.name.as_str(syntax));
            if is_self_law_call
                && let Some(subject_index) = induction_subject
                && let Some(Operand::CaseField(field_idx)) = arg_operands.get(subject_index)
            {
                let other_terms: Vec<TermHandle> = arg_operands
                    .iter()
                    .enumerate()
                    .filter(|&(index, _)| index != subject_index)
                    .map(|(_, operand)| {
                        carrier.term_with_extra(signature, operand, formals_count, extra_fields)
                    })
                    .collect();
                citations.push(Citation {
                    evidence: Evidence::Hypothesis {
                        field: *field_idx as u32,
                        at: None,
                    },
                    arguments: other_terms,
                    descent: None,
                });
                return;
            }

            if let Some(target_symbol) = target_symbol_opt
                && let Some(helper_item) = context.item_for_symbol(target_symbol)
                && let Item::Machine(helper_machine) = syntax.items.item(helper_item)
                && let Some(helper_stmt) = lower_proof_law_machine(
                    context,
                    carrier,
                    signature,
                    target_symbol,
                    helper_machine,
                    function_conformance_keys,
                    in_progress,
                )
            {
                let arg_terms: Vec<TermHandle> = arg_operands
                    .iter()
                    .map(|operand| {
                        carrier.term_with_extra(signature, operand, formals_count, extra_fields)
                    })
                    .collect();
                citations.push(Citation {
                    evidence: Evidence::Statement(helper_stmt),
                    arguments: arg_terms,
                    descent: None,
                });
            }
        }
        _ => {}
    }
}

fn call_unqualified_name<'syntax>(
    syntax: &'syntax syntax_trees::SyntaxTrees,
    call: &'syntax syntax_trees::expression::TableCallExpression,
) -> &'syntax str {
    let target = call.target.as_str(syntax);
    if !target.is_empty() {
        return target;
    }
    if call.callee.is_valid()
        && let ExpressionNode::Name { members, .. } = syntax.expressions.expression(call.callee)
        && let [ident] = syntax.expressions.identifier_path_members(*members)
    {
        return ident.as_str(syntax);
    }
    ""
}
