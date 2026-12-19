// Lowers constructor equalities, recursive carrier functions, and quotient
// equivalences over proof-only recursive data into the `MathematicalSignature`
// checked by Stage 06.
use mathematical_kernel::{
    Declaration, Level, PlainData, PlainField, QuotientFamily, Sort, Term, TermHandle,
    quotient_scheme, shift,
};
use symbols::SymbolHandle;
use terminal_check_tables::mathematics::{
    Citation, DeclaredLaw, Evidence, FunctionCases, IntegerPositions, Law, LawCase, LawProof,
    LawSplit, MathematicalSignature, OperandLaw, OperandLicense, SignatureEntry,
    SignatureEntryKind, SplitSubject, operand_law,
};

#[derive(Clone, PartialEq, Eq)]
enum Operand {
    Formal(usize),
    CaseField(usize),
    Constructor(usize, Vec<Operand>),
    Apply(u32, Vec<Operand>),
    ApplyVar(usize, Vec<Operand>),
    Record(u32, Vec<Operand>),
    Field(Box<Operand>, usize, usize),
}

struct Inductive<'syntax> {
    symbol: u32, // Raw `SymbolId` of the proof-only recursive `Item::Data`.
    data: u32,   // Declaration index in `MathematicalSignature::declarations`.
    shape: PlainData,
    cases: Vec<&'syntax str>,
    field_name_offsets: Vec<u32>, // Prefix-sum offsets into `field_names` (len == cases.len() + 1).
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
            Operand::ApplyVar(slot, arguments) => {
                let mut function = signature
                    .arena
                    .insert(Term::Variable((count + extra_fields - 1 - slot) as u32));
                for argument in arguments {
                    let argument = self.term_with_extra(signature, argument, count, extra_fields);
                    function = signature.arena.insert(Term::Apply { function, argument });
                }
                function
            }
            Operand::Record(_, fields) => {
                let field_terms: Vec<TermHandle> = fields
                    .iter()
                    .map(|field| self.term_with_extra(signature, field, count, extra_fields))
                    .collect();
                signature
                    .arena
                    .tuple(&field_terms)
                    .expect("non-empty mathematical record")
            }
            Operand::Field(receiver, field_index, field_count) => {
                let recv = self.term_with_extra(signature, receiver, count, extra_fields);
                signature
                    .arena
                    .tuple_component(recv, *field_index, *field_count)
            }
        }
    }

    fn equation_typed(
        &self,
        signature: &mut MathematicalSignature,
        ty_decl: u32,
        equation: &(Operand, Operand),
        count: usize,
    ) -> TermHandle {
        let ty = signature.arena.insert(Term::Constant {
            declaration: ty_decl,
            levels: Vec::new(),
        });
        let left = self.term(signature, &equation.0, count);
        let right = self.term(signature, &equation.1, count);
        signature.arena.insert(Term::Id { ty, left, right })
    }

    fn equation(
        &self,
        signature: &mut MathematicalSignature,
        equation: &(Operand, Operand),
        count: usize,
    ) -> TermHandle {
        self.equation_typed(signature, self.data, equation, count)
    }
}

// Wraps `goal` in nested `Pi` binders: outer `formals` followed by inner
// `premises`, shifting de Bruijn indices under each newly introduced binder.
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
pub(super) mod quotient_contracts;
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
        if is_stored_integer_quotient_carrier(context, symbol) {
            if let Some(position) = signature.entries.iter().position(|entry| {
                matches!(
                    &entry.kind,
                    SignatureEntryKind::Function { machine, .. }
                        if *machine == SymbolHandle::from_parts(symbol, 1)
                ) && entry.name == name
            }) {
                return Some(Self {
                    symbol,
                    data: u32::try_from(position).ok()?,
                    shape: PlainData::new(vec![Vec::new()])?,
                    cases: Vec::new(),
                    field_name_offsets: vec![0u32],
                    field_names: Vec::new(),
                });
            }
            let integer_carrier = if let Some(positions) = signature.integers {
                positions.carrier
            } else {
                let before = signature.declarations.len();
                let theory = proof_admission::SourceIntegerTheory::new(
                    &mut signature.arena,
                    &mut signature.declarations,
                )
                .ok()?;
                let positions = theory.positions();
                signature.integers = Some(IntegerPositions {
                    carrier: positions.vocabulary.carrier,
                    less_than: positions.vocabulary.less_than,
                    less_or_equal: positions.vocabulary.less_or_equal,
                    add: positions.vocabulary.add,
                    subtract: positions.vocabulary.subtract,
                    multiply: positions.vocabulary.multiply,
                    numeral_zero: positions.numeral_zero,
                    numeral_double: positions.numeral_double,
                    numeral_odd: positions.numeral_odd,
                    numeral_negate: positions.numeral_negate,
                });
                for _ in before..signature.declarations.len() {
                    signature.entries.push(SignatureEntry {
                        kind: SignatureEntryKind::Scheme,
                        name: "integer".to_owned(),
                    });
                }
                positions.vocabulary.carrier
            };
            let data = u32::try_from(signature.declarations.len()).ok()?;
            let type0 = signature
                .arena
                .insert(Term::Sort(Sort::Type(Level::Constant(0))));
            let carrier_term = signature.arena.insert(Term::Constant {
                declaration: integer_carrier,
                levels: Vec::new(),
            });
            signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Function {
                    machine: SymbolHandle::from_parts(symbol, 1),
                    cases: None,
                },
                name: name.to_owned(),
            });
            signature
                .declarations
                .push(Declaration::definition(0, type0, carrier_term));
            return Some(Self {
                symbol,
                data,
                shape: PlainData::new(vec![Vec::new()])?,
                cases: Vec::new(),
                field_name_offsets: vec![0u32],
                field_names: Vec::new(),
            });
        }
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
                    format!("{name}::{}", cases[case]),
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

    binders: Vec<String>, // Universally quantified carrier formals and opaque-call variables.
    // Each opaque application is universally quantified. We reuse a variable
    // only when both the declaration span and immutable inputs match.
    applications: Vec<(source_text::SourceSpan, Vec<Value>, usize)>,
    declared_functions: Vec<(u32, u32)>, // `(machine_symbol, signature_declaration_index)`.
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
                if let ExpressionNode::SavedSubject(saved) =
                    syntax.expressions.expression(member.receiver)
                {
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
                    return bindings
                        .iter()
                        .rev()
                        .find(|(parameter, _)| parameter == field_name)
                        .map(|(_, value)| value.clone());
                }
                let record_sym = context
                    .effective_expression_type(None, member.receiver)
                    .and_then(|ty| context.typed.type_pool.row(ty))
                    .filter(|row| {
                        matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                            && record_carrier(context, row.data_first) == Some(self.carrier.symbol)
                    })
                    .map(|row| row.data_first)
                    .or_else(|| {
                        let field_name = member.member.as_str(syntax);
                        syntax.roots.items.iter().find_map(|&item_h| {
                            let sym = context.resolved.item_symbol(context.dense_index, item_h)?;
                            (record_carrier(context, sym.raw()) == Some(self.carrier.symbol)
                                && record_field_names(context, sym.raw())
                                    .is_some_and(|names| names.contains(&field_name)))
                            .then_some(sym.raw())
                        })
                    });
                if let Some(record_sym) = record_sym {
                    let field_names = record_field_names(context, record_sym)?;
                    let field_idx = field_names
                        .iter()
                        .position(|&name| name == member.member.as_str(syntax))?;
                    let Value::Term(recv_op) =
                        self.proof_value(member.receiver, bindings, depth + 1)?
                    else {
                        return None;
                    };
                    return Some(Value::Term(Operand::Field(
                        Box::new(recv_op),
                        field_idx,
                        field_names.len(),
                    )));
                }
                None
            }
            ExpressionNode::StructLiteral(literal) => {
                let symbol = context
                    .resolved
                    .expression_symbol(context.dense_index, expression)?;
                if let Some((owner, ordinal)) = context.resolved.variant_owner(symbol) {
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
                        let Value::Term(term) =
                            self.proof_value(field.value, bindings, depth + 1)?
                        else {
                            return None;
                        };
                        terms.push(term);
                    }
                    return Some(Value::Term(Operand::Constructor(case, terms)));
                }
                if record_carrier(context, symbol.raw()) == Some(self.carrier.symbol) {
                    let record_decl =
                        declare_record(context, self.carrier, self.signature, symbol.raw())?;
                    let field_names = record_field_names(context, symbol.raw())?;
                    let fields = syntax.expressions.struct_fields(literal.fields);
                    if fields.len() != field_names.len() {
                        return None;
                    }
                    let mut terms = Vec::with_capacity(field_names.len());
                    for &expected in &field_names {
                        let field = fields
                            .iter()
                            .find(|field| field.name.as_str(syntax) == expected)?;
                        let Value::Term(term) =
                            self.proof_value(field.value, bindings, depth + 1)?
                        else {
                            return None;
                        };
                        terms.push(term);
                    }
                    return Some(Value::Term(Operand::Record(record_decl, terms)));
                }
                None
            }
            ExpressionNode::Call(call) => {
                // Direct call to a bound callable parameter (e.g. `Step(a)` in a generic proof).
                if !call.receiver.is_valid()
                    && call.machine_arguments.is_empty()
                    && let callee_name = call_unqualified_name(syntax, call)
                    && !callee_name.is_empty()
                    && let Some((_, Value::Term(Operand::Formal(slot)))) = bindings
                        .iter()
                        .rev()
                        .find(|(parameter, _)| parameter == callee_name)
                {
                    let mut operand_args = Vec::new();
                    for &argument in syntax.expressions.expression_handles(call.arguments) {
                        let Value::Term(term) = self.proof_value(argument, bindings, depth + 1)?
                        else {
                            return None;
                        };
                        operand_args.push(term);
                    }
                    return Some(Value::Term(Operand::ApplyVar(*slot, operand_args)));
                }
                let function = super::contracts::resolved_inline_machine(
                    context,
                    None,
                    &[],
                    expression,
                    call,
                )?;
                let state = entry(syntax, function)?;
                let ret_ok = data_symbol(context, state.return_type).is_some_and(|ret_sym| {
                    ret_sym == self.carrier.symbol
                        || record_carrier(context, ret_sym) == Some(self.carrier.symbol)
                });
                if !ret_ok || !function.service_reaches.is_empty() || !function.invokes.is_empty() {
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
                // Collect any static callable arguments (e.g. `twice::<Step>(a)`).
                let static_call_args: Vec<Operand> = {
                    let static_args = if !call.machine_arguments.is_empty() {
                        &call.machine_arguments[..]
                    } else if call.callee.is_valid()
                        && let ExpressionNode::Name {
                            application: Some(app),
                            ..
                        } = syntax.expressions.expression(call.callee)
                    {
                        &app.arguments[..]
                    } else {
                        &[]
                    };
                    let mut resolved = Vec::with_capacity(static_args.len());
                    for arg in static_args {
                        let [ident] = &arg.path[..] else {
                            return None;
                        };
                        let name = ident.as_str(syntax);
                        let Some((_, Value::Term(operand))) =
                            bindings.iter().rev().find(|(param, _)| param == name)
                        else {
                            return None;
                        };
                        resolved.push(operand.clone());
                    }
                    resolved
                };
                if !static_call_args.is_empty()
                    && let Some(function_symbol) =
                        call_target_machine_symbol(context, expression, call)
                    && let Some(mut operand_args) = arguments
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
                    let mut all_args = static_call_args;
                    all_args.append(&mut operand_args);
                    if !self
                        .declared_functions
                        .iter()
                        .any(|&(sym, _)| sym == function_symbol)
                    {
                        self.declared_functions.push((function_symbol, declaration));
                    }
                    return Some(Value::Term(Operand::Apply(declaration, all_args)));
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

fn record_carrier(context: &SideTableContext<'_>, symbol: u32) -> Option<u32> {
    let item_handle = context.item_for_symbol(symbol)?;
    let Item::Data(definition) = context.syntax.items.item(item_handle) else {
        return None;
    };
    if !definition.type_parameters.is_empty() || definition.quotient.is_some() {
        return None;
    }
    let mut found_carrier: Option<u32> = None;
    for member in context.syntax.items.data_members(definition.members) {
        let DataMember::Field(field) = member else {
            return None;
        };
        if field.relevance == language_core::BindingRelevance::Erased {
            continue;
        }
        let field_sym = data_symbol(context, field.type_reference)?;
        if !is_recursive(context, field_sym) {
            return None;
        }
        if let Some(prev) = found_carrier {
            if prev != field_sym {
                return None;
            }
        } else {
            found_carrier = Some(field_sym);
        }
    }
    found_carrier
}

fn record_field_names<'syntax>(
    context: &SideTableContext<'syntax>,
    record_symbol: u32,
) -> Option<Vec<&'syntax str>> {
    let item_handle = context.item_for_symbol(record_symbol)?;
    let Item::Data(definition) = context.syntax.items.item(item_handle) else {
        return None;
    };
    let mut names = Vec::new();
    for member in context.syntax.items.data_members(definition.members) {
        let DataMember::Field(field) = member else {
            return None;
        };
        if field.relevance == language_core::BindingRelevance::Erased {
            continue;
        }
        names.push(field.name.as_str(context.syntax));
    }
    (!names.is_empty()).then_some(names)
}

fn declare_record(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    record_symbol: u32,
) -> Option<u32> {
    if record_carrier(context, record_symbol) != Some(carrier.symbol) {
        return None;
    }
    let handle = SymbolHandle::from_parts(record_symbol, 1);
    if let Some(pos) = signature.entries.iter().position(|entry| {
        matches!(&entry.kind, SignatureEntryKind::Record { declaration, .. } if *declaration == handle)
    }) {
        return u32::try_from(pos).ok();
    }
    let item_handle = context.item_for_symbol(record_symbol)?;
    let Item::Data(definition) = context.syntax.items.item(item_handle) else {
        return None;
    };
    let field_names = record_field_names(context, record_symbol)?;
    let carrier_ty = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let fields = vec![carrier_ty; field_names.len()];
    let ty = signature.arena.product_type(&fields)?;
    let universe = signature
        .arena
        .insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let name = definition.name.as_str(context.syntax).to_owned();
    let position = u32::try_from(signature.declarations.len()).ok()?;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Record {
            declaration: handle,
            fields,
            strict_conditions: 0,
            type_identity: name.clone(),
        },
        name,
    });
    signature
        .declarations
        .push(Declaration::definition(0, universe, ty));
    Some(position)
}

fn type_decl_for_ref(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    reference: TypeReferenceHandle,
) -> Option<u32> {
    let sym = data_symbol(context, reference)?;
    if sym == carrier.symbol {
        return Some(carrier.data);
    }
    declare_record(context, carrier, signature, sym)
}

fn is_recursive(context: &SideTableContext<'_>, symbol: u32) -> bool {
    context.item_for_symbol(symbol).is_some_and(|handle|matches!(context.syntax.items.item(handle),Item::Data(definition) if super::declarations::is_directly_recursive_proof_data(context,symbol,definition)))
}

fn callable_const_param_arity(
    context: &SideTableContext<'_>,
    param: &syntax_trees::item::TypeParameter,
    carrier_symbol: u32,
) -> Option<usize> {
    let syntax_trees::item::TypeParameterKind::Const { type_reference } = param.kind else {
        return None;
    };
    let type_id = context.type_reference_type(type_reference)?;
    let sig_handle = context.callable_signature_for_type(type_id)?;
    let sig = context.syntax.items.state_signature(sig_handle);
    if !sig.type_parameters.is_empty()
        || !sig.service_reaches.is_empty()
        || !sig.invokes.is_empty()
        || data_symbol(context, sig.return_type) != Some(carrier_symbol)
    {
        return None;
    }
    let params = context.syntax.items.state_parameters(sig.parameters);
    if params.is_empty()
        || !params.iter().all(|&handle| {
            let formal = context.syntax.items.state_parameter(handle);
            !formal.is_mutable
                && data_symbol(context, formal.type_reference) == Some(carrier_symbol)
        })
    {
        return None;
    }
    Some(params.len())
}

pub(super) fn is_callable_generic_proof_machine(
    context: &SideTableContext<'_>,
    machine: &Machine,
) -> bool {
    if machine.type_parameters.is_empty()
        || machine.boundary
        || machine.bodyless
        || !machine.service_reaches.is_empty()
        || !machine.invokes.is_empty()
        || machine.blocks
        || machine.suspends
    {
        return false;
    }
    let Some(state) = entry(context.syntax, machine) else {
        return false;
    };
    let carrier_symbol = recursive_result(context, machine).or_else(|| {
        context
            .syntax
            .items
            .state_parameters(state.parameters)
            .iter()
            .find_map(|&handle| {
                data_symbol(
                    context,
                    context.syntax.items.state_parameter(handle).type_reference,
                )
                .filter(|&key| is_recursive(context, key))
            })
    });
    let Some(carrier_symbol) = carrier_symbol else {
        return false;
    };
    context
        .syntax
        .items
        .type_parameters(machine.type_parameters)
        .iter()
        .all(|param| callable_const_param_arity(context, param, carrier_symbol).is_some())
}

fn has_proof_signature(machine: &Machine) -> bool {
    machine.type_parameters.is_empty()
        && machine.service_reaches.is_empty()
        && machine.invokes.is_empty()
        && !machine.blocks
        && !machine.suspends
}

fn has_proof_or_callable_signature(context: &SideTableContext<'_>, machine: &Machine) -> bool {
    has_proof_signature(machine) || is_callable_generic_proof_machine(context, machine)
}

/// A direct theorem citation has ordinary runtime inputs and no result, a
/// single direct call to a proof machine (with no nested computations in its
/// arguments), non-empty `requires`, and `ensures` consisting solely of
/// recursive-carrier `Identity` facts. Its premises are checked at executable
/// call sites while the mathematical signature checks the citation body and
/// conclusions.
pub(super) fn is_direct_proof_citation(context: &SideTableContext<'_>, machine: &Machine) -> bool {
    if !has_proof_signature(machine)
        || machine.boundary
        || machine.bodyless
        || machine.is_public
        || !machine.nested_machines.is_empty()
        || !machine.satisfies.is_empty()
    {
        return false;
    }
    let syntax = context.syntax;
    let Some(state) = entry(syntax, machine) else {
        return false;
    };
    if state.return_type.is_valid() {
        return false;
    }
    let formals = syntax.items.state_parameters(state.parameters);
    if formals.is_empty()
        || !formals.iter().all(|&handle| {
            let formal = syntax.items.state_parameter(handle);
            formal.relevance != language_core::BindingRelevance::Erased
                && !data_symbol(context, formal.type_reference)
                    .is_some_and(|sym| is_recursive(context, sym))
        })
    {
        return false;
    }
    let Some(facts) = proof_facts(syntax, machine, state) else {
        return false;
    };
    let has_requires = facts
        .iter()
        .any(|(kind, _)| *kind == CapabilityContractKind::Requires);
    let has_ensures = facts
        .iter()
        .any(|(kind, _)| *kind == CapabilityContractKind::Ensures);
    if !has_requires || !has_ensures {
        return false;
    }
    let all_ensures_proof_identity = facts.iter().all(|(kind, expr)| {
        if *kind != CapabilityContractKind::Ensures {
            return true;
        }
        matches!(
            syntax.expressions.expression(*expr),
            ExpressionNode::Call(call) if super::contracts::is_identity(context, *expr, call)
        ) && carrier_for(context, *expr).is_some_and(|sym| is_recursive(context, sym))
    });
    if !all_ensures_proof_identity {
        return false;
    }
    let &[stmt_handle] = syntax.items.statements(state.statements) else {
        return false;
    };
    let StatementNode::Call(call_stmt) = syntax.statements.statement(stmt_handle) else {
        return false;
    };
    let ExpressionNode::Call(call) = syntax.expressions.expression(call_stmt.expression) else {
        return false;
    };
    if call.receiver.is_valid() || !call.machine_arguments.is_empty() {
        return false;
    }
    let args = syntax.expressions.expression_handles(call.arguments);
    if args.is_empty()
        || !args
            .iter()
            .all(|&arg| match syntax.expressions.expression(arg) {
                ExpressionNode::Name { .. } => true,
                ExpressionNode::StructLiteral(lit) => {
                    lit.fields.is_empty()
                        && context
                            .effective_expression_type(None, arg)
                            .and_then(|ty| context.typed.type_pool.row(ty))
                            .is_some_and(|row| {
                                matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                                    && is_recursive(context, row.data_first)
                            })
                }
                _ => false,
            })
    {
        return false;
    }
    let target_symbol = context
        .effective_expression_symbol(None, call_stmt.expression)
        .or_else(|| {
            call.callee
                .is_valid()
                .then(|| context.effective_expression_symbol(None, call.callee))
                .flatten()
        });
    let Some(target_item) = target_symbol.and_then(|sym| context.item_for_symbol(sym.raw())) else {
        return false;
    };
    let Item::Machine(target_machine) = syntax.items.item(target_item) else {
        return false;
    };
    let Some(target_state) = entry(syntax, target_machine) else {
        return false;
    };
    !target_state.return_type.is_valid()
        && syntax
            .items
            .state_parameters(target_state.parameters)
            .iter()
            .any(|&handle| {
                let formal = syntax.items.state_parameter(handle);
                formal.relevance != language_core::BindingRelevance::Erased
                    && data_symbol(context, formal.type_reference)
                        .is_some_and(|sym| is_recursive(context, sym))
            })
}

pub(super) fn law_carrier(context: &SideTableContext<'_>, machine: &Machine) -> Option<u32> {
    if !has_proof_or_callable_signature(context, machine) || machine.boundary {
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
    let recursive_carrier = recursive_result(context, machine)
        .or_else(|| {
            data_symbol(context, state.return_type).and_then(|sym| record_carrier(context, sym))
        })
        .or_else(|| {
            syntax
                .items
                .state_parameters(state.parameters)
                .iter()
                .find_map(|&handle| {
                    let sym =
                        data_symbol(context, syntax.items.state_parameter(handle).type_reference)?;
                    if is_recursive(context, sym) {
                        Some(sym)
                    } else {
                        record_carrier(context, sym)
                    }
                })
        })
        .or_else(|| {
            facts.iter().find_map(|(_, expression)| {
                let sym = carrier_for(context, *expression)?;
                if is_recursive(context, sym) {
                    Some(sym)
                } else {
                    record_carrier(context, sym)
                }
            })
        });
    if recursive_carrier.is_some() {
        return recursive_carrier;
    }
    if machine.is_public {
        return None;
    }
    stored_quotient_equivalence_carrier(context, machine, state, &facts)
}

fn is_stored_integer_quotient_carrier(context: &SideTableContext<'_>, symbol: u32) -> bool {
    let syntax = context.syntax;
    let is_quotient_carrier = syntax.root_items().any(|item| {
        let Item::Data(data) = item else {
            return false;
        };
        data.quotient
            .as_ref()
            .is_some_and(|quotient| data_symbol(context, quotient.carrier) == Some(symbol))
    });
    if !is_quotient_carrier {
        return false;
    }
    let Some(item_handle) = context.item_for_symbol(symbol) else {
        return false;
    };
    let Item::Data(definition) = syntax.items.item(item_handle) else {
        return false;
    };
    if !definition.type_parameters.is_empty() || definition.quotient.is_some() {
        return false;
    }
    let mut integer_fields = 0usize;
    for member in syntax.items.data_members(definition.members) {
        let DataMember::Field(field) = member else {
            return false;
        };
        if field.relevance == language_core::BindingRelevance::Erased {
            continue;
        }
        let Some(ty) = context.type_reference_type(field.type_reference) else {
            return false;
        };
        let Some(row) = context.typed.type_pool.row(ty) else {
            return false;
        };
        if row.kind != TypeKind::Int {
            return false;
        }
        integer_fields += 1;
    }
    integer_fields == 1
}

fn stored_quotient_equivalence_carrier(
    context: &SideTableContext<'_>,
    machine: &Machine,
    state: &State,
    facts: &[(CapabilityContractKind, ExpressionHandle)],
) -> Option<u32> {
    let syntax = context.syntax;
    if !machine.nested_machines.is_empty() {
        return None;
    }
    let returns_unit = !state.return_type.is_valid()
        || matches!(
            syntax.type_references.type_reference(state.return_type),
            syntax_trees::types::TypeReferenceNode::Unit
        );
    if !returns_unit {
        return None;
    }
    let params = syntax.items.state_parameters(state.parameters);
    if params.is_empty() {
        return None;
    }
    let first_carrier = data_symbol(
        context,
        syntax.items.state_parameter(params[0]).type_reference,
    )?;
    if !is_stored_integer_quotient_carrier(context, first_carrier) {
        return None;
    }
    if !params.iter().all(|&handle| {
        data_symbol(context, syntax.items.state_parameter(handle).type_reference)
            == Some(first_carrier)
    }) {
        return None;
    }
    let is_simple_name = |expr: ExpressionHandle| {
        matches!(
            syntax.expressions.expression(expr),
            ExpressionNode::Name { .. }
        )
    };
    let all_equivalence_clauses = facts.iter().all(|&(_, expr)| {
        let ExpressionNode::Call(call) = syntax.expressions.expression(expr) else {
            return false;
        };
        let leaf = call_leaf_name(syntax, call);
        if leaf == "IsMere" {
            let [inner] = syntax.expressions.expression_handles(call.arguments) else {
                return false;
            };
            return expand_math_relation_call(context, *inner)
                .or_else(|| match syntax.expressions.expression(*inner) {
                    ExpressionNode::Call(inner_call)
                        if super::contracts::is_identity(context, *inner, inner_call) =>
                    {
                        let [l, r] = syntax.expressions.expression_handles(inner_call.arguments)
                        else {
                            return None;
                        };
                        Some((*l, *r))
                    }
                    _ => None,
                })
                .is_some_and(|(l, r)| is_simple_name(l) && is_simple_name(r));
        }
        expand_math_relation_call(context, expr)
            .or_else(|| {
                if super::contracts::is_identity(context, expr, call) {
                    let [l, r] = syntax.expressions.expression_handles(call.arguments) else {
                        return None;
                    };
                    Some((*l, *r))
                } else {
                    None
                }
            })
            .is_some_and(|(l, r)| is_simple_name(l) && is_simple_name(r))
    });
    all_equivalence_clauses.then_some(first_carrier)
}

fn quotient_lift_call<'syntax>(
    syntax: &'syntax syntax_trees::SyntaxTrees,
    machine: &Machine,
) -> Option<(&'syntax str, &'syntax str)> {
    let state = entry(syntax, machine)?;
    let [stmt_h] = syntax.items.statements(state.statements) else {
        return None;
    };
    let expr_h = match syntax.statements.statement(*stmt_h) {
        StatementNode::Expression(expr) => *expr,
        StatementNode::Transition(transfer) => syntax
            .statements
            .transition_target(transfer.target)
            .expression()?,
        StatementNode::Dispatch(dispatch_h) => {
            let dispatch = syntax.statements.dispatch(*dispatch_h);
            let [arm] = dispatch.arms.as_ref() else {
                return None;
            };
            syntax
                .statements
                .transition_target(arm.target)
                .expression()?
        }
        _ => return None,
    };
    let ExpressionNode::Call(call) = syntax.expressions.expression(expr_h) else {
        return None;
    };
    if call_leaf_name(syntax, call) != "lift" {
        return None;
    }
    let static_args = if !call.machine_arguments.is_empty() {
        &call.machine_arguments[..]
    } else if call.callee.is_valid()
        && let ExpressionNode::Name {
            application: Some(app),
            ..
        } = syntax.expressions.expression(call.callee)
    {
        &app.arguments[..]
    } else {
        &[]
    };
    let op_name = static_args
        .first()?
        .selected_members(syntax)
        .last()?
        .as_str(syntax);
    let respects_name = static_args
        .get(1)?
        .selected_members(syntax)
        .last()?
        .as_str(syntax);
    Some((op_name, respects_name))
}

fn quotient_recursive_carrier<'syntax>(
    context: &SideTableContext<'syntax>,
    reference: TypeReferenceHandle,
) -> Option<(&'syntax str, u32)> {
    let sym = data_symbol(context, reference)?;
    let item_h = context.item_for_symbol(sym)?;
    let Item::Data(data) = context.syntax.items.item(item_h) else {
        return None;
    };
    let quotient = data.quotient.as_ref()?;
    let carrier_sym = data_symbol(context, quotient.carrier)?;
    is_recursive(context, carrier_sym).then_some((data.name.as_str(context.syntax), carrier_sym))
}

pub(super) fn lower<'syntax>(
    context: &mut SideTableContext<'syntax>,
    machine: &'syntax Machine,
    owner: u32,
    id: MachineId,
) -> Checked<bool> {
    if owner == 0 || is_direct_proof_citation(context, machine) {
        return Ok(false);
    }
    if has_proof_signature(machine)
        && !machine.boundary
        && machine.nested_machines.is_empty()
        && quotient_lift_call(context.syntax, machine).is_some()
        && let Some(state) = entry(context.syntax, machine)
        && let Some((_, carrier_sym)) = quotient_recursive_carrier(context, state.return_type)
    {
        context
            .structural_laws
            .push((machine, owner, id, carrier_sym));
        return Ok(true);
    }
    let Some(symbol) = law_carrier(context, machine) else {
        // A pure helper on an inductive carrier (or record over it) has a mathematical body and no runtime ABI.
        if has_proof_or_callable_signature(context, machine)
            && !machine.boundary
            && machine.nested_machines.is_empty()
            && let Some(state) = entry(context.syntax, machine)
            && let Some(symbol) = recursive_result(context, machine).or_else(|| {
                data_symbol(context, state.return_type).and_then(|sym| record_carrier(context, sym))
            })
            && proof_facts(context.syntax, machine, state).is_some_and(|facts| {
                !facts
                    .iter()
                    .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
            })
        {
            context.structural_laws.push((machine, owner, id, symbol));
            return Ok(true);
        }
        return Ok(false);
    };
    context.structural_laws.push((machine, owner, id, symbol));
    Ok(true)
}

pub(super) fn append(
    context: &SideTableContext<'_>,
    signature: &mut MathematicalSignature,
) -> Checked<()> {
    let has_quotient = context.syntax.root_items().any(|item| {
        let Item::Data(data) = item else {
            return false;
        };
        let Some(quotient) = &data.quotient else {
            return false;
        };
        data_symbol(context, quotient.carrier).is_some_and(|sym| {
            is_recursive(context, sym) || is_stored_integer_quotient_carrier(context, sym)
        })
    });
    if has_quotient && signature.declarations.is_empty() {
        for decl in quotient_scheme(&mut signature.arena) {
            signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Scheme,
                name: String::new(),
            });
            signature.declarations.push(decl);
        }
    }
    for &(machine, owner, id, symbol) in &context.structural_laws {
        append_law(context, signature, machine, owner, id, symbol)?;
    }
    Ok(())
}

enum LawClause {
    Equality(u32, Operand, Operand),
    IsMereEquality(Operand, Operand),
    QuotientEquality {
        quotient_name: String,
        left: Operand,
        right: Operand,
    },
}

fn call_leaf_name<'a>(
    syntax: &'a syntax_trees::SyntaxTrees,
    call: &'a syntax_trees::expression::TableCallExpression,
) -> &'a str {
    let target = call.target.as_str(syntax);
    if !target.is_empty() {
        return target.rsplit("::").next().unwrap_or(target);
    }
    if call.callee.is_valid()
        && let ExpressionNode::Name { members, .. } = syntax.expressions.expression(call.callee)
        && let Some(last) = syntax.expressions.identifier_path_members(*members).last()
    {
        return last.as_str(syntax);
    }
    ""
}

fn expand_math_relation_call_operands(
    reader: &mut Reader<'_, '_>,
    expression: ExpressionHandle,
    bindings: &[(String, Value)],
    depth: u32,
) -> Option<(Operand, Operand)> {
    let context = reader.context;
    let syntax = context.syntax;
    let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
        return None;
    };
    let leaf = call_leaf_name(syntax, call);
    let math_def = syntax
        .roots
        .mathematical_definitions
        .iter()
        .find_map(|&handle| {
            let def = syntax.root_mathematical_definition(handle);
            (def.name.as_str(syntax) == leaf).then_some(def)
        })?;
    let syntax_trees::item::MathematicalDefinitionBody::Definition(body_expr) = math_def.body
    else {
        return None;
    };
    let (body_left, body_right) = match syntax.expressions.expression(body_expr) {
        ExpressionNode::Call(inner_call)
            if super::contracts::is_identity(context, body_expr, inner_call)
                || call_leaf_name(syntax, inner_call) == "Identity" =>
        {
            let [l, r] = syntax.expressions.expression_handles(inner_call.arguments) else {
                return None;
            };
            (*l, *r)
        }
        ExpressionNode::Binary(comp) if comp.operator == BinaryOperator::Equal => {
            (comp.left, comp.right)
        }
        _ => return None,
    };
    let param_handles = syntax.items.mathematical_parameters(math_def.parameters);
    let call_args = syntax.expressions.expression_handles(call.arguments);
    if param_handles.len() != call_args.len() {
        return None;
    }
    let mut rel_bindings = Vec::with_capacity(param_handles.len());
    for (&param_h, &arg_h) in param_handles.iter().zip(call_args.iter()) {
        let param = syntax.items.mathematical_parameter(param_h);
        let value = reader.proof_value(arg_h, bindings, depth + 1)?;
        rel_bindings.push((param.name.as_str(syntax).to_owned(), value));
    }
    let Value::Term(left) = reader.proof_value(body_left, &rel_bindings, depth + 1)? else {
        return None;
    };
    let Value::Term(right) = reader.proof_value(body_right, &rel_bindings, depth + 1)? else {
        return None;
    };
    Some((left, right))
}

fn expand_math_relation_call(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
) -> Option<(ExpressionHandle, ExpressionHandle)> {
    let syntax = context.syntax;
    let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
        return None;
    };
    let leaf = call_leaf_name(syntax, call);
    let math_def = syntax
        .roots
        .mathematical_definitions
        .iter()
        .find_map(|&handle| {
            let def = syntax.root_mathematical_definition(handle);
            (def.name.as_str(syntax) == leaf).then_some(def)
        })?;
    let syntax_trees::item::MathematicalDefinitionBody::Definition(body_expr) = math_def.body
    else {
        return None;
    };
    let (body_left, body_right) = match syntax.expressions.expression(body_expr) {
        ExpressionNode::Call(inner_call)
            if super::contracts::is_identity(context, body_expr, inner_call)
                || call_leaf_name(syntax, inner_call) == "Identity" =>
        {
            let [l, r] = syntax.expressions.expression_handles(inner_call.arguments) else {
                return None;
            };
            (*l, *r)
        }
        ExpressionNode::Binary(comp) if comp.operator == BinaryOperator::Equal => {
            (comp.left, comp.right)
        }
        _ => return None,
    };
    let param_handles = syntax.items.mathematical_parameters(math_def.parameters);
    let call_args = syntax.expressions.expression_handles(call.arguments);
    if param_handles.len() != call_args.len() {
        return None;
    }
    let resolve_param = |expr_h: ExpressionHandle| -> Option<ExpressionHandle> {
        let ExpressionNode::Name { members, .. } = syntax.expressions.expression(expr_h) else {
            return None;
        };
        let idents = syntax.expressions.identifier_path_members(*members);
        if idents.len() != 1 {
            return None;
        }
        let target = idents[0].as_str(syntax);
        for (idx, &param_h) in param_handles.iter().enumerate() {
            let param = syntax.items.mathematical_parameter(param_h);
            if param.name.as_str(syntax) == target {
                return call_args.get(idx).copied();
            }
        }
        None
    };
    Some((resolve_param(body_left)?, resolve_param(body_right)?))
}

fn strip_quotient_cast<'a>(
    context: &'a SideTableContext<'_>,
    expression: ExpressionHandle,
) -> Option<(&'a str, ExpressionHandle)> {
    let syntax = context.syntax;
    let ExpressionNode::Cast(cast) = syntax.expressions.expression(expression) else {
        return None;
    };
    let target_name = match syntax.type_references.type_reference(cast.target_type) {
        syntax_trees::types::TypeReferenceNode::Named(ident) => ident.as_str(syntax),
        syntax_trees::types::TypeReferenceNode::Generic { base_name, .. } => {
            base_name.as_str(syntax)
        }
        syntax_trees::types::TypeReferenceNode::StaticSelection(sel)
        | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(sel) => {
            sel.selected_members(syntax).last()?.as_str(syntax)
        }
        _ => return None,
    };
    let leaf = target_name.rsplit("::").next().unwrap_or(target_name);
    let is_quotient = syntax.root_items().any(|item| {
        matches!(item, Item::Data(data) if data.name.as_str(syntax) == leaf && data.quotient.is_some())
    });
    is_quotient.then_some((leaf, cast.value))
}

fn ensure_quotient_declaration(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    quotient_name: &str,
) -> Option<(u32, QuotientFamily)> {
    let carrier_ty = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    if let Some((decl_idx, relation_decl)) =
        signature
            .entries
            .iter()
            .enumerate()
            .find_map(|(idx, entry)| {
                if let SignatureEntryKind::Quotient {
                    carrier: entry_carrier,
                    relation,
                    ..
                } = entry.kind
                    && entry_carrier == carrier.data
                    && entry.name == quotient_name
                {
                    Some((idx as u32, relation))
                } else {
                    None
                }
            })
    {
        let relation_term = signature.arena.insert(Term::Constant {
            declaration: relation_decl,
            levels: Vec::new(),
        });
        return Some((
            decl_idx,
            QuotientFamily {
                levels: [Level::Constant(0), Level::Constant(0)],
                carrier: carrier_ty,
                relation: relation_term,
            },
        ));
    }

    let syntax = context.syntax;
    let (data_sym_raw, data_def) = syntax.roots.items.iter().find_map(|&item_handle| {
        let Item::Data(data) = syntax.items.item(item_handle) else {
            return None;
        };
        if data.name.as_str(syntax) == quotient_name && data.quotient.is_some() {
            let sym = context
                .resolved
                .item_symbol(context.dense_index, item_handle)?;
            Some((sym.raw(), data))
        } else {
            None
        }
    })?;
    let quotient = data_def.quotient.as_ref()?;
    let rel_name = syntax
        .items
        .identifier_path_members(quotient.relation)
        .last()
        .map(|ident| ident.as_str(syntax))
        .unwrap_or("equivalent");

    let (rel_left_op, rel_right_op) = {
        let mut custom = None;
        if let Some(math_def) = syntax
            .roots
            .mathematical_definitions
            .iter()
            .find_map(|&handle| {
                let def = syntax.root_mathematical_definition(handle);
                (def.name.as_str(syntax) == rel_name).then_some(def)
            })
            && let syntax_trees::item::MathematicalDefinitionBody::Definition(body_expr) =
                math_def.body
            && let Some((body_left, body_right)) = match syntax.expressions.expression(body_expr) {
                ExpressionNode::Call(inner_call)
                    if super::contracts::is_identity(context, body_expr, inner_call)
                        || call_leaf_name(syntax, inner_call) == "Identity" =>
                {
                    let [l, r] = syntax.expressions.expression_handles(inner_call.arguments) else {
                        return None;
                    };
                    Some((*l, *r))
                }
                ExpressionNode::Binary(comp) if comp.operator == BinaryOperator::Equal => {
                    Some((comp.left, comp.right))
                }
                _ => None,
            }
        {
            let param_handles = syntax.items.mathematical_parameters(math_def.parameters);
            if param_handles.len() == 2 {
                let p0 = syntax
                    .items
                    .mathematical_parameter(param_handles[0])
                    .name
                    .as_str(syntax)
                    .to_owned();
                let p1 = syntax
                    .items
                    .mathematical_parameter(param_handles[1])
                    .name
                    .as_str(syntax)
                    .to_owned();
                let rel_bindings = vec![
                    (p0.clone(), Value::Term(Operand::Formal(0))),
                    (p1.clone(), Value::Term(Operand::Formal(1))),
                ];
                let mut reader = Reader {
                    context,
                    carrier,
                    signature,
                    binders: vec![p0, p1],
                    applications: Vec::new(),
                    declared_functions: Vec::new(),
                };
                if let (Some(Value::Term(left_op)), Some(Value::Term(right_op))) = (
                    reader.proof_value(body_left, &rel_bindings, 0),
                    reader.proof_value(body_right, &rel_bindings, 0),
                ) {
                    drop(reader);
                    custom = Some((left_op, right_op));
                }
            }
        }
        custom.unwrap_or((Operand::Formal(0), Operand::Formal(1)))
    };
    let rel_left_term = carrier.term(signature, &rel_left_op, 2);
    let rel_right_term = carrier.term(signature, &rel_right_op, 2);
    let type0 = signature
        .arena
        .insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let rel_pi_inner = signature.arena.insert(Term::Pi {
        domain: carrier_ty,
        codomain: type0,
    });
    let rel_ty = signature.arena.insert(Term::Pi {
        domain: carrier_ty,
        codomain: rel_pi_inner,
    });
    let id_body = signature.arena.insert(Term::Id {
        ty: carrier_ty,
        left: rel_left_term,
        right: rel_right_term,
    });
    let rel_lam_inner = signature.arena.insert(Term::Lambda {
        domain: carrier_ty,
        body: id_body,
    });
    let rel_body = signature.arena.insert(Term::Lambda {
        domain: carrier_ty,
        body: rel_lam_inner,
    });
    let relation_decl = signature.declarations.len() as u32;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Function {
            machine: SymbolHandle::from_parts(data_sym_raw, 1),
            cases: None,
        },
        name: rel_name.to_owned(),
    });
    signature
        .declarations
        .push(Declaration::definition(0, rel_ty, rel_body));

    let find_stmt = |sig: &MathematicalSignature, member_name: &str| -> Option<u32> {
        sig.entries
            .iter()
            .enumerate()
            .rev()
            .find_map(|(idx, entry)| {
                (matches!(entry.kind, SignatureEntryKind::Statement { .. })
                    && (entry.name == member_name
                        || entry.name.ends_with(&format!("::{member_name}"))))
                .then_some(idx as u32)
            })
    };
    if let Some(equivalence) = &quotient.equivalence {
        let conf_raw = equivalence.conformance_name.as_str(syntax);
        let conf_name = conf_raw.rsplit("::").next().unwrap_or(conf_raw);
        if let Some(conformance) = syntax.root_items().find_map(|item| {
            let Item::Conformance(conf) = item else {
                return None;
            };
            conf.alias
                .as_ref()
                .is_some_and(|alias| alias.as_str(syntax) == conf_name)
                .then_some(conf)
        }) {
            let dummy_id = MachineId::new(1).expect("1 is nonzero");
            fn subst_operand(op: &Operand, first: usize, second: usize) -> Operand {
                match op {
                    Operand::Formal(0) => Operand::Formal(first),
                    Operand::Formal(1) => Operand::Formal(second),
                    Operand::Formal(other) => Operand::Formal(*other),
                    Operand::CaseField(idx) => Operand::CaseField(*idx),
                    Operand::Constructor(case, args) => Operand::Constructor(
                        *case,
                        args.iter()
                            .map(|a| subst_operand(a, first, second))
                            .collect(),
                    ),
                    Operand::Apply(decl, args) => Operand::Apply(
                        *decl,
                        args.iter()
                            .map(|a| subst_operand(a, first, second))
                            .collect(),
                    ),
                    Operand::ApplyVar(slot, args) => Operand::ApplyVar(
                        *slot,
                        args.iter()
                            .map(|a| subst_operand(a, first, second))
                            .collect(),
                    ),
                    Operand::Record(decl, fields) => Operand::Record(
                        *decl,
                        fields
                            .iter()
                            .map(|a| subst_operand(a, first, second))
                            .collect(),
                    ),
                    Operand::Field(recv, idx, count) => {
                        Operand::Field(Box::new(subst_operand(recv, first, second)), *idx, *count)
                    }
                }
            }
            let rel_eq = |sig: &mut MathematicalSignature,
                          formals_count: usize,
                          first: usize,
                          second: usize| {
                let left = subst_operand(&rel_left_op, first, second);
                let right = subst_operand(&rel_right_op, first, second);
                carrier.equation(sig, &(left, right), formals_count)
            };
            for member in syntax.items.conformance_members(conformance.members) {
                if let syntax_trees::item::ConformanceMember::Machine(member_machine) = member {
                    let member_name = member_machine.name.as_str(syntax);
                    if find_stmt(signature, member_name).is_none() {
                        let _ = append_law(
                            context,
                            signature,
                            member_machine,
                            data_sym_raw,
                            dummy_id,
                            carrier.symbol,
                        );
                    }
                    if let Some(stmt_idx) = find_stmt(signature, member_name) {
                        let expected_declared = match member_name {
                            "reflexive" => Some((Vec::new(), rel_eq(signature, 1, 0, 0))),
                            "symmetric" => {
                                Some((vec![rel_eq(signature, 2, 0, 1)], rel_eq(signature, 2, 1, 0)))
                            }
                            "transitive" => Some((
                                vec![rel_eq(signature, 3, 0, 1), rel_eq(signature, 3, 1, 2)],
                                rel_eq(signature, 3, 0, 2),
                            )),
                            "proofs_agree" => {
                                let prop = rel_eq(signature, 2, 0, 1);
                                let prop_1 = shift(&mut signature.arena, prop, 0, 1);
                                let prop_2 = shift(&mut signature.arena, prop, 0, 2);
                                let p1 = signature.arena.insert(Term::Variable(1));
                                let p0 = signature.arena.insert(Term::Variable(0));
                                let eq = signature.arena.insert(Term::Id {
                                    ty: prop_2,
                                    left: p1,
                                    right: p0,
                                });
                                let inner = signature.arena.insert(Term::Pi {
                                    domain: prop_1,
                                    codomain: eq,
                                });
                                let is_mere = signature.arena.insert(Term::Pi {
                                    domain: prop,
                                    codomain: inner,
                                });
                                Some((Vec::new(), is_mere))
                            }
                            _ => None,
                        };
                        if let Some(law) = signature
                            .laws
                            .iter_mut()
                            .find(|law| law.statement == stmt_idx)
                        {
                            law.machine_name = format!("{conf_name}::{member_name}");
                            if let Some((exp_premises, exp_goal)) = expected_declared {
                                law.declared = Some(DeclaredLaw {
                                    premises: exp_premises,
                                    goal: exp_goal,
                                    refusal: format!(
                                        "the proved equality is not the `{member_name}` law that the quotient `{quotient_name}` needs of `{rel_name}`"
                                    ),
                                });
                            }
                        }
                    }
                }
            }
        }
    }
    let propositional = find_stmt(signature, "proofs_agree")?;
    let reflexive = find_stmt(signature, "reflexive")?;
    let symmetric = find_stmt(signature, "symmetric")?;
    let transitive = find_stmt(signature, "transitive")?;

    let relation_term = signature.arena.insert(Term::Constant {
        declaration: relation_decl,
        levels: Vec::new(),
    });
    let family = QuotientFamily {
        levels: [Level::Constant(0), Level::Constant(0)],
        carrier: carrier_ty,
        relation: relation_term,
    };
    let quotient_body = family.quotient(&mut signature.arena);
    let quotient_decl = signature.declarations.len() as u32;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Quotient {
            declaration: SymbolHandle::from_parts(data_sym_raw, 1),
            carrier: carrier.data,
            relation: relation_decl,
            laws: [propositional, reflexive, symmetric, transitive],
            type_identity: quotient_name.to_owned(),
        },
        name: quotient_name.to_owned(),
    });
    signature
        .declarations
        .push(Declaration::definition(0, type0, quotient_body));
    Some((quotient_decl, family))
}
fn render_expr_text(syntax: &syntax_trees::SyntaxTrees, expr: ExpressionHandle) -> String {
    if !expr.is_valid() {
        return String::new();
    }
    match syntax.expressions.expression(expr) {
        ExpressionNode::Name { members, .. } => syntax
            .expressions
            .identifier_path_members(*members)
            .iter()
            .map(|ident| ident.as_str(syntax))
            .collect::<Vec<_>>()
            .join("::"),
        ExpressionNode::Call(call) => {
            let head = if !call.target.as_str(syntax).is_empty() {
                call.target.as_str(syntax).to_owned()
            } else if call.callee.is_valid() {
                render_expr_text(syntax, call.callee)
            } else {
                String::new()
            };
            let args: Vec<String> = syntax
                .expressions
                .expression_handles(call.arguments)
                .iter()
                .map(|&arg| render_expr_text(syntax, arg))
                .collect();
            format!("{head}({})", args.join(", "))
        }
        ExpressionNode::Member(member) => format!(
            "{}.{}",
            render_expr_text(syntax, member.receiver),
            member.member.as_str(syntax)
        ),
        ExpressionNode::Binary(bin) => format!(
            "{} == {}",
            render_expr_text(syntax, bin.left),
            render_expr_text(syntax, bin.right)
        ),
        ExpressionNode::Cast(cast) => render_expr_text(syntax, cast.value),
        _ => String::from("ensures"),
    }
}

fn callable_term_type(
    signature: &mut MathematicalSignature,
    carrier_ty: TermHandle,
    arity: usize,
) -> TermHandle {
    let mut ty = carrier_ty;
    for _ in 0..arity {
        ty = signature.arena.insert(Term::Pi {
            domain: carrier_ty,
            codomain: ty,
        });
    }
    ty
}

fn expr_mentions_ident(
    syntax: &syntax_trees::SyntaxTrees,
    expr: ExpressionHandle,
    target: &str,
) -> bool {
    if !expr.is_valid() {
        return false;
    }
    match syntax.expressions.expression(expr) {
        ExpressionNode::Name { members, .. } => syntax
            .expressions
            .identifier_path_members(*members)
            .iter()
            .any(|ident| ident.as_str(syntax) == target),
        ExpressionNode::Call(call) => {
            expr_mentions_ident(syntax, call.receiver, target)
                || expr_mentions_ident(syntax, call.callee, target)
                || syntax
                    .expressions
                    .expression_handles(call.arguments)
                    .iter()
                    .any(|&arg| expr_mentions_ident(syntax, arg, target))
        }
        ExpressionNode::Member(member) => expr_mentions_ident(syntax, member.receiver, target),
        ExpressionNode::Binary(bin) => {
            expr_mentions_ident(syntax, bin.left, target)
                || expr_mentions_ident(syntax, bin.right, target)
        }
        ExpressionNode::Unary(unary) => expr_mentions_ident(syntax, unary.operand, target),
        ExpressionNode::Cast(cast) => expr_mentions_ident(syntax, cast.value, target),
        ExpressionNode::StructLiteral(lit) => syntax
            .expressions
            .struct_fields(lit.fields)
            .iter()
            .any(|field| expr_mentions_ident(syntax, field.value, target)),
        _ => false,
    }
}

fn append_law(
    context: &SideTableContext<'_>,
    signature: &mut MathematicalSignature,
    machine: &Machine,
    owner: u32,
    id: MachineId,
    symbol: u32,
) -> Checked<()> {
    if find_existing_law_statement(signature, owner).is_some() {
        return Ok(());
    }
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
    if let Some((op_name, respects_name)) = quotient_lift_call(syntax, machine)
        && let Some((quotient_name, _)) = quotient_recursive_carrier(context, state.return_type)
    {
        ensure_quotient_declaration(context, &carrier, signature, quotient_name)
            .ok_or_else(invalid)?;
        let (op_sym, op_machine) = syntax
            .roots
            .items
            .iter()
            .find_map(|&item_h| {
                let Item::Machine(m) = syntax.items.item(item_h) else {
                    return None;
                };
                if m.name.as_str(syntax) == op_name {
                    let sym = context.resolved.item_symbol(context.dense_index, item_h)?;
                    Some((sym.raw(), m))
                } else {
                    None
                }
            })
            .ok_or_else(invalid)?;
        let op_decl = declare_carrier_function(
            context,
            &carrier,
            signature,
            op_sym,
            op_machine,
            &mut Vec::new(),
        )
        .ok_or_else(invalid)?;
        let (respects_sym, respects_machine) = syntax
            .roots
            .items
            .iter()
            .find_map(|&item_h| {
                let Item::Machine(m) = syntax.items.item(item_h) else {
                    return None;
                };
                if m.name.as_str(syntax) == respects_name {
                    let sym = context.resolved.item_symbol(context.dense_index, item_h)?;
                    Some((sym.raw(), m))
                } else {
                    None
                }
            })
            .ok_or_else(invalid)?;
        if find_existing_law_statement(signature, respects_sym).is_none() {
            append_law(
                context,
                signature,
                respects_machine,
                respects_sym,
                id,
                symbol,
            )?;
        }
        let respects_stmt =
            find_existing_law_statement(signature, respects_sym).ok_or_else(invalid)?;
        // Build expected congruence statement: requires rel(left, right) + op's requires,
        // ensures rel(op(left), op(right)).
        let rel_name = syntax
            .roots
            .items
            .iter()
            .find_map(|&item_h| {
                let Item::Data(d) = syntax.items.item(item_h) else {
                    return None;
                };
                if d.name.as_str(syntax) == quotient_name {
                    let q = d.quotient.as_ref()?;
                    Some(
                        syntax
                            .items
                            .identifier_path_members(q.relation)
                            .last()?
                            .as_str(syntax),
                    )
                } else {
                    None
                }
            })
            .ok_or_else(invalid)?;
        let (rel_left_op, rel_right_op) = {
            let mut custom = None;
            if let Some(math_def) =
                syntax
                    .roots
                    .mathematical_definitions
                    .iter()
                    .find_map(|&handle| {
                        let def = syntax.root_mathematical_definition(handle);
                        (def.name.as_str(syntax) == rel_name).then_some(def)
                    })
                && let syntax_trees::item::MathematicalDefinitionBody::Definition(body_expr) =
                    math_def.body
                && let Some((body_left, body_right)) =
                    match syntax.expressions.expression(body_expr) {
                        ExpressionNode::Call(inner_call)
                            if super::contracts::is_identity(context, body_expr, inner_call)
                                || call_leaf_name(syntax, inner_call) == "Identity" =>
                        {
                            let [l, r] =
                                syntax.expressions.expression_handles(inner_call.arguments)
                            else {
                                return Err(invalid());
                            };
                            Some((*l, *r))
                        }
                        ExpressionNode::Binary(comp) if comp.operator == BinaryOperator::Equal => {
                            Some((comp.left, comp.right))
                        }
                        _ => None,
                    }
            {
                let param_handles = syntax.items.mathematical_parameters(math_def.parameters);
                if param_handles.len() == 2 {
                    let p0 = syntax
                        .items
                        .mathematical_parameter(param_handles[0])
                        .name
                        .as_str(syntax)
                        .to_owned();
                    let p1 = syntax
                        .items
                        .mathematical_parameter(param_handles[1])
                        .name
                        .as_str(syntax)
                        .to_owned();
                    let rel_bindings = vec![
                        (p0.clone(), Value::Term(Operand::Formal(0))),
                        (p1.clone(), Value::Term(Operand::Formal(1))),
                    ];
                    let mut reader = Reader {
                        context,
                        carrier: &carrier,
                        signature,
                        binders: vec![p0, p1],
                        applications: Vec::new(),
                        declared_functions: Vec::new(),
                    };
                    if let (Some(Value::Term(left_op)), Some(Value::Term(right_op))) = (
                        reader.proof_value(body_left, &rel_bindings, 0),
                        reader.proof_value(body_right, &rel_bindings, 0),
                    ) {
                        drop(reader);
                        custom = Some((left_op, right_op));
                    }
                }
            }
            custom.unwrap_or((Operand::Formal(0), Operand::Formal(1)))
        };
        fn subst_op_operands(op: &Operand, first: &Operand, second: &Operand) -> Operand {
            match op {
                Operand::Formal(0) => first.clone(),
                Operand::Formal(1) => second.clone(),
                Operand::Formal(other) => Operand::Formal(*other),
                Operand::CaseField(idx) => Operand::CaseField(*idx),
                Operand::Constructor(case, args) => Operand::Constructor(
                    *case,
                    args.iter()
                        .map(|a| subst_op_operands(a, first, second))
                        .collect(),
                ),
                Operand::Apply(decl, args) => Operand::Apply(
                    *decl,
                    args.iter()
                        .map(|a| subst_op_operands(a, first, second))
                        .collect(),
                ),
                Operand::ApplyVar(slot, args) => Operand::ApplyVar(
                    *slot,
                    args.iter()
                        .map(|a| subst_op_operands(a, first, second))
                        .collect(),
                ),
                Operand::Record(decl, fields) => Operand::Record(
                    *decl,
                    fields
                        .iter()
                        .map(|a| subst_op_operands(a, first, second))
                        .collect(),
                ),
                Operand::Field(recv, idx, count) => Operand::Field(
                    Box::new(subst_op_operands(recv, first, second)),
                    *idx,
                    *count,
                ),
            }
        }
        let left_var = Operand::Formal(0);
        let right_var = Operand::Formal(1);
        let op_left = Operand::Apply(op_decl, vec![left_var.clone()]);
        let op_right = Operand::Apply(op_decl, vec![right_var.clone()]);
        let mut expected_premises = vec![carrier.equation(
            signature,
            &(
                subst_op_operands(&rel_left_op, &left_var, &right_var),
                subst_op_operands(&rel_right_op, &left_var, &right_var),
            ),
            2,
        )];
        if let Some(op_state) = entry(syntax, op_machine)
            && let Some(op_facts) = proof_facts(syntax, op_machine, op_state)
        {
            let op_params = syntax.items.state_parameters(op_state.parameters);
            if let [op_param_h] = op_params {
                let op_param_name = syntax
                    .items
                    .state_parameter(*op_param_h)
                    .name
                    .as_str(syntax)
                    .to_owned();
                for target_slot in [0usize, 1usize] {
                    let bnd = vec![(
                        op_param_name.clone(),
                        Value::Term(Operand::Formal(target_slot)),
                    )];
                    for &(ref kind, expr) in &op_facts {
                        if *kind != CapabilityContractKind::Requires {
                            continue;
                        }
                        if let ExpressionNode::Call(call) = syntax.expressions.expression(expr)
                            && super::contracts::is_identity(context, expr, call)
                            && let [l, r] = syntax.expressions.expression_handles(call.arguments)
                        {
                            let mut reader = Reader {
                                context,
                                carrier: &carrier,
                                signature,
                                binders: vec!["left".to_owned(), "right".to_owned()],
                                applications: Vec::new(),
                                declared_functions: Vec::new(),
                            };
                            if let (Some(Value::Term(lo)), Some(Value::Term(ro))) = (
                                reader.proof_value(*l, &bnd, 0),
                                reader.proof_value(*r, &bnd, 0),
                            ) {
                                drop(reader);
                                expected_premises.push(carrier.equation(signature, &(lo, ro), 2));
                            }
                        }
                    }
                }
            }
        }
        let expected_goal = carrier.equation(
            signature,
            &(
                subst_op_operands(&rel_left_op, &op_left, &op_right),
                subst_op_operands(&rel_right_op, &op_left, &op_right),
            ),
            2,
        );
        if let Some(law) = signature
            .laws
            .iter_mut()
            .find(|law| law.statement == respects_stmt)
        {
            law.declared = Some(DeclaredLaw {
                premises: expected_premises,
                goal: expected_goal,
                refusal: format!(
                    "the proved equality is not the congruence `{}` needs",
                    machine.name.as_str(syntax)
                ),
            });
        }
        return Ok(());
    }
    if !facts
        .iter()
        .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
        && !machine.boundary
    {
        declare_carrier_function(
            context,
            &carrier,
            signature,
            owner,
            machine,
            &mut Vec::new(),
        )
        .ok_or_else(invalid)?;
        return Ok(());
    }
    let mut reader = Reader {
        context,
        carrier: &carrier,
        signature,
        binders: Vec::new(),
        applications: Vec::new(),
        declared_functions: Vec::new(),
    };
    let mut bindings = Vec::new();
    let mut formal_types: Vec<(u32, usize)> = Vec::new(); // (type_decl, callable_arity)
    for type_param in syntax.items.type_parameters(machine.type_parameters) {
        let Some(arity) = callable_const_param_arity(context, type_param, symbol) else {
            return Err(invalid());
        };
        let name = type_param.name.as_str(syntax).to_owned();
        let slot = reader.binders.len();
        reader.binders.push(name.clone());
        formal_types.push((carrier.data, arity));
        bindings.push((name, Value::Term(Operand::Formal(slot))));
    }
    for &handle in syntax.items.state_parameters(state.parameters) {
        let parameter = syntax.items.state_parameter(handle);
        if parameter.is_mutable {
            return Err(invalid());
        }
        let name = parameter.name.as_str(syntax).to_owned();
        let value = if let Some(ty_decl) = type_decl_for_ref(
            context,
            &carrier,
            reader.signature,
            parameter.type_reference,
        ) {
            let slot = reader.binders.len();
            reader.binders.push(name.clone());
            formal_types.push((ty_decl, 0));
            Value::Term(Operand::Formal(slot))
        } else {
            Value::Input(bindings.len())
        };
        bindings.push((name, value));
    }
    let mentions_result = facts.iter().any(|(kind, expr)| {
        *kind == CapabilityContractKind::Ensures && expr_mentions_ident(syntax, *expr, "result")
    });
    let is_inductive_dispatch = !machine.boundary
        && syntax
            .items
            .statements(state.statements)
            .last()
            .is_some_and(|&stmt_h| {
                if let StatementNode::Dispatch(dispatch_h) = syntax.statements.statement(stmt_h) {
                    let dispatch = syntax.statements.dispatch(*dispatch_h);
                    !dispatch.subjects.is_empty() && dispatch.arms.len() > 1
                } else {
                    false
                }
            });
    let use_law_proof = !machine.boundary
        && machine.type_parameters.is_empty()
        && bindings.len() == reader.binders.len()
        && !state.statements.is_empty()
        && (!mentions_result || is_inductive_dispatch);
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
    } else if use_law_proof {
        if mentions_result {
            let fn_decl = declare_carrier_function(
                context,
                &carrier,
                reader.signature,
                owner,
                machine,
                &mut Vec::new(),
            )
            .ok_or_else(invalid)?;
            let formals: Vec<Operand> = (0..reader.binders.len()).map(Operand::Formal).collect();
            Some(Value::Term(Operand::Apply(fn_decl, formals)))
        } else {
            None
        }
    } else {
        let expects_carrier_result = data_symbol(context, state.return_type) == Some(symbol);
        let value =
            match reader.direct_body(machine, state, &bindings, id, &mut cited) {
                Some(value) => value,
                None if !expects_carrier_result
                    && syntax.items.statements(state.statements).iter().all(
                        |&stmt_h| match syntax.statements.statement(stmt_h) {
                            StatementNode::Call(_) => true,
                            StatementNode::Transition(transfer)
                                if matches!(transfer.guard, TransitionGuardNode::Always)
                                    && transfer.patterns.is_empty() =>
                            {
                                syntax
                                    .statements
                                    .transition_target(transfer.target)
                                    .expression()
                                    .is_some_and(|expr_h| {
                                        matches!(
                                            syntax.expressions.expression(expr_h),
                                            ExpressionNode::Call(_)
                                        )
                                    })
                            }
                            _ => false,
                        },
                    ) =>
                {
                    None
                }
                None => return Err(invalid()),
            };
        if value.is_some() != expects_carrier_result {
            return Err(invalid());
        }
        value
    };
    let mut premises: Vec<LawClause> = Vec::new();
    let mut conclusions: Vec<(LawClause, ExpressionHandle)> = Vec::new();
    for (kind, expression) in facts {
        if kind == CapabilityContractKind::Ensures
            && let Some(value) = &result
        {
            bindings.push(("result".to_owned(), value.clone()))
        }
        let clause = match syntax.expressions.expression(expression) {
            ExpressionNode::Call(call)
                if super::contracts::is_identity(context, expression, call) =>
            {
                let [left_h, right_h] = syntax.expressions.expression_handles(call.arguments)
                else {
                    return Err(invalid());
                };
                if let (Some((left_q, left_inner)), Some((right_q, right_inner))) = (
                    strip_quotient_cast(context, *left_h),
                    strip_quotient_cast(context, *right_h),
                ) && left_q == right_q
                {
                    let Some(Value::Term(left)) = reader.proof_value(left_inner, &bindings, 0)
                    else {
                        return Err(invalid());
                    };
                    let Some(Value::Term(right)) = reader.proof_value(right_inner, &bindings, 0)
                    else {
                        return Err(invalid());
                    };
                    LawClause::QuotientEquality {
                        quotient_name: left_q.to_owned(),
                        left,
                        right,
                    }
                } else {
                    let eq_decl = carrier_for(context, expression)
                        .and_then(|sym| {
                            if sym == carrier.symbol {
                                Some(carrier.data)
                            } else {
                                declare_record(context, &carrier, reader.signature, sym)
                            }
                        })
                        .unwrap_or(carrier.data);
                    let Some(Value::Term(left)) = reader.proof_value(*left_h, &bindings, 0) else {
                        return Err(invalid());
                    };
                    let Some(Value::Term(right)) = reader.proof_value(*right_h, &bindings, 0)
                    else {
                        return Err(invalid());
                    };
                    LawClause::Equality(eq_decl, left, right)
                }
            }
            ExpressionNode::Call(call) if call_leaf_name(syntax, call) == "IsMere" => {
                let [inner_h] = syntax.expressions.expression_handles(call.arguments) else {
                    return Err(invalid());
                };
                let (left, right) = if let Some(pair) =
                    expand_math_relation_call_operands(&mut reader, *inner_h, &bindings, 0)
                {
                    pair
                } else if let ExpressionNode::Call(inner_call) =
                    syntax.expressions.expression(*inner_h)
                    && super::contracts::is_identity(context, *inner_h, inner_call)
                    && let [l, r] = syntax.expressions.expression_handles(inner_call.arguments)
                {
                    let Some(Value::Term(left)) = reader.proof_value(*l, &bindings, 0) else {
                        return Err(invalid());
                    };
                    let Some(Value::Term(right)) = reader.proof_value(*r, &bindings, 0) else {
                        return Err(invalid());
                    };
                    (left, right)
                } else {
                    return Err(invalid());
                };
                LawClause::IsMereEquality(left, right)
            }
            ExpressionNode::Call(_) => {
                let (left, right) =
                    expand_math_relation_call_operands(&mut reader, expression, &bindings, 0)
                        .ok_or_else(invalid)?;
                LawClause::Equality(carrier.data, left, right)
            }
            ExpressionNode::Binary(comparison) if comparison.operator == BinaryOperator::Equal => {
                let Some(Value::Term(left)) = reader.proof_value(comparison.left, &bindings, 0)
                else {
                    return Err(invalid());
                };
                let Some(Value::Term(right)) = reader.proof_value(comparison.right, &bindings, 0)
                else {
                    return Err(invalid());
                };
                LawClause::Equality(carrier.data, left, right)
            }
            _ => return Err(invalid()),
        };
        if kind == CapabilityContractKind::Ensures {
            if result.is_some() {
                bindings.pop();
            }
            conclusions.push((clause, expression));
        } else {
            premises.push(clause);
        }
    }
    if machine.boundary && !reader.applications.is_empty() {
        return Err(invalid());
    }
    let count = reader.binders.len();
    let formal_names = reader.binders;
    let declared_functions = reader.declared_functions;
    while formal_types.len() < count {
        formal_types.push((carrier.data, 0));
    }
    let mut license_in_progress = vec![owner];
    let function_conformance_keys = if !machine.boundary && !declared_functions.is_empty() {
        ensure_conformance_licenses(
            context,
            &carrier,
            signature,
            &declared_functions,
            &mut license_in_progress,
        )
    } else {
        Vec::new()
    };
    let proof = if machine.boundary {
        LawProof::Assumed
    } else if use_law_proof {
        let parameters: Vec<_> = syntax
            .items
            .state_parameters(state.parameters)
            .iter()
            .map(|&handle| syntax.items.state_parameter(handle))
            .collect();
        lower_law_proof(
            context,
            &carrier,
            signature,
            owner,
            machine,
            state,
            &parameters,
            count,
            &function_conformance_keys,
            &mut license_in_progress,
        )
        .ok_or_else(invalid)?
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
    let formals: Vec<TermHandle> = formal_types
        .iter()
        .map(|&(ty_decl, arity)| {
            let base = signature.arena.insert(Term::Constant {
                declaration: ty_decl,
                levels: Vec::new(),
            });
            if arity == 0 {
                base
            } else {
                callable_term_type(signature, base, arity)
            }
        })
        .collect();
    let lower_clause =
        |signature: &mut MathematicalSignature, clause: &LawClause| -> Checked<TermHandle> {
            match clause {
                LawClause::Equality(eq_decl, left, right) => Ok(carrier.equation_typed(
                    signature,
                    *eq_decl,
                    &(left.clone(), right.clone()),
                    count,
                )),
                LawClause::IsMereEquality(left, right) => {
                    let prop = carrier.equation(signature, &(left.clone(), right.clone()), count);
                    let prop_1 = shift(&mut signature.arena, prop, 0, 1);
                    let prop_2 = shift(&mut signature.arena, prop, 0, 2);
                    let var_1 = signature.arena.insert(Term::Variable(1));
                    let var_0 = signature.arena.insert(Term::Variable(0));
                    let eq = signature.arena.insert(Term::Id {
                        ty: prop_2,
                        left: var_1,
                        right: var_0,
                    });
                    let inner = signature.arena.insert(Term::Pi {
                        domain: prop_1,
                        codomain: eq,
                    });
                    Ok(signature.arena.insert(Term::Pi {
                        domain: prop,
                        codomain: inner,
                    }))
                }
                LawClause::QuotientEquality {
                    quotient_name,
                    left,
                    right,
                } => {
                    let (quotient_decl, family) =
                        ensure_quotient_declaration(context, &carrier, signature, quotient_name)
                            .ok_or_else(invalid)?;
                    let left_term = carrier.term(signature, left, count);
                    let right_term = carrier.term(signature, right, count);
                    let projected_left = family.project(&mut signature.arena, left_term);
                    let projected_right = family.project(&mut signature.arena, right_term);
                    let quotient_ty = signature.arena.insert(Term::Constant {
                        declaration: quotient_decl,
                        levels: Vec::new(),
                    });
                    Ok(signature.arena.insert(Term::Id {
                        ty: quotient_ty,
                        left: projected_left,
                        right: projected_right,
                    }))
                }
            }
        };
    let mut lowered_premises = Vec::with_capacity(premises.len());
    for fact in &premises {
        lowered_premises.push(lower_clause(signature, fact)?);
    }
    let premises = lowered_premises;
    let law_keys = machine_conformance_keys(context, machine, carrier.symbol);
    for (clause, (equation, expr_handle)) in conclusions.iter().enumerate() {
        let goal = lower_clause(signature, equation)?;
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
            text: render_expr_text(syntax, *expr_handle),
            source: Some(machine.name.source_span()),
        });
        if !law_keys.is_empty()
            && let Some((operation, op_law)) = operand_law(&signature.arena, proposition)
        {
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
                signature.licenses.sort_by_key(|license| license.statement);
            }
        }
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
        let facts = proof_facts(syntax, target, target_state)?;
        // Public functions are not internal law declarations. A discarded
        // pure result can be checked as a value without importing any of its
        // postconditions. Calls with premises still need citation evidence.
        let public_value = target.is_public
            && !target.boundary
            && has_proof_signature(target)
            && facts
                .iter()
                .all(|(kind, _)| *kind == CapabilityContractKind::Ensures);
        if facts.is_empty() || public_value {
            if !discards_result {
                return None;
            }
            self.proof_value(expression, bindings, 0)?;
            return Some(());
        }
        // Internal citations must refer to an already lowered law. The kernel
        // checks its instantiated premises at the citation site.
        let void_or_discarded = discards_result || !target_state.return_type.is_valid();
        if !target.boundary
            && (!void_or_discarded
                || law_carrier(context, target) != Some(self.carrier.symbol)
                || find_existing_law_statement(self.signature, owner).is_none())
        {
            return None;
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
        let mut local_bindings = bindings.to_vec();
        let statements = syntax.items.statements(state.statements);
        for (position, &handle) in statements.iter().enumerate() {
            let expression = match syntax.statements.statement(handle) {
                StatementNode::LocalData(local) => {
                    if !local.initial_value.is_valid() {
                        return None;
                    }
                    let val = self.proof_value(local.initial_value, &local_bindings, 0)?;
                    local_bindings.push((local.name.as_str(syntax).to_owned(), val));
                    continue;
                }
                StatementNode::Call(statement) => {
                    self.direct_call(
                        statement.expression,
                        statement.discards_result,
                        &local_bindings,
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
                return self.proof_value(expression, &local_bindings, 0).map(Some);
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
        || (!machine.type_parameters.is_empty()
            && !is_callable_generic_proof_machine(context, machine))
        || machine.boundary
        || machine.bodyless
    {
        return None;
    }
    let syntax = context.syntax;
    let state = entry(syntax, machine)?;
    let ret_decl = type_decl_for_ref(context, carrier, signature, state.return_type)?;
    let parameters: Vec<_> = syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .map(|&handle| syntax.items.state_parameter(handle))
        .collect();
    let mut param_decls = Vec::with_capacity(parameters.len());
    for parameter in &parameters {
        let decl = type_decl_for_ref(context, carrier, signature, parameter.type_reference)?;
        param_decls.push(decl);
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
        &param_decls,
        ret_decl,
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
    param_decls: &[u32],
    ret_decl: u32,
    in_progress: &mut Vec<u32>,
) -> Option<u32> {
    let syntax = context.syntax;
    let mut callable_params: Vec<(String, usize)> = Vec::new();
    for type_param in syntax.items.type_parameters(machine.type_parameters) {
        let arity = callable_const_param_arity(context, type_param, carrier.symbol)?;
        callable_params.push((type_param.name.as_str(syntax).to_owned(), arity));
    }
    let callable_count = callable_params.len();
    let count = callable_count + parameters.len();
    let carrier_ty = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let ret_ty = signature.arena.insert(Term::Constant {
        declaration: ret_decl,
        levels: Vec::new(),
    });
    let statements = syntax.items.statements(state.statements);
    let (tail_statement, leading_locals) = statements.split_last()?;
    let mut initial_bindings: Vec<(String, RecursionBinding)> = Vec::with_capacity(count);
    for (index, (name, _)) in callable_params.iter().enumerate() {
        let term = signature
            .arena
            .insert(Term::Variable((count - 1 - index) as u32));
        initial_bindings.push((name.clone(), RecursionBinding::Term(term)));
    }
    for (index, parameter) in parameters.iter().enumerate() {
        let term = signature.arena.insert(Term::Variable(
            (count - 1 - (callable_count + index)) as u32,
        ));
        initial_bindings.push((
            parameter.name.as_str(syntax).to_owned(),
            RecursionBinding::Term(term),
        ));
    }
    for &local_stmt in leading_locals {
        match syntax.statements.statement(local_stmt) {
            StatementNode::LocalData(local) => {
                if !local.initial_value.is_valid() {
                    return None;
                }
                let term = lower_function_expr(
                    context,
                    carrier,
                    signature,
                    machine,
                    ret_ty,
                    local.initial_value,
                    &initial_bindings,
                    None,
                    in_progress,
                    0,
                )?;
                initial_bindings.push((
                    local.name.as_str(syntax).to_owned(),
                    RecursionBinding::Term(term),
                ));
            }
            StatementNode::Call(_)
            | StatementNode::Assignment(_)
            | StatementNode::ProofOutputBindingStatement(_) => {}
            _ => return None,
        }
    }
    let (body_term, cases) = match syntax.statements.statement(*tail_statement) {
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
                let term = lower_function_expr(
                    context,
                    carrier,
                    signature,
                    machine,
                    ret_ty,
                    expr,
                    &initial_bindings,
                    None,
                    in_progress,
                    0,
                )?;
                (term, None)
            } else {
                if callable_count > 0 || !leading_locals.is_empty() {
                    return None;
                }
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
                let mut landing = ret_ty;
                for &other_index in others.iter().rev() {
                    let other_ty = signature.arena.insert(Term::Constant {
                        declaration: param_decls[other_index],
                        levels: Vec::new(),
                    });
                    landing = signature.arena.insert(Term::Pi {
                        domain: other_ty,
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
                        machine,
                        ret_ty,
                        target_expr,
                        &bindings,
                        Some(recursion_ctx),
                        in_progress,
                        0,
                    )?;
                    for &other_index in others.iter().rev() {
                        let other_ty = signature.arena.insert(Term::Constant {
                            declaration: param_decls[other_index],
                            levels: Vec::new(),
                        });
                        branch_body = signature.arena.insert(Term::Lambda {
                            domain: other_ty,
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
            let term = lower_function_expr(
                context,
                carrier,
                signature,
                machine,
                ret_ty,
                expr,
                &initial_bindings,
                None,
                in_progress,
                0,
            )?;
            (term, None)
        }
        StatementNode::Expression(expr) => {
            let term = lower_function_expr(
                context,
                carrier,
                signature,
                machine,
                ret_ty,
                *expr,
                &initial_bindings,
                None,
                in_progress,
                0,
            )?;
            (term, None)
        }
        _ => return None,
    };
    let mut full_term = body_term;
    let mut full_type = ret_ty;
    for &param_decl in param_decls.iter().rev() {
        let param_ty = signature.arena.insert(Term::Constant {
            declaration: param_decl,
            levels: Vec::new(),
        });
        full_term = signature.arena.insert(Term::Lambda {
            domain: param_ty,
            body: full_term,
        });
        full_type = signature.arena.insert(Term::Pi {
            domain: param_ty,
            codomain: full_type,
        });
    }
    for &(_, arity) in callable_params.iter().rev() {
        let fn_ty = callable_term_type(signature, carrier_ty, arity);
        full_term = signature.arena.insert(Term::Lambda {
            domain: fn_ty,
            body: full_term,
        });
        full_type = signature.arena.insert(Term::Pi {
            domain: fn_ty,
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

fn shift_recursion_binding(
    signature: &mut MathematicalSignature,
    binding: &RecursionBinding,
    amount: u32,
) -> RecursionBinding {
    if amount == 0 {
        return binding.clone();
    }
    match binding {
        RecursionBinding::Term(term) => {
            RecursionBinding::Term(shift(&mut signature.arena, *term, 0, amount))
        }
        RecursionBinding::CaseField { field_index, term } => RecursionBinding::CaseField {
            field_index: *field_index,
            term: shift(&mut signature.arena, *term, 0, amount),
        },
    }
}

fn lower_nested_function_body<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    enclosing_machine: &'syntax Machine,
    state: &'syntax State,
    ret_ty: TermHandle,
    bindings: &[(String, RecursionBinding)],
    recursion: Option<(u32, &'syntax Machine, usize, &[Option<TermHandle>])>,
    in_progress: &mut Vec<u32>,
    depth: u32,
) -> Option<TermHandle> {
    if depth >= 64 {
        return None;
    }
    let syntax = context.syntax;
    let statements = syntax.items.statements(state.statements);
    let (tail_statement, leading) = statements.split_last()?;
    let mut local_bindings = bindings.to_vec();
    for &stmt_h in leading {
        match syntax.statements.statement(stmt_h) {
            StatementNode::LocalData(local) => {
                if !local.initial_value.is_valid() {
                    return None;
                }
                let term = lower_function_expr(
                    context,
                    carrier,
                    signature,
                    enclosing_machine,
                    ret_ty,
                    local.initial_value,
                    &local_bindings,
                    recursion,
                    in_progress,
                    depth + 1,
                )?;
                local_bindings.push((
                    local.name.as_str(syntax).to_owned(),
                    RecursionBinding::Term(term),
                ));
            }
            StatementNode::Call(_)
            | StatementNode::Assignment(_)
            | StatementNode::ProofOutputBindingStatement(_) => {}
            _ => return None,
        }
    }
    match syntax.statements.statement(*tail_statement) {
        StatementNode::Transition(transfer)
            if matches!(transfer.guard, TransitionGuardNode::Always)
                && transfer.patterns.is_empty() =>
        {
            let expr = syntax
                .statements
                .transition_target(transfer.target)
                .expression()?;
            lower_function_expr(
                context,
                carrier,
                signature,
                enclosing_machine,
                ret_ty,
                expr,
                &local_bindings,
                recursion,
                in_progress,
                depth + 1,
            )
        }
        StatementNode::Expression(expr) => lower_function_expr(
            context,
            carrier,
            signature,
            enclosing_machine,
            ret_ty,
            *expr,
            &local_bindings,
            recursion,
            in_progress,
            depth + 1,
        ),
        StatementNode::Dispatch(dispatch_h) => {
            let dispatch = syntax.statements.dispatch(*dispatch_h);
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
                return lower_function_expr(
                    context,
                    carrier,
                    signature,
                    enclosing_machine,
                    ret_ty,
                    expr,
                    &local_bindings,
                    recursion,
                    in_progress,
                    depth + 1,
                );
            }
            let [subject_expr] = syntax.statements.expression_handles(dispatch.subjects) else {
                return None;
            };
            let subject_term = lower_function_expr(
                context,
                carrier,
                signature,
                enclosing_machine,
                ret_ty,
                *subject_expr,
                &local_bindings,
                recursion,
                in_progress,
                depth + 1,
            )?;
            let carrier_ty = signature.arena.insert(Term::Constant {
                declaration: carrier.data,
                levels: Vec::new(),
            });
            let inner_motive = signature.arena.insert(Term::Lambda {
                domain: carrier_ty,
                body: ret_ty,
            });
            let mut inner_branches = Vec::with_capacity(carrier.shape.cases());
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
                let target_expr = syntax
                    .statements
                    .transition_target(arm.target)
                    .expression()?;
                let arity = carrier.shape.arity(case_index);
                // PlainData::branch introduces `arity` field binders + `arity` hypothesis binders.
                let introduced = arity * 2;
                let mut arm_bindings: Vec<(String, RecursionBinding)> = local_bindings
                    .iter()
                    .map(|(name, binding)| {
                        (
                            name.clone(),
                            shift_recursion_binding(signature, binding, introduced),
                        )
                    })
                    .collect();
                let shifted_hypotheses: Vec<Option<TermHandle>> = recursion
                    .map(|(_, _, _, hyps)| {
                        hyps.iter()
                            .map(|opt| opt.map(|h| shift(&mut signature.arena, h, 0, introduced)))
                            .collect()
                    })
                    .unwrap_or_default();
                let arm_recursion = recursion
                    .map(|(sym, mach, subj, _)| (sym, mach, subj, shifted_hypotheses.as_slice()));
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
                        let field_term = carrier.shape.field(
                            &mut signature.arena,
                            case_index,
                            field_idx as u32,
                            0,
                        );
                        arm_bindings.push((
                            ident.as_str(syntax).to_owned(),
                            RecursionBinding::Term(field_term),
                        ));
                    }
                }
                let branch_body = lower_function_expr(
                    context,
                    carrier,
                    signature,
                    enclosing_machine,
                    ret_ty,
                    target_expr,
                    &arm_bindings,
                    arm_recursion,
                    in_progress,
                    depth + 1,
                )?;
                inner_branches.push(carrier.shape.branch(
                    &mut signature.arena,
                    carrier.data,
                    inner_motive,
                    case_index,
                    branch_body,
                ));
            }
            Some(carrier.shape.induct(
                &mut signature.arena,
                carrier.data,
                inner_motive,
                &inner_branches,
                subject_term,
            ))
        }
        _ => None,
    }
}

fn lower_function_expr<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    enclosing_machine: &'syntax Machine,
    ret_ty: TermHandle,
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
            if matches!(
                syntax.expressions.expression(member.receiver),
                ExpressionNode::SavedSubject(_)
            ) {
                let field_name = member.member.as_str(syntax);
                return bindings
                    .iter()
                    .rev()
                    .find(|(binding_name, _)| binding_name == field_name)
                    .map(|(_, binding)| match binding {
                        RecursionBinding::Term(term) | RecursionBinding::CaseField { term, .. } => {
                            *term
                        }
                    });
            }
            let recv_type = context.effective_expression_type(None, member.receiver)?;
            let recv_row = context.typed.type_pool.row(recv_type)?;
            if matches!(recv_row.kind, TypeKind::Data | TypeKind::GenericInstance)
                && record_carrier(context, recv_row.data_first) == Some(carrier.symbol)
            {
                let field_names = record_field_names(context, recv_row.data_first)?;
                let field_idx = field_names
                    .iter()
                    .position(|&name| name == member.member.as_str(syntax))?;
                let recv = lower_function_expr(
                    context,
                    carrier,
                    signature,
                    enclosing_machine,
                    ret_ty,
                    member.receiver,
                    bindings,
                    recursion,
                    in_progress,
                    depth + 1,
                )?;
                return Some(
                    signature
                        .arena
                        .tuple_component(recv, field_idx, field_names.len()),
                );
            }
            None
        }
        ExpressionNode::StructLiteral(literal) => {
            let symbol = context
                .resolved
                .expression_symbol(context.dense_index, expression)?;
            if let Some((owner, ordinal)) = context.resolved.variant_owner(symbol) {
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
                        enclosing_machine,
                        ret_ty,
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
                return Some(function);
            }
            if record_carrier(context, symbol.raw()) == Some(carrier.symbol) {
                declare_record(context, carrier, signature, symbol.raw())?;
                let field_names = record_field_names(context, symbol.raw())?;
                let fields = syntax.expressions.struct_fields(literal.fields);
                if fields.len() != field_names.len() {
                    return None;
                }
                let mut field_terms = Vec::with_capacity(field_names.len());
                for &expected in &field_names {
                    let field = fields
                        .iter()
                        .find(|field| field.name.as_str(syntax) == expected)?;
                    let arg = lower_function_expr(
                        context,
                        carrier,
                        signature,
                        enclosing_machine,
                        ret_ty,
                        field.value,
                        bindings,
                        recursion,
                        in_progress,
                        depth + 1,
                    )?;
                    field_terms.push(arg);
                }
                return signature.arena.tuple(&field_terms);
            }
            None
        }
        ExpressionNode::Call(call) => {
            let arg_handles = syntax.expressions.expression_handles(call.arguments);
            // Inline nested helper state machines inside `enclosing_machine`
            // (e.g. `divide_next(prev, k, q, c)`, `gcd_within_step(prev, a, b)`, `mod_of(a, k)`).
            let nested_callee_name = if !call.target.as_str(syntax).is_empty() {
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
            if !nested_callee_name.is_empty()
                && let Some(nested) = enclosing_machine
                    .nested_machines
                    .handles()
                    .filter_map(|item_handle| match syntax.items.item(item_handle) {
                        Item::Machine(nested_machine) => Some(nested_machine),
                        _ => None,
                    })
                    .find(|nested| nested.name.as_str(syntax) == nested_callee_name)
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
                    for (&param, &arg_expr) in nested_params.iter().zip(arg_handles.iter()) {
                        let bound = if let ExpressionNode::Name { members, .. } =
                            syntax.expressions.expression(arg_expr)
                            && let [ident] = syntax.expressions.identifier_path_members(*members)
                            && let Some((_, existing)) = bindings
                                .iter()
                                .rev()
                                .find(|(name, _)| name == ident.as_str(syntax))
                        {
                            existing.clone()
                        } else {
                            let term = lower_function_expr(
                                context,
                                carrier,
                                signature,
                                enclosing_machine,
                                ret_ty,
                                arg_expr,
                                bindings,
                                recursion,
                                in_progress,
                                depth + 1,
                            )?;
                            RecursionBinding::Term(term)
                        };
                        nested_bindings.push((param.name.as_str(syntax).to_owned(), bound));
                    }
                    return lower_nested_function_body(
                        context,
                        carrier,
                        signature,
                        enclosing_machine,
                        nested_state,
                        ret_ty,
                        &nested_bindings,
                        recursion,
                        in_progress,
                        depth + 1,
                    );
                }
            }
            if !call.receiver.is_valid()
                && call.machine_arguments.is_empty()
                && let callee_name = call_unqualified_name(syntax, call)
                && !callee_name.is_empty()
                && let Some((_, binding)) = bindings
                    .iter()
                    .rev()
                    .find(|(binding_name, _)| binding_name == callee_name)
            {
                let mut function = match binding {
                    RecursionBinding::Term(term) | RecursionBinding::CaseField { term, .. } => {
                        *term
                    }
                };
                for &arg_handle in arg_handles {
                    let arg = lower_function_expr(
                        context,
                        carrier,
                        signature,
                        enclosing_machine,
                        ret_ty,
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
                return Some(function);
            }
            let target_symbol_opt = call_target_machine_symbol(context, expression, call);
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
                        enclosing_machine,
                        ret_ty,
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
                    enclosing_machine,
                    ret_ty,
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
    in_progress: &mut Vec<u32>,
) -> Vec<(u32, ConformanceKey)> {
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
        return function_conformance_keys;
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

    // Lower every law machine satisfying those conformances in two tiers:
    // pass 0 lowers laws with <= 2 parameters or single-operation laws
    // (commutativity / associativity / identities), and pass 1 lowers
    // multi-operation laws (distributivity) — skipping pass 1 when the caller
    // in `in_progress` is itself a pass-0 law so `add_comm` / `add_assoc` are
    // licensed before `mul_distributes`.
    let caller_is_base_law = in_progress.first().is_some_and(|&caller_sym| {
        context
            .item_for_symbol(caller_sym)
            .and_then(|h| match syntax.items.item(h) {
                Item::Machine(m) => entry(syntax, m),
                _ => None,
            })
            .is_some_and(|st| {
                let name = context
                    .item_for_symbol(caller_sym)
                    .and_then(|h| match syntax.items.item(h) {
                        Item::Machine(m) => Some(m.name.as_str(syntax)),
                        _ => None,
                    })
                    .unwrap_or_default();
                !name.contains("distribut")
                    && syntax.items.state_parameters(st.parameters).len() <= 3
            })
    });
    let max_pass = if caller_is_base_law { 1 } else { 2 };
    for pass in 0..max_pass {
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
            let is_distributes = law_machine.name.as_str(syntax).contains("distribut");
            if (pass == 0 && is_distributes) || (pass == 1 && !is_distributes) {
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
                in_progress,
            );
        }
    }
    signature.licenses.sort_by_key(|license| license.statement);
    function_conformance_keys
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
            conclusions.push(((left, right), expression));
        } else {
            premises.push((left, right));
        }
    }
    let count = reader.binders.len();
    let formal_names = reader.binders;

    let proof = match lower_law_proof(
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
    ) {
        Some(proof) => proof,
        None => {
            in_progress.pop();
            return None;
        }
    };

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
    for (clause_index, (equation, expr_handle)) in conclusions.iter().enumerate() {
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
            text: render_expr_text(syntax, *expr_handle),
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
                let mut split = None;
                let case_source = Some(arm.source_span);
                if let Some(target_expr) =
                    syntax.statements.transition_target(arm.target).expression()
                    && !collect_case_body_from_expr(
                        context,
                        carrier,
                        signature,
                        law_symbol,
                        machine,
                        target_expr,
                        &arm_bindings,
                        formals_count,
                        arity,
                        Some((subject_index, arity)),
                        function_conformance_keys,
                        in_progress,
                        &mut citations,
                        &mut split,
                    )
                {
                    return None;
                }
                cases.push(LawCase {
                    citations,
                    field_names,
                    source: case_source,
                    split,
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
    let mut split = None;
    for &stmt_handle in statements {
        if !collect_case_body_from_statement(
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
            &mut split,
        ) {
            return None;
        }
    }
    Some(LawProof::Direct(LawCase {
        citations,
        field_names: Vec::new(),
        source: Some(machine.name.source_span()),
        split,
    }))
}

fn collect_case_body_from_statement<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    law_symbol: u32,
    enclosing_machine: &'syntax Machine,
    statement_handle: syntax_trees::statement::StatementHandle,
    bindings: &[(String, Value)],
    formals_count: usize,
    extra_fields: usize,
    induction_subject: Option<(usize, usize)>,
    function_conformance_keys: &[(u32, ConformanceKey)],
    in_progress: &mut Vec<u32>,
    citations: &mut Vec<Citation>,
    split_out: &mut Option<LawSplit>,
) -> bool {
    let syntax = context.syntax;
    match syntax.statements.statement(statement_handle) {
        StatementNode::Call(call_stmt) => collect_case_body_from_expr(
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
            split_out,
        ),
        StatementNode::Assignment(assign) => collect_case_body_from_expr(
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
            split_out,
        ),
        StatementNode::ProofOutputBindingStatement(binding_stmt) => collect_case_body_from_expr(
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
            split_out,
        ),
        StatementNode::Expression(expr) => collect_case_body_from_expr(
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
            split_out,
        ),
        StatementNode::Transition(transfer) => {
            if let Some(expr) = syntax
                .statements
                .transition_target(transfer.target)
                .expression()
            {
                return collect_case_body_from_expr(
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
                    split_out,
                );
            }
            true
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = syntax.statements.dispatch(*dispatch_handle);
            if dispatch.subjects.is_empty()
                && let [arm] = dispatch.arms.as_ref()
                && let Some(expr) = syntax.statements.transition_target(arm.target).expression()
            {
                return collect_case_body_from_expr(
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
                    split_out,
                );
            } else if let [subject_expr] = syntax.statements.expression_handles(dispatch.subjects) {
                let mut reader = Reader {
                    context,
                    carrier,
                    signature,
                    binders: Vec::new(),
                    applications: Vec::new(),
                    declared_functions: Vec::new(),
                };
                let subject_val = reader.proof_value(*subject_expr, bindings, 0);
                drop(reader);
                let subject = match subject_val {
                    Some(Value::Term(Operand::Formal(slot))) => {
                        Some(SplitSubject::Name(slot as u32))
                    }
                    Some(Value::Term(Operand::CaseField(idx))) => {
                        Some(SplitSubject::Name((formals_count + idx) as u32))
                    }
                    Some(Value::Term(operand)) => Some(SplitSubject::Value(
                        carrier.term_with_extra(signature, &operand, formals_count, extra_fields),
                    )),
                    _ => None,
                };
                if let Some(subject) = subject {
                    let mut nested_cases = Vec::with_capacity(carrier.shape.cases());
                    let mut all_arms_ok = true;
                    for case_index in 0..carrier.shape.cases() {
                        let Some(expected_ordinal) = u32::try_from(case_index).ok() else {
                            all_arms_ok = false;
                            break;
                        };
                        let expected_variant = (carrier.symbol, expected_ordinal);
                        let Some(arm) = dispatch.arms.iter().find(|arm| {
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
                        }) else {
                            all_arms_ok = false;
                            break;
                        };
                        let arity = carrier.shape.arity(case_index) as usize;
                        let mut arm_bindings = bindings.to_vec();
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
                                let Some(field_idx) = (if field_name.is_empty() {
                                    (position < case_field_names.len()).then_some(position)
                                } else {
                                    case_field_names
                                        .iter()
                                        .position(|&expected| expected == field_name)
                                }) else {
                                    all_arms_ok = false;
                                    break;
                                };
                                let MatchFieldAction::Bind(ident) = &field_pattern.action else {
                                    continue;
                                };
                                let bound_name = ident.as_str(syntax).to_owned();
                                field_names[field_idx] = bound_name.clone();
                                arm_bindings.push((
                                    bound_name,
                                    Value::Term(Operand::CaseField(extra_fields + field_idx)),
                                ));
                            }
                        }
                        if !all_arms_ok {
                            break;
                        }
                        let mut arm_citations = Vec::new();
                        let mut arm_split = None;
                        let arm_source = Some(arm.source_span);
                        if let Some(target_expr) =
                            syntax.statements.transition_target(arm.target).expression()
                            && !collect_case_body_from_expr(
                                context,
                                carrier,
                                signature,
                                law_symbol,
                                enclosing_machine,
                                target_expr,
                                &arm_bindings,
                                formals_count,
                                extra_fields + arity,
                                induction_subject,
                                function_conformance_keys,
                                in_progress,
                                &mut arm_citations,
                                &mut arm_split,
                            )
                        {
                            return false;
                        }
                        nested_cases.push(LawCase {
                            citations: arm_citations,
                            field_names,
                            source: arm_source,
                            split: arm_split,
                        });
                    }
                    if all_arms_ok {
                        *split_out = Some(LawSplit {
                            subject,
                            data: carrier.data,
                            cases: nested_cases,
                        });
                    }
                }
            }
            true
        }
        _ => true,
    }
}

fn collect_case_body_from_expr<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    law_symbol: u32,
    enclosing_machine: &'syntax Machine,
    expr_handle: ExpressionHandle,
    bindings: &[(String, Value)],
    formals_count: usize,
    extra_fields: usize,
    induction_subject: Option<(usize, usize)>,
    function_conformance_keys: &[(u32, ConformanceKey)],
    in_progress: &mut Vec<u32>,
    citations: &mut Vec<Citation>,
    split_out: &mut Option<LawSplit>,
) -> bool {
    let syntax = context.syntax;
    match syntax.expressions.expression(expr_handle) {
        ExpressionNode::StructLiteral(literal) => {
            for field in syntax.expressions.struct_fields(literal.fields) {
                if !collect_case_body_from_expr(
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
                    split_out,
                ) {
                    return false;
                }
            }
            true
        }
        ExpressionNode::Call(call) => {
            let arg_handles = syntax.expressions.expression_handles(call.arguments);
            // Check if this calls a nested helper state machine inside `enclosing_machine`
            // (e.g. `comm_base(b)`, `comm_step(prev, b)`, `after_a(pred, b, c)`).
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
                            if !collect_case_body_from_statement(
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
                                split_out,
                            ) {
                                return false;
                            }
                        }
                        return true;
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
                    return true;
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
                && let Some((subject_index, outer_arity)) = induction_subject
                && let Some(Operand::CaseField(field_idx)) = arg_operands.get(subject_index)
                && *field_idx < outer_arity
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
                return true;
            }

            if let Some(target_symbol) = target_symbol_opt {
                if in_progress.contains(&target_symbol) && target_symbol != law_symbol {
                    return false;
                }
                if let Some(helper_item) = context.item_for_symbol(target_symbol)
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
            true
        }
        _ => true,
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
