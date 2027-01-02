// Lowers constructor equalities, recursive carrier functions, and quotient
// equivalences over proof-only recursive data into the `MathematicalSignature`
// checked by Stage 06.
use mathematical_kernel::{
    Declaration, Level, PlainData, PlainField, QuotientFamily, Sort, Term, TermHandle, shift,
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
    Field(std::sync::Arc<Operand>, usize, usize),
    QuotientProject(u32, std::sync::Arc<Operand>),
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
            Operand::QuotientProject(quotient_decl, representative) => {
                let rep = self.term_with_extra(signature, representative, count, extra_fields);
                let family = signature
                    .quotient_family_for(*quotient_decl)
                    .expect("declared quotient entry for projection");
                family.project(&mut signature.arena, rep)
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
mod carrier_functions;
mod fuel_unfolding;
pub(super) mod implications;
mod law_clauses;
mod pointwise;
mod proof_machines;
mod reader;
mod trait_laws;

use carrier_functions::*;
use fuel_unfolding::*;
use law_clauses::*;
use proof_machines::*;
use reader::*;

pub(in crate::side_table_lowering) use trait_laws::{
    has_identity_ensures_clause, is_abstract_trait_law,
};
pub(super) mod quotient_contracts;
pub(in crate::side_table_lowering) mod quotient_induct;
use crate::Unserved;
use semantic_vocabulary::MachineId;
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern,
};
use syntax_trees::item::{CapabilityContractKind, DataMember, Item, Machine, ProofFact, State};
use syntax_trees::statement::{StatementNode, TransitionGuardNode};
use syntax_trees::types::TypeReferenceHandle;
use terminal_check_tables::Checked;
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
                ) && entry.name.as_ref() == name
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
                        name: Box::from("integer"),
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
                name: Box::from(name),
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
        if let Some((position, existing_shape)) =
            signature
                .entries
                .iter()
                .enumerate()
                .find_map(|(pos, entry)| match &entry.kind {
                    SignatureEntryKind::Data {
                        declaration, shape, ..
                    } if *declaration == SymbolHandle::from_parts(symbol, 1) => {
                        Some((pos, shape.clone()))
                    }
                    _ => None,
                })
        {
            let mut cases = Vec::new();
            let mut field_name_offsets = vec![0u32];
            let mut field_names = Vec::new();
            for member in context.syntax.items.data_members(definition.members) {
                let DataMember::Variant(variant) = member else {
                    return None;
                };
                let payload = context.syntax.items.data_payload_fields(variant.payload);
                field_names.extend(
                    payload
                        .iter()
                        .map(|field| field.name.as_str(context.syntax)),
                );
                field_name_offsets.push(u32::try_from(field_names.len()).ok()?);
                cases.push(variant.name.as_str(context.syntax));
            }
            return Some(Self {
                symbol,
                data: u32::try_from(position).ok()?,
                shape: existing_shape,
                cases,
                field_name_offsets,
                field_names,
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
        let declarations = shape.declarations(&mut signature.arena, data);
        for declaration in declarations {
            let position = signature.declarations.len() as u32;
            let (kind, label) = if position == data {
                (
                    SignatureEntryKind::Data {
                        declaration: SymbolHandle::from_parts(symbol, 1),
                        shape: shape.clone(),
                        type_identity: Box::from(name),
                    },
                    Box::from(name),
                )
            } else if let Some(case) =
                (0..cases.len()).find(|&case| shape.constructor_entry(data, case) == position)
            {
                (
                    SignatureEntryKind::Constructor {
                        data,
                        case: case as u32,
                    },
                    format!("{name}::{}", cases[case]).into_boxed_str(),
                )
            } else {
                (
                    SignatureEntryKind::Encoding { data },
                    format!("{name} induction").into_boxed_str(),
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
    Family(usize),
    Partial { symbol: u32, arguments: Vec<Value> },
    Case { owner: u32, ordinal: u32 },
    CarrierFunction(u32),
}

struct Reader<'a, 'sig, 'syntax> {
    context: &'a SideTableContext<'syntax>,
    carrier: &'a Inductive<'syntax>,
    signature: &'sig mut MathematicalSignature,

    binders: Vec<&'a str>, // Universally quantified carrier formals and opaque-call variables.
    // Each opaque application is universally quantified. We reuse a variable
    // only when both the declaration span and immutable inputs match.
    applications: Vec<(source_text::SourceSpan, Vec<Value>, Option<usize>, u32)>,
    declared_functions: Vec<(u32, u32)>, // `(machine_symbol, signature_declaration_index)`.
    inline_reduce: bool,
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

fn flat_record_carrier(context: &SideTableContext<'_>, symbol: u32) -> Option<u32> {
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

fn record_carrier(context: &SideTableContext<'_>, symbol: u32) -> Option<u32> {
    record_carrier_inner(context, symbol, &mut Vec::new())
}

fn record_carrier_inner(
    context: &SideTableContext<'_>,
    symbol: u32,
    active: &mut Vec<u32>,
) -> Option<u32> {
    if active.contains(&symbol) {
        return None;
    }
    let item_handle = context.item_for_symbol(symbol)?;
    let Item::Data(definition) = context.syntax.items.item(item_handle) else {
        return None;
    };
    if !definition.type_parameters.is_empty()
        || definition.quotient.is_some()
        || !definition.requires_facts.is_empty()
    {
        return None;
    }
    active.push(symbol);
    let mut found_carrier: Option<u32> = None;
    for member in context.syntax.items.data_members(definition.members) {
        let DataMember::Field(field) = member else {
            active.pop();
            return None;
        };
        if field.relevance == language_core::BindingRelevance::Erased {
            continue;
        }
        let Some(field_sym) = data_symbol(context, field.type_reference) else {
            active.pop();
            return None;
        };
        let carrier = if is_recursive(context, field_sym) {
            field_sym
        } else {
            let Some(nested) = record_carrier_inner(context, field_sym, active) else {
                active.pop();
                return None;
            };
            nested
        };
        if let Some(prev) = found_carrier {
            if prev != carrier {
                active.pop();
                return None;
            }
        } else {
            found_carrier = Some(carrier);
        }
    }
    active.pop();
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
    declare_record_fields(context, carrier, signature, record_symbol, &mut Vec::new())
}

fn declare_record_fields(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    record_symbol: u32,
    active: &mut Vec<u32>,
) -> Option<u32> {
    if active.contains(&record_symbol) {
        return None;
    }
    let item_handle = context.item_for_symbol(record_symbol)?;
    let Item::Data(definition) = context.syntax.items.item(item_handle) else {
        return None;
    };
    if !definition.type_parameters.is_empty()
        || definition.quotient.is_some()
        || !definition.requires_facts.is_empty()
    {
        return None;
    }
    let handle = SymbolHandle::from_parts(record_symbol, 1);
    active.push(record_symbol);
    let mut fields = Vec::new();
    for member in context.syntax.items.data_members(definition.members) {
        let DataMember::Field(field) = member else {
            active.pop();
            return None;
        };
        if field.relevance == language_core::BindingRelevance::Erased {
            continue;
        }
        let Some(symbol) = data_symbol(context, field.type_reference) else {
            active.pop();
            return None;
        };
        let declaration = if symbol == carrier.symbol {
            carrier.data
        } else if let Some(nested) =
            declare_record_fields(context, carrier, signature, symbol, active)
        {
            nested
        } else {
            active.pop();
            return None;
        };
        fields.push(signature.arena.insert(Term::Constant {
            declaration,
            levels: Vec::new(),
        }));
    }
    active.pop();
    if fields.is_empty() {
        return None;
    }
    if let Some(entry_index) = signature.entries.iter().position(|entry| {
        matches!(
            &entry.kind,
            SignatureEntryKind::Record {
                declaration,
                strict_conditions: 0,
                ..
            } if *declaration == handle
        )
    }) {
        return u32::try_from(entry_index).ok();
    }
    let value_type = signature.arena.product_type(&fields)?;
    let universe = signature
        .arena
        .insert(Term::Sort(Sort::Type(Level::Constant(0))));
    let name = definition.name.as_str(context.syntax).to_owned();
    let position = u32::try_from(signature.declarations.len()).ok()?;
    let name = name.into_boxed_str();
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
        .push(Declaration::definition(0, universe, value_type));
    Some(position)
}

fn type_decl_for_ref(
    context: &SideTableContext<'_>,
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    reference: TypeReferenceHandle,
) -> Option<u32> {
    let symbol = data_symbol(context, reference)?;
    if symbol == carrier.symbol {
        return Some(carrier.data);
    }
    declare_record(context, carrier, signature, symbol)
}

fn is_recursive(context: &SideTableContext<'_>, symbol: u32) -> bool {
    context.item_for_symbol(symbol).is_some_and(|handle|matches!(context.syntax.items.item(handle),Item::Data(definition) if super::declarations::is_directly_recursive_proof_data(context,symbol,definition)))
}

fn callable_const_param_arity(
    context: &SideTableContext<'_>,
    parameter: &syntax_trees::item::TypeParameter,
    carrier_symbol: u32,
) -> Option<usize> {
    let syntax_trees::item::TypeParameterKind::Const { type_reference } = parameter.kind else {
        return None;
    };
    let type_id = context.type_reference_type(type_reference)?;
    let signature_handle = context.callable_signature_for_type(type_id)?;
    let signature = context.syntax.items.state_signature(signature_handle);
    if !signature.type_parameters.is_empty()
        || !signature.service_reaches.is_empty()
        || !signature.invokes.is_empty()
        || data_symbol(context, signature.return_type) != Some(carrier_symbol)
    {
        return None;
    }
    let parameters = context.syntax.items.state_parameters(signature.parameters);
    if parameters.is_empty()
        || !parameters.iter().all(|&handle| {
            let formal = context.syntax.items.state_parameter(handle);
            !formal.is_mutable
                && data_symbol(context, formal.type_reference) == Some(carrier_symbol)
        })
    {
        return None;
    }
    Some(parameters.len())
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
    let Some(call) = syntax.expressions.call_if_present(call_stmt.expression) else {
        return false;
    };
    if call.receiver.is_valid() || !call.machine_arguments.is_empty() {
        return false;
    }
    let arguments = syntax.expressions.expression_handles(call.arguments);
    if arguments.is_empty()
        || !arguments
            .iter()
            .all(|&arg| match syntax.expressions.expression(arg) {
                ExpressionNode::Name { .. } => true,
                ExpressionNode::StructLiteral(lit_handle) => {
                    let literal = syntax.expressions.struct_literal(*lit_handle);
                    literal.fields.is_empty()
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
        return trait_laws::inherited_trait_law(context, machine)
            .map(|(carrier_sym, _, _)| carrier_sym);
    }
    let ensures_non_recursive_quotient = facts.iter().any(|(kind, expression)| {
        if *kind != CapabilityContractKind::Ensures {
            return false;
        }
        if let Some(sym) = carrier_for(context, *expression) {
            if let Some(row) = context
                .resolved
                .quotient_carriers
                .iter()
                .find(|row| row.0.raw() == sym)
            {
                return !is_recursive(context, row.1.raw());
            }
            if (has_non_data_field(context, sym)
                || quotient_induct::is_non_recursive_variant_data(context, sym))
                && !is_stored_integer_quotient_carrier(context, sym)
                && !pointwise::handles(context, &facts)
            {
                return true;
            }
        }
        if let ExpressionNode::Name {
            members,
            application: Some(_),
        } = syntax.expressions.expression(*expression)
            && super::access::library_member(
                context,
                syntax.expressions.identifier_path_members(*members),
                &["language", "core", "proof", "foundation"],
                "Squash",
            )
            && !pointwise::handles(context, &facts)
        {
            return true;
        }
        false
    });
    if ensures_non_recursive_quotient {
        return None;
    }
    let recursive_carrier = recursive_result(context, machine)
        .or_else(|| {
            data_symbol(context, state.return_type)
                .and_then(|sym| flat_record_carrier(context, sym))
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
                        flat_record_carrier(context, sym)
                    }
                })
        })
        .or_else(|| {
            facts.iter().find_map(|(_, expression)| {
                let sym = carrier_for(context, *expression)?;
                if is_recursive(context, sym) {
                    Some(sym)
                } else {
                    flat_record_carrier(context, sym)
                        .or_else(|| quotient_recursive_carrier_symbol(context, sym))
                }
            })
        });
    if let Some(carrier) = recursive_carrier {
        if quotient_induct::requires_pass2_carrier(context, carrier)
            || syntax
                .items
                .state_parameters(state.parameters)
                .iter()
                .any(|&handle| {
                    data_symbol(context, syntax.items.state_parameter(handle).type_reference)
                        .is_some_and(|sym| {
                            quotient_induct::requires_pass2_carrier(context, sym)
                                || quotient_induct::is_non_recursive_variant_data(context, sym)
                        })
                })
        {
            return None;
        }
        return Some(carrier);
    }
    if machine.is_public {
        return None;
    }
    stored_quotient_equivalence_carrier(context, machine, state, &facts)
}

fn has_non_data_field(context: &SideTableContext<'_>, symbol: u32) -> bool {
    let Some(item_handle) = context.item_for_symbol(symbol) else {
        return false;
    };
    let Item::Data(definition) = context.syntax.items.item(item_handle) else {
        return false;
    };
    if definition.quotient.is_some() {
        return false;
    }
    let members = context.syntax.items.data_members(definition.members);
    !members.is_empty()
        && members.iter().any(|member| {
            let DataMember::Field(field) = member else {
                return false;
            };
            field.relevance != language_core::BindingRelevance::Erased
                && data_symbol(context, field.type_reference).is_none()
        })
}

fn is_stored_integer_quotient_carrier(context: &SideTableContext<'_>, symbol: u32) -> bool {
    let syntax = context.syntax;
    let is_quotient_carrier = context
        .resolved
        .quotient_carriers
        .iter()
        .any(|row| row.1.raw() == symbol);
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
    let parameters = syntax.items.state_parameters(state.parameters);
    if parameters.is_empty() {
        return None;
    }
    let first_carrier = data_symbol(
        context,
        syntax.items.state_parameter(parameters[0]).type_reference,
    )?;
    if !is_stored_integer_quotient_carrier(context, first_carrier) {
        return None;
    }
    if !parameters.iter().all(|&handle| {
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
        let Some(call) = syntax.expressions.call_if_present(expr) else {
            return false;
        };
        if super::contracts::is_mere_call(context, expr, call) {
            let [inner] = syntax.expressions.expression_handles(call.arguments) else {
                return false;
            };
            return expand_math_relation_call(context, *inner)
                .or_else(|| match syntax.expressions.expression(*inner) {
                    ExpressionNode::Call(inner_call)
                        if super::contracts::is_identity(context, *inner, inner_call) =>
                    {
                        let [left_expr, right_expr] =
                            syntax.expressions.expression_handles(inner_call.arguments)
                        else {
                            return None;
                        };
                        Some((*left_expr, *right_expr))
                    }
                    _ => None,
                })
                .is_some_and(|(left_expr, right_expr)| {
                    is_simple_name(left_expr) && is_simple_name(right_expr)
                });
        }
        expand_math_relation_call(context, expr)
            .or_else(|| {
                if super::contracts::is_identity(context, expr, call) {
                    let [left_expr, right_expr] =
                        syntax.expressions.expression_handles(call.arguments)
                    else {
                        return None;
                    };
                    Some((*left_expr, *right_expr))
                } else {
                    None
                }
            })
            .is_some_and(|(left_expr, right_expr)| {
                is_simple_name(left_expr) && is_simple_name(right_expr)
            })
    });
    all_equivalence_clauses.then_some(first_carrier)
}

pub(super) struct QuotientLiftCall {
    pub(super) operation: u32,
    pub(super) respects: u32,
    pub(super) arguments: Vec<ExpressionHandle>,
}

fn quotient_lift_call<'syntax>(
    context: &SideTableContext<'syntax>,
    machine: &Machine,
) -> Option<QuotientLiftCall> {
    let syntax = context.syntax;
    let state = entry(syntax, machine)?;
    let [stmt_h] = syntax.items.statements(state.statements) else {
        return None;
    };
    let expr_h = match syntax.statements.statement(*stmt_h) {
        StatementNode::Expression(expr) => *expr,
        StatementNode::Transition(transfer_handle) => syntax
            .statements
            .transition_target(syntax.statements.transition(*transfer_handle).target)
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
    let call = syntax.expressions.call_if_present(expr_h)?;
    let is_intrinsic_lift = call_target_machine_symbol(context, expr_h, call)
        .and_then(|sym| context.resolved.intrinsic(sym))
        == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::QuotientLift);
    let target_spelling = call.target.as_str(syntax);
    let is_named_lift_or_define = matches!(target_spelling, "Quotient::lift" | "Quotient::define")
        || (call.callee.is_valid()
            && matches!(
                syntax.expressions.expression(call.callee),
                ExpressionNode::Name { members, .. } if {
                    let idents = syntax.expressions.identifier_path_members(*members);
                    idents.len() >= 2
                        && idents[idents.len() - 2].as_str(syntax) == "Quotient"
                        && matches!(idents[idents.len() - 1].as_str(syntax), "lift" | "define")
                }
            ))
        || (call.target_is_static
            && call.receiver.is_valid()
            && matches!(
                syntax.expressions.expression(call.receiver),
                ExpressionNode::Name { members, .. } if {
                    let idents = syntax.expressions.identifier_path_members(*members);
                    idents.len() == 1 && idents[0].as_str(syntax) == "Quotient"
                }
            )
            && matches!(target_spelling, "lift" | "define"));
    if !is_intrinsic_lift && !is_named_lift_or_define {
        return None;
    }
    let static_arguments = if !call.machine_arguments.is_empty() {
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
    let operation = context
        .resolved
        .static_argument_symbol(context.dense_index, static_arguments.first()?)?;
    let respects = context
        .resolved
        .static_argument_symbol(context.dense_index, static_arguments.get(1)?)?;
    let arguments = syntax
        .expressions
        .expression_handles(call.arguments)
        .to_vec();
    Some(QuotientLiftCall {
        operation: operation.raw(),
        respects: respects.raw(),
        arguments,
    })
}

fn quotient_recursive_carrier_symbol(context: &SideTableContext<'_>, symbol: u32) -> Option<u32> {
    let item_h = context.item_for_symbol(symbol)?;
    let Item::Data(data) = context.syntax.items.item(item_h) else {
        return None;
    };
    let quotient = data.quotient.as_ref()?;
    let carrier_sym = data_symbol(context, quotient.carrier)?;
    is_recursive(context, carrier_sym).then_some(carrier_sym)
}

fn quotient_recursive_carrier<'syntax>(
    context: &SideTableContext<'syntax>,
    reference: TypeReferenceHandle,
) -> Option<(u32, u32)> {
    let symbol = data_symbol(context, reference)?;
    let carrier_sym = quotient_recursive_carrier_symbol(context, symbol)?;
    Some((symbol, carrier_sym))
}

fn quotient_lift_recursive_carrier(
    context: &SideTableContext<'_>,
    machine: &Machine,
) -> Option<u32> {
    let state = entry(context.syntax, machine)?;
    if let Some((_, carrier_sym)) = quotient_recursive_carrier(context, state.return_type) {
        return Some(carrier_sym);
    }
    context
        .syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .find_map(|&param_h| {
            let param = context.syntax.items.state_parameter(param_h);
            quotient_recursive_carrier(context, param.type_reference)
                .map(|(_, carrier_sym)| carrier_sym)
        })
}

pub(super) fn lower<'syntax>(
    context: &mut SideTableContext<'syntax>,
    machine: &'syntax Machine,
    owner: u32,
    id: MachineId,
) -> Checked<bool> {
    if context
        .structural_laws
        .iter()
        .any(|&(_, existing, _, _)| existing == owner)
    {
        return Ok(true);
    }
    if owner == 0 || is_direct_proof_citation(context, machine) {
        return Ok(false);
    }
    if is_abstract_trait_law(context, machine) {
        context.structural_laws.push((machine, owner, id, 0));
        return Ok(true);
    }
    if quotient_induct::handles_quotient_law(context, machine) {
        context
            .structural_laws
            .push((machine, owner, id, quotient_induct::QUOTIENT_INDUCT_MARKER));
        return Ok(true);
    }
    if has_proof_signature(machine)
        && !machine.boundary
        && machine.nested_machines.is_empty()
        && quotient_lift_call(context, machine).is_some()
        && let Some(carrier_sym) = quotient_lift_recursive_carrier(context, machine)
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
            && let Some(state) = entry(context.syntax, machine)
            && (machine.nested_machines.is_empty() || {
                let parameters: Vec<_> = context
                    .syntax
                    .items
                    .state_parameters(state.parameters)
                    .iter()
                    .map(|&param_handle| context.syntax.items.state_parameter(param_handle))
                    .collect();
                ranking_formal_index(context.syntax, machine, &parameters).is_some()
            })
            && let Some(symbol) = recursive_result(context, machine).or_else(|| {
                data_symbol(context, state.return_type)
                    .and_then(|sym| flat_record_carrier(context, sym))
            })
            && proof_facts(context.syntax, machine, state).is_some_and(|facts| {
                !facts
                    .iter()
                    .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
            })
        {
            if quotient_induct::requires_pass2_carrier(context, symbol)
                || context
                    .syntax
                    .items
                    .state_parameters(state.parameters)
                    .iter()
                    .any(|&handle| {
                        data_symbol(
                            context,
                            context.syntax.items.state_parameter(handle).type_reference,
                        )
                        .is_some_and(|sym| {
                            quotient_induct::requires_pass2_carrier(context, sym)
                                || quotient_induct::is_non_recursive_variant_data(context, sym)
                        })
                    })
            {
                return Ok(true);
            }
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
    sources: Option<&source_symbol_table::source_inputs::SourceMap>,
    signature: &mut MathematicalSignature,
) -> Checked<()> {
    let mut fuel_ctx = FuelContext::default();

    // Order source files topologically by import edges (dependencies before
    // importers) while preserving exact declaration order within each file,
    // matching `implications::append`. Without this, an importer whose file
    // path sorts before a dependency (e.g. `a.omg` importing `z_lib.omg`)
    // would lower its laws before its imported helper theorems exist in the
    // signature.
    let mut source_order: Vec<source_text::SourceId> = Vec::new();
    for &(machine, _, _, _) in &context.structural_laws {
        let source_id = machine.name.source_span().source_id;
        if !source_order.contains(&source_id) {
            source_order.push(source_id);
        }
    }
    let mut sorted_sources: Vec<source_text::SourceId> = Vec::with_capacity(source_order.len());
    let mut visited_sources: Vec<source_text::SourceId> = Vec::with_capacity(source_order.len());
    fn visit_source(
        source: source_text::SourceId,
        aliases: &[(source_text::SourceId, Box<str>, source_text::SourceId)],
        present: &[source_text::SourceId],
        visited: &mut Vec<source_text::SourceId>,
        sorted: &mut Vec<source_text::SourceId>,
    ) {
        if visited.contains(&source) {
            return;
        }
        visited.push(source);
        for &(importer, _, target) in aliases {
            if importer == source {
                visit_source(target, aliases, present, visited, sorted);
            }
        }
        if present.contains(&source) {
            sorted.push(source);
        }
    }
    for &source_id in &source_order {
        visit_source(
            source_id,
            &context.resolved.file_alias_spellings,
            &source_order,
            &mut visited_sources,
            &mut sorted_sources,
        );
    }
    let ordered_laws: Vec<_> = sorted_sources
        .iter()
        .flat_map(|&source_id| {
            context
                .structural_laws
                .iter()
                .copied()
                .filter(move |&(machine, _, _, _)| {
                    machine.name.source_span().source_id == source_id
                })
        })
        .collect();

    // Pass 1: abstract trait laws and recursive-data structural laws first so
    // recursive functions (e.g. `core/math/nat.omg::add`) and representative
    // theorems are always declared with their defining equations before any
    // quotient induction law references them, independent of source-file path order.
    for &(machine, owner, id, symbol) in &ordered_laws {
        if symbol == quotient_induct::QUOTIENT_INDUCT_MARKER {
            continue;
        }
        if symbol == 0 && is_abstract_trait_law(context, machine) {
            trait_laws::append_abstract_trait_law(context, sources, signature, machine, owner, id)?;
            continue;
        }
        append_law(
            context,
            signature,
            machine,
            owner,
            id,
            symbol,
            &mut fuel_ctx,
        )?;
    }

    // Pass 2: quotient induction and direct quotient proof laws second.
    for &(machine, owner, id, symbol) in &ordered_laws {
        if symbol != quotient_induct::QUOTIENT_INDUCT_MARKER {
            continue;
        }
        quotient_induct::append_quotient_induct_law(context, signature, machine, owner, id)?;
    }
    Ok(())
}

pub(super) fn has_mathematical_obligation(
    context: &SideTableContext<'_>,
    machine: &Machine,
) -> bool {
    if law_carrier(context, machine).is_some()
        || is_abstract_trait_law(context, machine)
        || quotient_induct::handles_quotient_law(context, machine)
    {
        return true;
    }
    if has_proof_signature(machine)
        && !machine.boundary
        && machine.nested_machines.is_empty()
        && quotient_lift_call(context, machine).is_some()
        && quotient_lift_recursive_carrier(context, machine).is_some()
    {
        return true;
    }
    if has_proof_or_callable_signature(context, machine)
        && !machine.boundary
        && let Some(state) = entry(context.syntax, machine)
        && (machine.nested_machines.is_empty() || {
            let parameters: Vec<_> = context
                .syntax
                .items
                .state_parameters(state.parameters)
                .iter()
                .map(|&param_handle| context.syntax.items.state_parameter(param_handle))
                .collect();
            ranking_formal_index(context.syntax, machine, &parameters).is_some()
        })
        && recursive_result(context, machine)
            .or_else(|| {
                data_symbol(context, state.return_type)
                    .and_then(|sym| flat_record_carrier(context, sym))
            })
            .is_some()
        && proof_facts(context.syntax, machine, state).is_some_and(|facts| {
            !facts
                .iter()
                .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
        })
    {
        return true;
    }
    false
}

enum LawClause {
    Equality(u32, Operand, Operand),
    IsMereEquality(Operand, Operand),
    /// Exact call to a declared mathematical relation `relation_term(args...)`.
    RelationCall {
        relation_term: TermHandle,
        arguments: Vec<Operand>,
    },
    /// `|relation|::IsMere(relation_term(args...))` for an exact relation term.
    IsMereRelationCall {
        relation_term: TermHandle,
        arguments: Vec<Operand>,
    },
}

#[derive(Clone)]
enum RecursionBinding {
    Term(TermHandle),
    CaseField { field_index: u32, term: TermHandle },
}

#[derive(Clone, PartialEq, Eq)]
struct ConformanceKey {
    trait_symbol: symbol_resolved_trees::side_table::SymbolId,
    carrier_symbol: u32,
}

// The binding key of a field of the dispatched subject, read through a saved
// subject (`subject.field`) whatever name its pattern gave it. The NUL prefix
// keeps it apart from every source name.
const SAVED_SUBJECT_FIELD: &str = "\0subject.";

fn saved_subject_field_key(field: &str) -> String {
    format!("{SAVED_SUBJECT_FIELD}{field}")
}

#[derive(Default)]
struct FuelContext {
    fueled: Vec<FueledMachine>,
    refusal: Option<terminal_check_tables::Refusal>,
    unfolding: Option<UnfoldingMode>,
}

#[derive(Clone, Copy)]
struct FueledMachine {
    machine_symbol: u32,
    over_fuel: u32,
    measure: usize,
    order: u32,
    equation_stmt: u32,
}

#[derive(Clone, Copy)]
enum UnfoldingMode {
    Equation {
        machine_symbol: u32,
        measure: usize,
        bound: u32,
        exhausted: u32,
        step: u32,
        successor: bool,
    },
    Within {
        machine_symbol: u32,
        measure: usize,
        exhausted: u32,
        step: u32,
        successor: bool,
    },
    FuelLaw {
        machine_symbol: u32,
    },
}

struct WithinInfo {
    order: u32,
    measure: usize,
    zero: LawCase,
    successor: LawCase,
    sub_self: u32,
}

enum FuelCallMode<'a> {
    Zero {
        default: TermHandle,
        measure: usize,
        order: u32,
        owner_symbol: u32,
        owner_name: &'a str,
        formals_count: usize,
        defining_premises: &'a [TermHandle],
        branch_facts: Vec<TermHandle>,
        branch_citations: Vec<Citation>,
        extra_binders: usize,
    },
    Step {
        step_hyp: TermHandle,
    },
    Ranked {
        over_fuel: u32,
        measure: usize,
    },
}
