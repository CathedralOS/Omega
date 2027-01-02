// Lowers `Quotient::induct::<theorem>(arguments...)` proof machines and the
// $k$-ary `Quotient::define` / `Quotient::lift` operations they reason about
// into `MathematicalSignature` (`wiki/spec/proofs/quotients.md#induction-in-proof-machines`).
//
// Lifted $k$-ary operations are encoded as nested applications of the kernel's
// `QUOTIENT_LIFT` into the concrete set-valued return type (using `QUOTIENT_ELIM`,
// `QUOTIENT_LIFT_BETA`, `QUOTIENT_SOUND`, and `QUOTIENT_PROP_IS_SET` for inner
// congruence proofs — never UIP or function extensionality). Stage 06 then
// proves the `Quotient::induct` law via `LawProof::QuotientInduction`,
// discharging the specialized goal with `Cited::evidence` and `Proving::lift_points`.

use super::*;
use syntax_trees::item::{ConformanceMember, MathematicalDefinitionBody, MathematicalTypeNode};
use syntax_trees::types::TypeReferenceNode;

/// Sentinel carrier marker in `SideTableContext::structural_laws` identifying a
/// machine lowered through `quotient_induct::append_quotient_induct_law`.
pub(super) const QUOTIENT_INDUCT_MARKER: u32 = u32::MAX;

pub(in crate::side_table_lowering) fn is_quotient_induct_call(
    context: &SideTableContext<'_>,
    call: &syntax_trees::expression::TableCallExpression,
) -> bool {
    let syntax = context.syntax;
    let expressions = &syntax.expressions;
    let target_spelling = call.target.as_str(syntax);
    if target_spelling == "Quotient::induct" {
        return true;
    }
    if call.callee.is_valid()
        && let ExpressionNode::Name { members, .. } = expressions.expression(call.callee)
    {
        let path_members = expressions.identifier_path_members(*members);
        if let [.., owner, member] = path_members
            && owner.as_str(syntax) == "Quotient"
            && member.as_str(syntax) == "induct"
        {
            return true;
        }
        if let [joined] = path_members
            && joined.as_str(syntax) == "Quotient::induct"
        {
            return true;
        }
    }
    if call.target_is_static
        && call.receiver.is_valid()
        && let ExpressionNode::Name { members, .. } = expressions.expression(call.receiver)
        && let [owner] = expressions.identifier_path_members(*members)
        && owner.as_str(syntax) == "Quotient"
        && target_spelling == "induct"
    {
        return true;
    }
    false
}

fn statement_expression(
    syntax: &syntax_trees::SyntaxTrees,
    statement_handle: syntax_trees::statement::StatementHandle,
) -> Option<ExpressionHandle> {
    match syntax.statements.statement(statement_handle) {
        StatementNode::Expression(expr) => Some(*expr),
        StatementNode::Call(call_stmt) => Some(call_stmt.expression),
        StatementNode::Transition(transfer_handle) => syntax
            .statements
            .transition_target(syntax.statements.transition(*transfer_handle).target)
            .expression(),
        StatementNode::Dispatch(dispatch_h) => {
            let dispatch = syntax.statements.dispatch(*dispatch_h);
            let [arm] = dispatch.arms.as_ref() else {
                return None;
            };
            syntax.statements.transition_target(arm.target).expression()
        }
        _ => None,
    }
}

fn find_induct_call_expr(
    context: &SideTableContext<'_>,
    state: &State,
) -> Option<ExpressionHandle> {
    let syntax = context.syntax;
    for &stmt_handle in syntax.items.statements(state.statements) {
        let Some(expr_h) = statement_expression(syntax, stmt_handle) else {
            continue;
        };
        if let Some(call) = syntax.expressions.call_if_present(expr_h)
            && is_quotient_induct_call(context, call)
        {
            return Some(expr_h);
        }
    }
    None
}

fn returns_unit(syntax: &syntax_trees::SyntaxTrees, state: &State) -> bool {
    !state.return_type.is_valid()
        || matches!(
            syntax.type_references.type_reference(state.return_type),
            TypeReferenceNode::Unit
        )
}

/// Returns true when `machine` is a pure, resultless, bodyful proof machine
/// with at least one `ensures` clause whose body invokes `Quotient::induct`.
pub(super) fn contains_quotient_induct_call(
    context: &SideTableContext<'_>,
    machine: &Machine,
) -> bool {
    if !has_proof_signature(machine)
        || machine.boundary
        || machine.bodyless
        || !machine.nested_machines.is_empty()
    {
        return false;
    }
    let syntax = context.syntax;
    let Some(state) = entry(syntax, machine) else {
        return false;
    };
    if !returns_unit(syntax, state) {
        return false;
    }
    let Some(facts) = proof_facts(syntax, machine, state) else {
        return false;
    };
    if !facts
        .iter()
        .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
    {
        return false;
    }
    find_induct_call_expr(context, state).is_some()
}

/// Returns true when `machine` is a pure, resultless, bodyful proof machine
/// with an `ensures` clause that either takes a quotient-typed formal or
/// states a quotient-typed `ensures` goal whose carrier is not directly
/// recursive (so `law_carrier` leaves it to `quotient_induct`, and neither
/// dropped citations nor bogus representative theorems can silently bypass
/// Stage 06 verification).
pub(super) fn is_direct_quotient_law(context: &SideTableContext<'_>, machine: &Machine) -> bool {
    if !has_proof_signature(machine) || machine.boundary || machine.bodyless {
        return false;
    }
    let syntax = context.syntax;
    let Some(state) = entry(syntax, machine) else {
        return false;
    };
    if !machine.nested_machines.is_empty()
        && !terminal_dispatch_selection(syntax, syntax.items.statements(state.statements))
            .is_some_and(|selection| selection.subject.is_some() && !selection.arms.is_empty())
    {
        return false;
    }
    if !returns_unit(syntax, state) {
        return false;
    }
    let Some(facts) = proof_facts(syntax, machine, state) else {
        return false;
    };
    if !facts
        .iter()
        .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
    {
        return false;
    }
    let has_pass2_formal = syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .any(|&param_h| {
            let param = syntax.items.state_parameter(param_h);
            data_symbol(context, param.type_reference)
                .is_some_and(|sym| requires_pass2_carrier(context, sym))
        });
    if has_pass2_formal {
        return true;
    }
    let has_non_recursive_variant_formal = syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .any(|&param_h| {
            let param = syntax.items.state_parameter(param_h);
            data_symbol(context, param.type_reference)
                .is_some_and(|sym| is_non_recursive_variant_data(context, sym))
        });
    // Also claim representative-level and nullary theorems whose `ensures`
    // clause targets a quotient, a record containing a quotient, or a
    // payload-recursive `PlainData` carrier with a non-directly-recursive
    // carrier, or invokes a predicate on such arguments (such as
    // `|real|::Nonneg(...)` or `|real|::Le(...)`), which `law_carrier` declines,
    // as well as theorems over non-recursive variant sums targeting a
    // recursive or record mathematical carrier.
    facts.iter().any(|(kind, expression)| {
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
                if !is_recursive(context, row.1.raw()) {
                    return true;
                }
            } else if requires_pass2_carrier(context, sym)
                || is_non_recursive_variant_data(context, sym)
                || (has_non_recursive_variant_formal
                    && (is_recursive(context, sym)
                        || nested_record_carrier(context, sym, &mut Vec::new()).is_some()))
            {
                return true;
            }
        }
        if let ExpressionNode::Call(call) = syntax.expressions.expression(*expression)
            && !super::super::contracts::is_identity(context, *expression, call)
        {
            return syntax
                .expressions
                .expression_handles(call.arguments)
                .iter()
                .any(|&arg_h| {
                    data_symbol_of_expression(context, arg_h)
                        .is_some_and(|sym| requires_pass2_carrier(context, sym))
                });
        }
        false
    })
}

pub(in crate::side_table_lowering) fn handles_quotient_law(
    context: &SideTableContext<'_>,
    machine: &Machine,
) -> bool {
    contains_quotient_induct_call(context, machine) || is_direct_quotient_law(context, machine)
}

fn static_args_of_call<'syntax>(
    syntax: &'syntax syntax_trees::SyntaxTrees,
    call: &'syntax syntax_trees::expression::TableCallExpression,
) -> &'syntax [syntax_trees::expression::StaticMachineArgument] {
    if !call.machine_arguments.is_empty() {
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
    }
}

fn machine_is_self_recursive(context: &SideTableContext<'_>, sym: u32) -> bool {
    let syntax = context.syntax;
    let Some(item_h) = context.item_for_symbol(sym) else {
        return false;
    };
    let Item::Machine(machine) = syntax.items.item(item_h) else {
        return false;
    };
    let Some(state) = entry(syntax, machine) else {
        return false;
    };
    for &stmt_h in syntax.items.statements(state.statements) {
        let Some(expr_h) = statement_expression(syntax, stmt_h) else {
            continue;
        };
        let Some(call) = syntax.expressions.call_if_present(expr_h) else {
            continue;
        };
        if let Some(callee) = call_target_machine_symbol(context, expr_h, call)
            && machine_transitively_calls(context, callee, sym, &mut Vec::new())
        {
            return true;
        }
    }
    false
}

fn machine_transitively_calls(
    context: &SideTableContext<'_>,
    start: u32,
    target: u32,
    visited: &mut Vec<u32>,
) -> bool {
    if start == target {
        return true;
    }
    if visited.contains(&start) {
        return false;
    }
    visited.push(start);
    let syntax = context.syntax;
    let Some(item_h) = context.item_for_symbol(start) else {
        return false;
    };
    let Item::Machine(machine) = syntax.items.item(item_h) else {
        return false;
    };
    let Some(state) = entry(syntax, machine) else {
        return false;
    };
    for &stmt_h in syntax.items.statements(state.statements) {
        let Some(expr_h) = statement_expression(syntax, stmt_h) else {
            continue;
        };
        let Some(call) = syntax.expressions.call_if_present(expr_h) else {
            continue;
        };
        if is_quotient_induct_call(context, call) {
            if let Some(arg) = static_args_of_call(syntax, call).first()
                && let Some(callee) = context
                    .resolved
                    .static_argument_symbol(context.dense_index, arg)
                && machine_transitively_calls(context, callee.raw(), target, visited)
            {
                return true;
            }
            continue;
        }
        if let Some(callee) = call_target_machine_symbol(context, expr_h, call)
            && machine_transitively_calls(context, callee, target, visited)
        {
            return true;
        }
    }
    false
}

fn simple_ident(syntax: &syntax_trees::SyntaxTrees, expr: ExpressionHandle) -> Option<&str> {
    let ExpressionNode::Name {
        members,
        application: None,
    } = syntax.expressions.expression(expr)
    else {
        return None;
    };
    let [ident] = syntax.expressions.identifier_path_members(*members) else {
        return None;
    };
    Some(ident.as_str(syntax))
}

fn quotient_carrier_symbol(context: &SideTableContext<'_>, quotient_sym: u32) -> Option<u32> {
    let item_h = context.item_for_symbol(quotient_sym)?;
    let Item::Data(def) = context.syntax.items.item(item_h) else {
        return None;
    };
    let quotient = def.quotient.as_ref()?;
    data_symbol(context, quotient.carrier)
}

fn is_quotient_symbol(context: &SideTableContext<'_>, sym: u32) -> bool {
    quotient_carrier_symbol(context, sym).is_some()
}

pub(super) fn requires_pass2_carrier(context: &SideTableContext<'_>, sym: u32) -> bool {
    symbol_requires_pass2_carrier(context, sym, &mut Vec::new())
}

fn is_payload_recursive_data(context: &SideTableContext<'_>, sym: u32) -> bool {
    if is_stored_integer_quotient_carrier(context, sym) || !is_recursive(context, sym) {
        return false;
    }
    let Some(item_h) = context.item_for_symbol(sym) else {
        return false;
    };
    let Item::Data(def) = context.syntax.items.item(item_h) else {
        return false;
    };
    if !def.type_parameters.is_empty() || def.quotient.is_some() {
        return false;
    }
    let members = context.syntax.items.data_members(def.members);
    if members.is_empty() {
        return false;
    }
    let mut has_payload_field = false;
    for member in members {
        let DataMember::Variant(variant) = member else {
            return false;
        };
        if !variant.requires_facts.is_empty() {
            return false;
        }
        for field in context.syntax.items.data_payload_fields(variant.payload) {
            let field_sym = data_symbol(context, field.type_reference);
            if field_sym != Some(sym) {
                let is_callable = context
                    .type_reference_type(field.type_reference)
                    .and_then(|ty| context.callable_signature_for_type(ty))
                    .is_some();
                if field_sym.is_none() && !is_callable {
                    return false;
                }
                has_payload_field = true;
            }
        }
    }
    has_payload_field
}

pub(super) fn is_non_recursive_variant_data(context: &SideTableContext<'_>, sym: u32) -> bool {
    if is_stored_integer_quotient_carrier(context, sym) || is_recursive(context, sym) {
        return false;
    }
    let Some(item_h) = context.item_for_symbol(sym) else {
        return false;
    };
    let Item::Data(def) = context.syntax.items.item(item_h) else {
        return false;
    };
    if !def.type_parameters.is_empty() || def.quotient.is_some() {
        return false;
    }
    let members = context.syntax.items.data_members(def.members);
    !members.is_empty()
        && members.iter().all(|member| {
            matches!(
                member,
                DataMember::Variant(variant) if variant.requires_facts.is_empty()
            )
        })
}

fn symbol_requires_pass2_carrier(
    context: &SideTableContext<'_>,
    sym: u32,
    active: &mut Vec<u32>,
) -> bool {
    if is_quotient_symbol(context, sym) || is_payload_recursive_data(context, sym) {
        return true;
    }
    if active.contains(&sym) {
        return false;
    }
    let Some(item_h) = context.item_for_symbol(sym) else {
        return false;
    };
    let Item::Data(def) = context.syntax.items.item(item_h) else {
        return false;
    };
    if !def.type_parameters.is_empty() {
        return false;
    }
    let non_recursive_variant = is_non_recursive_variant_data(context, sym);
    active.push(sym);
    let found = context
        .syntax
        .items
        .data_members(def.members)
        .iter()
        .any(|member| match member {
            DataMember::Field(field) => {
                if field.relevance == language_core::BindingRelevance::Erased {
                    return false;
                }
                data_symbol(context, field.type_reference).is_some_and(|field_sym| {
                    symbol_requires_pass2_carrier(context, field_sym, active)
                })
            }
            DataMember::Variant(variant) => context
                .syntax
                .items
                .data_payload_fields(variant.payload)
                .iter()
                .any(|field| {
                    data_symbol(context, field.type_reference).is_some_and(|field_sym| {
                        symbol_requires_pass2_carrier(context, field_sym, active)
                            || (non_recursive_variant
                                && (is_recursive(context, field_sym)
                                    || nested_record_carrier(context, field_sym, &mut Vec::new())
                                        .is_some()))
                    })
                }),
            DataMember::Retired(_) => false,
        });
    active.pop();
    found
}

fn nested_record_carrier(
    context: &SideTableContext<'_>,
    sym: u32,
    active: &mut Vec<u32>,
) -> Option<u32> {
    if is_recursive(context, sym) {
        return Some(sym);
    }
    if active.contains(&sym) {
        return None;
    }
    let item_h = context.item_for_symbol(sym)?;
    let Item::Data(def) = context.syntax.items.item(item_h) else {
        return None;
    };
    if !def.type_parameters.is_empty() || def.quotient.is_some() || !def.requires_facts.is_empty() {
        return None;
    }
    active.push(sym);
    let mut found: Option<u32> = None;
    for member in context.syntax.items.data_members(def.members) {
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
        let Some(carrier) = nested_record_carrier(context, field_sym, active) else {
            active.pop();
            return None;
        };
        if let Some(prev) = found {
            if prev != carrier {
                active.pop();
                return None;
            }
        } else {
            found = Some(carrier);
        }
    }
    active.pop();
    found
}

fn lift_or_define_call(
    context: &SideTableContext<'_>,
    machine: &Machine,
) -> Option<(u32, u32, Vec<ExpressionHandle>)> {
    let syntax = context.syntax;
    let state = entry(syntax, machine)?;
    let [stmt_h] = syntax.items.statements(state.statements) else {
        return None;
    };
    let expr_h = statement_expression(syntax, *stmt_h)?;
    let call = syntax.expressions.call_if_present(expr_h)?;
    let target_spelling = call.target.as_str(syntax);
    let is_lift = matches!(target_spelling, "Quotient::lift" | "Quotient::define")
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
    if !is_lift {
        return None;
    }
    let static_args = static_args_of_call(syntax, call);
    let op_sym = context
        .resolved
        .static_argument_symbol(context.dense_index, static_args.first()?)?
        .raw();
    let respects_sym = context
        .resolved
        .static_argument_symbol(context.dense_index, static_args.get(1)?)?
        .raw();
    let args = syntax
        .expressions
        .expression_handles(call.arguments)
        .to_vec();
    Some((op_sym, respects_sym, args))
}

#[derive(Clone)]
pub(super) struct QuotientInfo {
    pub(super) decl: u32,
    pub(super) reflexive_decl: u32,
    pub(super) family: QuotientFamily,
}

#[derive(Clone)]
pub(super) enum LiftArgTemplate {
    QuotientFormal(usize),
    NonQuotientFormal(usize),
    Apply {
        decl: u32,
        arguments: Vec<LiftArgTemplate>,
    },
}

impl LiftArgTemplate {
    pub(super) fn contains_quotient_formal(&self) -> bool {
        match self {
            Self::QuotientFormal(_) => true,
            Self::NonQuotientFormal(_) => false,
            Self::Apply { arguments, .. } => arguments.iter().any(Self::contains_quotient_formal),
        }
    }

    pub(super) fn eval_term(
        &self,
        arena: &mut mathematical_kernel::TermArena,
        depth: usize,
        quotient_formals: &[usize],
        non_quotient_formals: &[usize],
        q_slots: &[usize],
        non_q_slots: &[usize],
    ) -> TermHandle {
        match self {
            Self::QuotientFormal(formal_idx) => {
                let j = quotient_formals
                    .iter()
                    .position(|&qf| qf == *formal_idx)
                    .expect("quotient formal");
                arena.insert(Term::Variable((depth - 1 - q_slots[j]) as u32))
            }
            Self::NonQuotientFormal(formal_idx) => {
                let nj = non_quotient_formals
                    .iter()
                    .position(|&nf| nf == *formal_idx)
                    .expect("non-quotient formal");
                arena.insert(Term::Variable((depth - 1 - non_q_slots[nj]) as u32))
            }
            Self::Apply { decl, arguments } => {
                let head = arena.insert(Term::Constant {
                    declaration: *decl,
                    levels: Vec::new(),
                });
                let args: Vec<TermHandle> = arguments
                    .iter()
                    .map(|arg| {
                        arg.eval_term(
                            arena,
                            depth,
                            quotient_formals,
                            non_quotient_formals,
                            q_slots,
                            non_q_slots,
                        )
                    })
                    .collect();
                arena.apply_arguments(head, &args)
            }
        }
    }
}

#[derive(Clone)]
enum TypeInfo {
    Quotient(QuotientInfo),
    PlainData {
        decl: u32,
        shape: PlainData,
    },
    Record {
        decl: u32,
        field_count: usize,
        strict_conditions: usize,
        has_quotient_field: bool,
    },
    InductiveRecord {
        decl: u32,
        field_types: Vec<TermHandle>,
    },
    Integer {
        decl: u32,
    },
    Function {
        term: TermHandle,
    },
    Opaque {
        decl: u32,
    },
}

impl TypeInfo {
    fn term(&self, arena: &mut mathematical_kernel::TermArena) -> TermHandle {
        let decl = match self {
            Self::Function { term } => return *term,
            Self::Quotient(info) => info.decl,
            Self::PlainData { decl, .. }
            | Self::Record { decl, .. }
            | Self::InductiveRecord { decl, .. }
            | Self::Integer { decl }
            | Self::Opaque { decl } => *decl,
        };
        arena.insert(Term::Constant {
            declaration: decl,
            levels: Vec::new(),
        })
    }

    fn set_proof(&self, signature: &mut MathematicalSignature) -> Option<TermHandle> {
        match self {
            Self::Quotient(info) => Some(info.family.law(
                &mut signature.arena,
                info.family.scheme.set,
                Vec::new(),
                &[],
            )),
            Self::PlainData { decl, shape, .. } => shape.is_set(&mut signature.arena, *decl),
            Self::Integer { decl } => proof_admission::SourceIntegerTheory::set_proof(
                &mut signature.arena,
                &signature.declarations,
                *decl,
            ),
            Self::Record { .. }
            | Self::InductiveRecord { .. }
            | Self::Function { .. }
            | Self::Opaque { .. } => None,
        }
    }
}

pub(super) struct LiftParamSpec {
    pub(super) formal_index: usize,
    pub(super) quotient: Option<QuotientInfo>,
    pub(super) domain: TermHandle,
}

#[derive(Clone)]
struct ActiveRecursion {
    machine_sym: u32,
    subject_param: usize,
    param_count: usize,
    recursive_fields: Vec<(TermHandle, TermHandle)>,
}

struct SelfInduction<'a> {
    theorem_sym: u32,
    subject_idx: usize,
    param_count: usize,
    recursive_field_vars: &'a [(TermHandle, u32)],
}

struct Lowerer<'a, 'syntax> {
    context: &'a SideTableContext<'syntax>,
    signature: &'a mut MathematicalSignature,
    machine_id: MachineId,
    quotients: Vec<(u32, QuotientInfo)>,
    functions: Vec<(u32, u32)>,
    predicates: Vec<(u32, u32)>,
    theorem_statements: Vec<(u32, Vec<u32>)>,
    active_records: Vec<u32>,
    active_functions: Vec<u32>,
    active_theorems: Vec<u32>,
    licensed_function_count: usize,
    pending_record_proofs: Vec<TermHandle>,
    active_recursion: Option<ActiveRecursion>,
    saved_fields: Vec<(&'syntax str, TermHandle)>,
}

impl<'a, 'syntax> Lowerer<'a, 'syntax> {
    fn new(
        context: &'a SideTableContext<'syntax>,
        signature: &'a mut MathematicalSignature,
        machine_id: MachineId,
    ) -> Self {
        Self {
            context,
            signature,
            machine_id,
            quotients: Vec::new(),
            functions: Vec::new(),
            predicates: Vec::new(),
            theorem_statements: Vec::new(),
            active_records: Vec::new(),
            active_functions: Vec::new(),
            active_theorems: Vec::new(),
            licensed_function_count: 0,
            pending_record_proofs: Vec::new(),
            active_recursion: None,
            saved_fields: Vec::new(),
        }
    }

    fn fail(&self, message: &'static str) -> terminal_check_tables::Refusal {
        Unserved::Call(message).at_machine(self.machine_id)
    }

    fn const_term(&mut self, declaration: u32) -> TermHandle {
        self.signature.arena.insert(Term::Constant {
            declaration,
            levels: Vec::new(),
        })
    }

    fn var_term(&mut self, index: usize) -> TermHandle {
        self.signature.arena.insert(Term::Variable(index as u32))
    }

    fn type0(&mut self) -> TermHandle {
        self.signature
            .arena
            .insert(Term::Sort(Sort::Type(Level::Constant(0))))
    }

    fn strict0(&mut self) -> TermHandle {
        self.signature
            .arena
            .insert(Term::Sort(Sort::Strict(Level::Constant(0))))
    }

    fn ensure_quotient_scheme(&mut self) -> Option<proof_admission::QuotientScheme> {
        self.signature.ensure_quotient_scheme()
    }

    fn ensure_integer_carrier(&mut self) -> Option<u32> {
        if let Some(positions) = self.signature.integers {
            return Some(positions.carrier);
        }
        let before = self.signature.declarations.len();
        let theory = proof_admission::SourceIntegerTheory::new(
            &mut self.signature.arena,
            &mut self.signature.declarations,
        )
        .ok()?;
        let positions = theory.positions();
        self.signature.integers = Some(IntegerPositions {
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
        for _ in before..self.signature.declarations.len() {
            self.signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Scheme,
                name: Box::from("integer"),
            });
        }
        Some(positions.vocabulary.carrier)
    }

    fn find_declared_entry(&self, sym: u32) -> Option<usize> {
        let handle = SymbolHandle::from_parts(sym, 1);
        self.signature
            .entries
            .iter()
            .position(|entry| match &entry.kind {
                SignatureEntryKind::Data { declaration, .. }
                | SignatureEntryKind::GenericData { declaration }
                | SignatureEntryKind::Record { declaration, .. }
                | SignatureEntryKind::TypeParameter { declaration }
                | SignatureEntryKind::Quotient { declaration, .. } => *declaration == handle,
                _ => false,
            })
    }

    fn is_bundled_cauchy_span(&self, span: source_text::SourceSpan) -> bool {
        let Some(sources) = self.context.sources else {
            return false;
        };
        let Some(file) = sources.get(span.source_id) else {
            return false;
        };
        file.origin.is_toolchain()
            && sources
                .logical_filename(span.source_id)
                .and_then(Result::ok)
                .is_some_and(|name| name.ends_with("math/cauchy.omg"))
    }

    fn lower_type_ref(&mut self, type_ref: TypeReferenceHandle) -> Checked<Option<TypeInfo>> {
        if !type_ref.is_valid() {
            return Ok(None);
        }
        if let Some(sym) = data_symbol(self.context, type_ref).or_else(|| {
            self.context
                .resolved
                .type_symbol(self.context.dense_index, type_ref)
                .map(|s| s.raw())
        }) && let Some(info) = self.lower_data_symbol(sym)?
        {
            return Ok(Some(info));
        }
        if let Some(type_id) = self.context.type_reference_type(type_ref)
            && let Some(row) = self.context.typed.type_pool.row(type_id)
        {
            if row.kind == TypeKind::Int {
                let Some(decl) = self.ensure_integer_carrier() else {
                    return Ok(None);
                };
                return Ok(Some(TypeInfo::Integer { decl }));
            }
            if row.kind == TypeKind::Machine
                && let Some(sig_h) = self.context.callable_signature_for_type(type_id)
            {
                let syntax = self.context.syntax;
                let sig = syntax.items.state_signature(sig_h);
                let Some(ret_info) = self.lower_type_ref(sig.return_type)? else {
                    return Ok(None);
                };
                let mut param_domains = Vec::new();
                for &param_h in syntax.items.state_parameters(sig.parameters) {
                    let param = syntax.items.state_parameter(param_h);
                    let Some(p_info) = self.lower_type_ref(param.type_reference)? else {
                        return Ok(None);
                    };
                    param_domains.push(p_info.term(&mut self.signature.arena));
                }
                let mut fn_ty = ret_info.term(&mut self.signature.arena);
                for &domain in param_domains.iter().rev() {
                    fn_ty = self.signature.arena.insert(Term::Pi {
                        domain,
                        codomain: fn_ty,
                    });
                }
                return Ok(Some(TypeInfo::Function { term: fn_ty }));
            }
        }
        if let Some(sym) = self
            .context
            .resolved
            .type_symbol(self.context.dense_index, type_ref)
        {
            return self.lower_data_symbol(sym.raw());
        }
        Ok(None)
    }

    fn lower_data_symbol(&mut self, sym: u32) -> Checked<Option<TypeInfo>> {
        if let Some((_, info)) = self.quotients.iter().find(|(s, _)| *s == sym) {
            return Ok(Some(TypeInfo::Quotient(info.clone())));
        }
        if let Some(pos) = self.find_declared_entry(sym) {
            let decl = pos as u32;
            if let SignatureEntryKind::Data { shape, .. } = &self.signature.entries[pos].kind {
                return Ok(Some(TypeInfo::PlainData {
                    decl,
                    shape: shape.clone(),
                }));
            }
            if let SignatureEntryKind::Quotient {
                laws: [_, reflexive_decl, _, _],
                ..
            } = &self.signature.entries[pos].kind
            {
                let reflexive_decl = *reflexive_decl;
                let Some(family) = self.signature.quotient_family_for(decl) else {
                    return Ok(None);
                };
                let info = QuotientInfo {
                    decl,
                    reflexive_decl,
                    family,
                };
                self.quotients.push((sym, info.clone()));
                return Ok(Some(TypeInfo::Quotient(info)));
            }
            if let SignatureEntryKind::Record {
                fields,
                strict_conditions,
                ..
            } = &self.signature.entries[pos].kind
            {
                let field_count = fields.len();
                let strict_conditions = *strict_conditions;
                let has_quotient_field = fields.iter().any(|&field_ty| {
                    matches!(
                        self.signature.arena.get(field_ty),
                        Term::Constant { declaration, .. }
                            if matches!(
                                self.signature
                                    .entries
                                    .get(declaration as usize)
                                    .map(|e| &e.kind),
                                Some(SignatureEntryKind::Quotient { .. })
                            )
                    )
                });
                return Ok(Some(TypeInfo::Record {
                    decl,
                    field_count,
                    strict_conditions,
                    has_quotient_field,
                }));
            }
            if matches!(
                &self.signature.entries[pos].kind,
                SignatureEntryKind::GenericData { .. }
            ) && self
                .signature
                .entries
                .get(pos + 1)
                .is_some_and(|e| e.name.ends_with("::new"))
                && self
                    .signature
                    .entries
                    .get(pos + 2)
                    .is_some_and(|e| e.name.ends_with(" induction"))
                && self
                    .signature
                    .declarations
                    .get(pos)
                    .is_some_and(|d| d.level_arity == 0)
                && let Some(ctor_decl) = self.signature.declarations.get(pos + 1)
                && ctor_decl.level_arity == 0
            {
                let mut field_types = Vec::new();
                let mut cursor = ctor_decl.ty;
                let mut non_dependent = true;
                while let Term::Pi { domain, codomain } = self.signature.arena.get(cursor) {
                    if !field_types.is_empty()
                        && (0..field_types.len() as u32)
                            .any(|v| self.signature.arena.contains_free_variable(domain, v))
                    {
                        non_dependent = false;
                        break;
                    }
                    field_types.push(domain);
                    cursor = codomain;
                }
                if non_dependent
                    && !field_types.is_empty()
                    && matches!(
                        self.signature.arena.get(cursor),
                        Term::Constant { declaration, levels } if declaration == decl && levels.is_empty()
                    )
                {
                    return Ok(Some(TypeInfo::InductiveRecord { decl, field_types }));
                }
            }
            if matches!(
                &self.signature.entries[pos].kind,
                SignatureEntryKind::GenericData { .. } | SignatureEntryKind::TypeParameter { .. }
            ) {
                return Ok(Some(TypeInfo::Opaque { decl }));
            }
        }
        if is_quotient_symbol(self.context, sym) {
            let Some(info) = self.ensure_quotient(sym)? else {
                return Ok(None);
            };
            return Ok(Some(TypeInfo::Quotient(info)));
        }
        if is_recursive(self.context, sym)
            && let Some(inductive) = Inductive::declare(self.context, sym, self.signature)
        {
            return Ok(Some(TypeInfo::PlainData {
                decl: inductive.data,
                shape: inductive.shape,
            }));
        }
        // Check for a plain non-recursive inductive enum (finite sum) with no payload
        // or plain-data payloads: declare as PlainData so it gets Hedberg setness.
        if let Some(item_h) = self.context.item_for_symbol(sym)
            && let Item::Data(def) = self.context.syntax.items.item(item_h)
        {
            let name = def.name.as_str(self.context.syntax);
            // Bundled `core/math/cauchy.omg::{Samples, RationalFunction}` denote
            // total `Nat -> Rat` sequences (never a set, no funext).
            if matches!(name, "Samples" | "RationalFunction")
                && self.is_bundled_cauchy_span(def.name.source_span())
            {
                let cauchy_source = def.name.source_span().source_id;
                let syntax = self.context.syntax;
                let sample_types = syntax.root_item_handles().iter().find_map(|&ih| {
                    let Item::Machine(m) = syntax.items.item(ih) else {
                        return None;
                    };
                    if m.name.source_span().source_id == cauchy_source
                        && m.name.as_str(syntax) == "sample"
                        && let Some(st) = entry(syntax, m)
                        && let &[_, idx_p] = syntax.items.state_parameters(st.parameters)
                    {
                        Some((
                            syntax.items.state_parameter(idx_p).type_reference,
                            st.return_type,
                        ))
                    } else {
                        None
                    }
                });
                if let Some((idx_ref, ret_ref)) = sample_types
                    && let Some(idx_info) = self.lower_type_ref(idx_ref)?
                    && let Some(ret_info) = self.lower_type_ref(ret_ref)?
                {
                    let domain = idx_info.term(&mut self.signature.arena);
                    let codomain = ret_info.term(&mut self.signature.arena);
                    let pi = self.signature.arena.insert(Term::Pi { domain, codomain });
                    return Ok(Some(TypeInfo::Function { term: pi }));
                }
            }
            let members = self.context.syntax.items.data_members(def.members);
            let is_plain_variant_sum = def.type_parameters.is_empty()
                && def.quotient.is_none()
                && !members.is_empty()
                && members.iter().all(|member| {
                    matches!(
                        member,
                        DataMember::Variant(variant) if variant.requires_facts.is_empty()
                    )
                })
                && !self.active_records.contains(&sym);
            if is_plain_variant_sum {
                self.active_records.push(sym);
                let mut variant_fields: Vec<Vec<PlainField>> = Vec::with_capacity(members.len());
                let mut all_variants_ok = true;
                for member in members {
                    let DataMember::Variant(variant) = member else {
                        all_variants_ok = false;
                        break;
                    };
                    let payload = self
                        .context
                        .syntax
                        .items
                        .data_payload_fields(variant.payload);
                    let mut case_fields = Vec::with_capacity(payload.len());
                    for field in payload {
                        if data_symbol(self.context, field.type_reference) == Some(sym) {
                            case_fields.push(PlainField::Recursive);
                        } else if let Some(field_info) =
                            self.lower_type_ref(field.type_reference)?
                        {
                            let field_ty = field_info.term(&mut self.signature.arena);
                            case_fields.push(PlainField::Payload(field_ty));
                        } else {
                            all_variants_ok = false;
                            break;
                        }
                    }
                    if !all_variants_ok {
                        break;
                    }
                    variant_fields.push(case_fields);
                }
                self.active_records.pop();
                if all_variants_ok && let Some(shape) = PlainData::new(variant_fields) {
                    let data = self.signature.declarations.len() as u32;
                    let decls = shape.declarations(&mut self.signature.arena, data);
                    for declaration in decls {
                        let pos = self.signature.declarations.len() as u32;
                        let (kind, label) = if pos == data {
                            (
                                SignatureEntryKind::Data {
                                    declaration: SymbolHandle::from_parts(sym, 1),
                                    shape: shape.clone(),
                                    type_identity: Box::from(name),
                                },
                                Box::from(name),
                            )
                        } else if let Some(case_idx) = (0..members.len())
                            .find(|&case_idx| shape.constructor_entry(data, case_idx) == pos)
                        {
                            let case_name = if let DataMember::Variant(v) = &members[case_idx] {
                                v.name.as_str(self.context.syntax)
                            } else {
                                "case"
                            };
                            (
                                SignatureEntryKind::Constructor {
                                    data,
                                    case: case_idx as u32,
                                },
                                format!("{name}::{case_name}").into_boxed_str(),
                            )
                        } else {
                            (
                                SignatureEntryKind::Encoding { data },
                                format!("{name} induction").into_boxed_str(),
                            )
                        };
                        self.signature
                            .entries
                            .push(SignatureEntry { kind, name: label });
                        self.signature.declarations.push(declaration);
                    }
                    return Ok(Some(TypeInfo::PlainData { decl: data, shape }));
                }
            }
            // Non-generic field record whose non-erased fields all lower cleanly
            // (including plain records like `Complex { re: Real; im: Real; }` and
            // refined records like `Regular { samples: Samples; requires ... }`):
            // declare as a tuple Record so record literals and field projections
            // reduce in the kernel without assuming setness or UIP.
            let is_field_record = def.type_parameters.is_empty()
                && def.quotient.is_none()
                && !members.is_empty()
                && members
                    .iter()
                    .all(|member| matches!(member, DataMember::Field(_)))
                && !self.active_records.contains(&sym);
            if is_field_record {
                self.active_records.push(sym);
                let mut field_tys = Vec::new();
                let mut field_names: Vec<&str> = Vec::new();
                let mut has_quotient_field = false;
                let mut all_fields_ok = true;
                for member in members {
                    let DataMember::Field(field) = member else {
                        all_fields_ok = false;
                        break;
                    };
                    if field.relevance == language_core::BindingRelevance::Erased {
                        continue;
                    }
                    match self.lower_type_ref(field.type_reference)? {
                        Some(field_info) => {
                            if matches!(
                                field_info,
                                TypeInfo::Quotient(_)
                                    | TypeInfo::Record {
                                        has_quotient_field: true,
                                        ..
                                    }
                            ) {
                                has_quotient_field = true;
                            }
                            field_tys.push(field_info.term(&mut self.signature.arena));
                            field_names.push(field.name.as_str(self.context.syntax));
                        }
                        None => {
                            all_fields_ok = false;
                            break;
                        }
                    }
                }
                self.active_records.pop();
                if all_fields_ok
                    && !field_tys.is_empty()
                    && let Some(product_type) = self.signature.arena.product_type(&field_tys)
                {
                    let field_count = field_tys.len();
                    let req_facts = self.context.syntax.items.proof_facts(def.requires_facts);
                    let mut boxed_conds: Vec<TermHandle> = Vec::with_capacity(req_facts.len());
                    if !req_facts.is_empty() {
                        let fields_var = self.var_term(0);
                        let mut field_env: Vec<(&str, TermHandle)> =
                            Vec::with_capacity(field_count);
                        for (idx, &fname) in field_names.iter().enumerate() {
                            let proj =
                                self.signature
                                    .arena
                                    .tuple_component(fields_var, idx, field_count);
                            field_env.push((fname, proj));
                        }
                        let mut all_strict = true;
                        for fact in req_facts {
                            let ProofFact::Expression(req_expr) = fact else {
                                all_strict = false;
                                break;
                            };
                            let Some(prop) = self.lower_proposition(*req_expr, &field_env)? else {
                                all_strict = false;
                                break;
                            };
                            match self.signature.arena.get(prop) {
                                Term::Squash { .. } => {
                                    let boxed = self.signature.arena.insert(Term::Box { ty: prop });
                                    boxed_conds.push(boxed);
                                }
                                Term::Box { .. } => {
                                    boxed_conds.push(prop);
                                }
                                Term::Dummy
                                | Term::Variable(_)
                                | Term::Sort(_)
                                | Term::Pi { .. }
                                | Term::Lambda { .. }
                                | Term::Apply { .. }
                                | Term::Sigma { .. }
                                | Term::Pair { .. }
                                | Term::Fst { .. }
                                | Term::Snd { .. }
                                | Term::Two
                                | Term::TwoZero
                                | Term::TwoOne
                                | Term::CaseTwo { .. }
                                | Term::Id { .. }
                                | Term::Refl { .. }
                                | Term::IdEliminate { .. }
                                | Term::Empty
                                | Term::EmptyEliminate { .. }
                                | Term::SquashIntro { .. }
                                | Term::SquashEliminate { .. }
                                | Term::BoxIntro { .. }
                                | Term::BoxEliminate { .. }
                                | Term::Constant { .. } => {
                                    all_strict = false;
                                    break;
                                }
                            }
                        }
                        if !all_strict {
                            boxed_conds.clear();
                        }
                    }
                    let (record_ty, strict_conditions) = if !boxed_conds.is_empty()
                        && let Some(conds_ty) = self.signature.arena.product_type(&boxed_conds)
                    {
                        (
                            self.signature.arena.insert_sigma(product_type, conds_ty),
                            boxed_conds.len(),
                        )
                    } else {
                        (product_type, 0)
                    };
                    let decl = self.signature.declarations.len() as u32;
                    let type0 = self.type0();
                    let boxed_name: Box<str> = Box::from(name);
                    self.signature.entries.push(SignatureEntry {
                        kind: SignatureEntryKind::Record {
                            declaration: SymbolHandle::from_parts(sym, 1),
                            fields: field_tys,
                            strict_conditions,
                            type_identity: boxed_name.clone(),
                        },
                        name: boxed_name,
                    });
                    self.signature
                        .declarations
                        .push(Declaration::definition(0, type0, record_ty));
                    return Ok(Some(TypeInfo::Record {
                        decl,
                        field_count,
                        strict_conditions,
                        has_quotient_field,
                    }));
                }
            }
            // Opaque carrier (e.g. `OpaqueTarget`): declare without assuming UIP / setness.
            let decl = self.signature.declarations.len() as u32;
            let type0 = self.type0();
            self.signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::TypeParameter {
                    declaration: SymbolHandle::from_parts(sym, 1),
                },
                name: Box::from(name),
            });
            self.signature
                .declarations
                .push(Declaration::assumption(0, type0));
            return Ok(Some(TypeInfo::Opaque { decl }));
        }
        Ok(None)
    }

    fn ensure_quotient(&mut self, quotient_sym: u32) -> Checked<Option<QuotientInfo>> {
        if let Some((_, info)) = self.quotients.iter().find(|(s, _)| *s == quotient_sym) {
            return Ok(Some(info.clone()));
        }
        if let Some(pos) = self.find_declared_entry(quotient_sym)
            && let SignatureEntryKind::Quotient {
                laws: [_, reflexive_decl, _, _],
                ..
            } = &self.signature.entries[pos].kind
        {
            let reflexive_decl = *reflexive_decl;
            let Some(family) = self.signature.quotient_family_for(pos as u32) else {
                return Ok(None);
            };
            let info = QuotientInfo {
                decl: pos as u32,
                reflexive_decl,
                family,
            };
            self.quotients.push((quotient_sym, info.clone()));
            return Ok(Some(info));
        }
        let Some(scheme) = self.ensure_quotient_scheme() else {
            return Ok(None);
        };
        let syntax = self.context.syntax;
        let Some(item_h) = self.context.item_for_symbol(quotient_sym) else {
            return Ok(None);
        };
        let Item::Data(data_def) = syntax.items.item(item_h) else {
            return Ok(None);
        };
        let Some(quotient_def) = data_def.quotient.as_ref() else {
            return Ok(None);
        };
        let quotient_name = data_def.name.as_str(syntax);
        let Some(carrier_sym) = data_symbol(self.context, quotient_def.carrier) else {
            return Ok(None);
        };
        let Some(carrier_info) = self.lower_data_symbol(carrier_sym)? else {
            return Ok(None);
        };
        let carrier_decl = match &carrier_info {
            TypeInfo::Quotient(info) => info.decl,
            TypeInfo::PlainData { decl, .. }
            | TypeInfo::Record { decl, .. }
            | TypeInfo::InductiveRecord { decl, .. }
            | TypeInfo::Integer { decl }
            | TypeInfo::Opaque { decl } => *decl,
            TypeInfo::Function { .. } => return Ok(None),
        };
        let carrier_ty = carrier_info.term(&mut self.signature.arena);
        let carrier_level = match &carrier_info {
            TypeInfo::Quotient(info) => {
                if info.family.levels[0] == info.family.levels[1] {
                    info.family.levels[0].clone()
                } else {
                    Level::Maximum(
                        Box::new(info.family.levels[0].clone()),
                        Box::new(info.family.levels[1].clone()),
                    )
                }
            }
            _ => Level::Constant(0),
        };

        // Lower the selected relation `R : carrier_ty -> carrier_ty -> Type<rel_level>`.
        let Some(rel_sym) = self.context.resolved.quotient_relation(quotient_sym) else {
            return Ok(None);
        };

        // Verify the quotient selects a closed, bodyful `MereEquivalence` conformance
        // targeting THIS exact carrier and relation (rejecting crossed evidence).
        let Some(selection) = quotient_def.equivalence.as_ref() else {
            return Err(self.fail("quotient must select a closed MereEquivalence conformance"));
        };
        let Some(conf_sym) = self.context.resolved.quotient_equivalence(quotient_sym) else {
            return Err(self.fail("quotient must select a closed MereEquivalence conformance"));
        };
        let Some(conf_item) = self.context.item_for_symbol(conf_sym.raw()) else {
            return Err(self.fail("quotient must select a closed MereEquivalence conformance"));
        };
        let Item::Conformance(conformance) = syntax.items.item(conf_item) else {
            return Err(self.fail("quotient must select a closed MereEquivalence conformance"));
        };
        let rel_arg_refs = syntax
            .type_references
            .type_reference_handles(quotient_def.relation_arguments);
        let selection_conf_args = syntax
            .type_references
            .type_reference_handles(selection.conformance_arguments);
        let selection_trait_lifetimes = syntax
            .items
            .identifier_path_members(selection.trait_lifetime_arguments);
        if !verify_quotient_conformance_target(
            self.context,
            conformance,
            carrier_sym,
            rel_sym.raw(),
            rel_arg_refs,
            selection_conf_args,
            &data_def.lifetime_parameters,
            selection_trait_lifetimes,
        ) {
            return Err(self
                .fail("quotient equivalence conformance selects a different carrier or relation"));
        }
        let conf_name = conformance
            .alias
            .as_ref()
            .map(|a| a.as_str(syntax))
            .unwrap_or("Equivalence");
        let mut member_is_empty = [false; 4];
        for (index, required_law) in ["proofs_agree", "reflexive", "symmetric", "transitive"]
            .into_iter()
            .enumerate()
        {
            let member = syntax
                .items
                .conformance_members(conformance.members)
                .iter()
                .find_map(|member| {
                    let ConformanceMember::Machine(m) = member else {
                        return None;
                    };
                    (m.name.as_str(syntax) == required_law).then_some(m)
                });
            let Some(member) = member else {
                return Err(self.fail("quotient MereEquivalence conformance is missing a law"));
            };
            if member.boundary || member.bodyless || !has_proof_signature(member) {
                return Err(self.fail("quotient equivalence law must be pure and bodyful"));
            }
            member_is_empty[index] = entry(syntax, member)
                .is_some_and(|state| syntax.items.statements(state.statements).is_empty());
        }

        let rel_name = syntax
            .items
            .identifier_path_members(quotient_def.relation)
            .last()
            .map(|ident| ident.as_str(syntax))
            .unwrap_or("related");
        let mut rel_level = Level::Constant(0);
        let mut rel_is_box_squash = false;
        let mut rel_is_transparent_id_on_set = false;
        let rel_handle = SymbolHandle::from_parts(rel_sym.raw(), 1);
        let existing_rel = self
            .predicates
            .iter()
            .find(|(s, _)| *s == rel_sym.raw())
            .map(|&(_, decl)| decl)
            .or_else(|| {
                self.signature
                    .entries
                    .iter()
                    .position(|entry| {
                        matches!(
                            &entry.kind,
                            SignatureEntryKind::Function { machine, .. }
                                | SignatureEntryKind::Assumption { declaration: machine }
                                if *machine == rel_handle
                        )
                    })
                    .map(|pos| pos as u32)
            });
        let (relation_decl, relation_term) = if let Some(existing) = existing_rel {
            let mut inst_levels = Vec::new();
            for &arg_ref in rel_arg_refs {
                let Some(lvl) = parse_type_ref_level(self.context, arg_ref, &[]) else {
                    return Err(self.fail("invalid level substitution on quotient relation"));
                };
                inst_levels.push(lvl);
            }
            let expected_arity =
                self.signature.declarations[existing as usize].level_arity as usize;
            if inst_levels.len() != expected_arity {
                return Err(self.fail("invalid level substitution on quotient relation"));
            }
            let rel_term = self.signature.arena.insert(Term::Constant {
                declaration: existing,
                levels: inst_levels,
            });
            if let Some(decl) = self.signature.declarations.get(existing as usize) {
                // Infer declared relation universe level from `decl.ty`.
                if let Term::Pi { codomain: pi1, .. } = self.signature.arena.get(decl.ty)
                    && let Term::Pi {
                        codomain: sort_t, ..
                    } = self.signature.arena.get(pi1)
                    && let Term::Sort(Sort::Type(lvl)) = self.signature.arena.get(sort_t)
                {
                    rel_level = lvl;
                }
                if let Some(outer_body) = decl.body
                    && let Term::Lambda { body: inner, .. } = self.signature.arena.get(outer_body)
                    && let Term::Lambda { body, .. } = self.signature.arena.get(inner)
                {
                    if matches!(self.signature.arena.get(body), Term::Box { .. }) {
                        rel_is_box_squash = true;
                    } else if let Term::Id { ty: id_ty, .. } = self.signature.arena.get(body)
                        && let Term::Constant { declaration, .. } = self.signature.arena.get(id_ty)
                        && matches!(
                            self.signature
                                .entries
                                .get(declaration as usize)
                                .map(|e| &e.kind),
                            Some(
                                SignatureEntryKind::Data { .. }
                                    | SignatureEntryKind::Quotient { .. }
                            )
                        )
                    {
                        rel_is_transparent_id_on_set = true;
                    }
                }
            }
            (existing, rel_term)
        } else {
            let Some((_, math_handle)) = self
                .context
                .resolved
                .mathematical_definitions
                .iter()
                .find(|(sym, _)| *sym == rel_sym)
            else {
                return Err(self.fail("unresolved quotient relation definition"));
            };
            let math_def = syntax.root_mathematical_definition(*math_handle);
            let type_params = syntax.items.type_parameters(math_def.type_parameters);
            if type_params.len() != rel_arg_refs.len() {
                return Err(self.fail("invalid level substitution on quotient relation"));
            }
            let mut def_level_env = Vec::with_capacity(type_params.len());
            let mut inst_levels = Vec::with_capacity(type_params.len());
            for (idx, (tp, &arg_ref)) in type_params.iter().zip(rel_arg_refs.iter()).enumerate() {
                let Some(tp_sym) = self
                    .context
                    .resolved
                    .parameter_symbol(tp.name.source_span())
                else {
                    return Err(self.fail("invalid level substitution on quotient relation"));
                };
                let Some(inst_lvl) = parse_type_ref_level(self.context, arg_ref, &[]) else {
                    return Err(self.fail("invalid level substitution on quotient relation"));
                };
                def_level_env.push((tp_sym, Level::Parameter(idx as u32)));
                inst_levels.push(inst_lvl);
            }
            if let MathematicalTypeNode::Ordinary(res_ref) =
                syntax.items.mathematical_type(math_def.result)
                && let Some(Sort::Type(parsed_lvl)) =
                    parse_type_sort_level(self.context, *res_ref, &def_level_env)
            {
                rel_level = parsed_lvl;
            }
            let rel_sort = self
                .signature
                .arena
                .insert(Term::Sort(Sort::Type(rel_level.clone())));
            let rel_pi_inner = self.signature.arena.insert(Term::Pi {
                domain: carrier_ty,
                codomain: rel_sort,
            });
            let rel_ty = self.signature.arena.insert(Term::Pi {
                domain: carrier_ty,
                codomain: rel_pi_inner,
            });
            let body_opt = match math_def.body {
                MathematicalDefinitionBody::Definition(body_expr) => {
                    let param_handles = syntax.items.mathematical_parameters(math_def.parameters);
                    if param_handles.len() != 2 {
                        return Err(self.fail("quotient relation must take two carrier parameters"));
                    }
                    let p0 = syntax
                        .items
                        .mathematical_parameter(param_handles[0])
                        .name
                        .as_str(syntax);
                    let p1 = syntax
                        .items
                        .mathematical_parameter(param_handles[1])
                        .name
                        .as_str(syntax);
                    let env = [(p0, self.var_term(1)), (p1, self.var_term(0))];
                    let Some(lowered_body) = self.lower_proposition(body_expr, &env)? else {
                        return Err(self.fail("unsupported quotient relation body"));
                    };
                    if matches!(self.signature.arena.get(lowered_body), Term::Box { .. }) {
                        rel_is_box_squash = true;
                    } else if let Term::Id { ty: id_ty, .. } =
                        self.signature.arena.get(lowered_body)
                        && let Term::Constant { declaration, .. } = self.signature.arena.get(id_ty)
                        && matches!(
                            self.signature
                                .entries
                                .get(declaration as usize)
                                .map(|e| &e.kind),
                            Some(
                                SignatureEntryKind::Data { .. }
                                    | SignatureEntryKind::Quotient { .. }
                            )
                        )
                    {
                        rel_is_transparent_id_on_set = true;
                    }
                    let inner_lam = self.signature.arena.insert(Term::Lambda {
                        domain: carrier_ty,
                        body: lowered_body,
                    });
                    let outer_lam = self.signature.arena.insert(Term::Lambda {
                        domain: carrier_ty,
                        body: inner_lam,
                    });
                    Some(outer_lam)
                }
                MathematicalDefinitionBody::Assumption => None,
                MathematicalDefinitionBody::DependentArrow { .. } => {
                    return Err(self.fail("unsupported quotient relation body"));
                }
            };
            let decl = self.signature.declarations.len() as u32;
            self.signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Function {
                    machine: SymbolHandle::from_parts(rel_sym.raw(), 1),
                    cases: None,
                },
                name: Box::from(rel_name),
            });
            let level_arity = type_params.len() as u32;
            match body_opt {
                Some(body) => self.signature.declarations.push(Declaration::definition(
                    level_arity,
                    rel_ty,
                    body,
                )),
                None => self
                    .signature
                    .declarations
                    .push(Declaration::assumption(level_arity, rel_ty)),
            }
            self.predicates.push((rel_sym.raw(), decl));
            let rel_term = self.signature.arena.insert(Term::Constant {
                declaration: decl,
                levels: inst_levels,
            });
            (decl, rel_term)
        };
        let relation_ty = relation_term;

        // Emit the 4 selected `MereEquivalence` statements:
        // `[proofs_agree, reflexive, symmetric, transitive]`.
        let v0 = self.var_term(0);
        let v1 = self.var_term(1);
        let v2 = self.var_term(2);
        let rel_10 = self.signature.arena.apply_arguments(relation_ty, &[v1, v0]);
        let rel_10_s1 = shift(&mut self.signature.arena, rel_10, 0, 1);
        let rel_10_s2 = shift(&mut self.signature.arena, rel_10, 0, 2);
        let prop_eq = self.signature.arena.insert(Term::Id {
            ty: rel_10_s2,
            left: v1,
            right: v0,
        });
        let prop_inner = self.signature.arena.insert(Term::Pi {
            domain: rel_10_s1,
            codomain: prop_eq,
        });
        let is_mere_rel = self.signature.arena.insert(Term::Pi {
            domain: rel_10,
            codomain: prop_inner,
        });

        let prop_stmt = self.push_quotient_equiv_law(
            conf_name,
            "proofs_agree",
            vec![carrier_ty, carrier_ty],
            Vec::new(),
            is_mere_rel,
            rel_is_box_squash || rel_is_transparent_id_on_set,
        );
        let rel_00 = self.signature.arena.apply_arguments(relation_ty, &[v0, v0]);
        let refl_stmt = self.push_quotient_equiv_law(
            conf_name,
            "reflexive",
            vec![carrier_ty],
            Vec::new(),
            rel_00,
            member_is_empty[1] && rel_is_transparent_id_on_set,
        );
        let rel_01 = self.signature.arena.apply_arguments(relation_ty, &[v0, v1]);
        let sym_stmt = self.push_quotient_equiv_law(
            conf_name,
            "symmetric",
            vec![carrier_ty, carrier_ty],
            vec![rel_10],
            rel_01,
            member_is_empty[2] && rel_is_transparent_id_on_set,
        );
        let rel_21 = self.signature.arena.apply_arguments(relation_ty, &[v2, v1]);
        let rel_20 = self.signature.arena.apply_arguments(relation_ty, &[v2, v0]);
        let trans_stmt = self.push_quotient_equiv_law(
            conf_name,
            "transitive",
            vec![carrier_ty, carrier_ty, carrier_ty],
            vec![rel_21, rel_10],
            rel_20,
            member_is_empty[3] && rel_is_transparent_id_on_set,
        );

        let levels = [carrier_level.clone(), rel_level.clone()];
        let family = QuotientFamily {
            scheme,
            levels: levels.clone(),
            carrier: carrier_ty,
            relation: relation_ty,
        };
        let quotient_body = family.quotient(&mut self.signature.arena);
        let quotient_level = if carrier_level == rel_level {
            carrier_level
        } else {
            Level::Maximum(Box::new(carrier_level), Box::new(rel_level))
        };
        let quotient_sort = self
            .signature
            .arena
            .insert(Term::Sort(Sort::Type(quotient_level)));
        let quotient_decl = self.signature.declarations.len() as u32;
        self.signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Quotient {
                declaration: SymbolHandle::from_parts(quotient_sym, 1),
                carrier: carrier_decl,
                relation: relation_decl,
                relation_term: relation_ty,
                levels,
                laws: [prop_stmt, refl_stmt, sym_stmt, trans_stmt],
                type_identity: Box::from(quotient_name),
            },
            name: Box::from(quotient_name),
        });
        self.signature
            .declarations
            .push(Declaration::definition(0, quotient_sort, quotient_body));
        let info = QuotientInfo {
            decl: quotient_decl,
            reflexive_decl: refl_stmt,
            family,
        };
        self.quotients.push((quotient_sym, info.clone()));
        Ok(Some(info))
    }

    fn push_quotient_equiv_law(
        &mut self,
        conf_name: &str,
        member_name: &str,
        formals: Vec<TermHandle>,
        premises: Vec<TermHandle>,
        goal: TermHandle,
        prove_directly: bool,
    ) -> u32 {
        let stmt_ty = statement(self.signature, &formals, &premises, goal);
        let stmt_decl = self.signature.declarations.len() as u32;
        let full_name: Box<str> = format!("{conf_name}::{member_name}").into_boxed_str();
        let law_index = self.signature.laws.len() as u32;
        self.signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Statement { law: law_index },
            name: full_name.clone(),
        });
        self.signature
            .declarations
            .push(Declaration::assumption(0, stmt_ty));
        let formal_names: Vec<Box<str>> = (0..formals.len())
            .map(|i| format!("x{i}").into_boxed_str())
            .collect();
        self.signature.laws.push(Law {
            machine: SymbolHandle::from_parts(stmt_decl + 1, 1),
            clause: 0,
            statement: stmt_decl,
            formals,
            premises,
            goal,
            declared: None,
            proof: if prove_directly {
                LawProof::Direct(LawCase::default())
            } else {
                LawProof::Assumed
            },
            formal_names,
            machine_name: full_name.clone(),
            text: full_name,
            source: None,
        });
        stmt_decl
    }

    /// Ensures a pure helper machine (e.g. `sum_representative`, `op3_rep`, or
    /// a `Quotient::define` / `Quotient::lift` machine) is declared in
    /// `self.signature`.
    fn ensure_function(&mut self, sym: u32) -> Checked<Option<u32>> {
        if let Some(&(_, decl)) = self.functions.iter().find(|(s, _)| *s == sym) {
            return Ok(Some(decl));
        }
        if self.active_functions.contains(&sym) {
            return Ok(None);
        }
        let handle = SymbolHandle::from_parts(sym, 1);
        let syntax = self.context.syntax;
        let Some(item_h) = self.context.item_for_symbol(sym) else {
            return Ok(None);
        };
        let Item::Machine(machine) = syntax.items.item(item_h) else {
            return Ok(None);
        };
        if !has_proof_signature(machine) {
            return Ok(None);
        }
        let lifted_call = lift_or_define_call(self.context, machine);
        let Some(state) = entry(syntax, machine) else {
            return Ok(None);
        };
        let Some(ret_info) = self.lower_type_ref(state.return_type)? else {
            return Ok(None);
        };
        let param_handles = syntax.items.state_parameters(state.parameters);
        let mut param_infos = Vec::with_capacity(param_handles.len());
        let mut param_syms = Vec::with_capacity(param_handles.len());
        let mut param_domains = Vec::with_capacity(param_handles.len());
        let mut param_names = Vec::with_capacity(param_handles.len());
        for &param_h in param_handles {
            let param = syntax.items.state_parameter(param_h);
            let Some(p_info) = self.lower_type_ref(param.type_reference)? else {
                return Ok(None);
            };
            param_domains.push(p_info.term(&mut self.signature.arena));
            param_infos.push(p_info);
            param_syms.push(data_symbol(self.context, param.type_reference));
            param_names.push(param.name.as_str(syntax));
        }
        let ret_ty = ret_info.term(&mut self.signature.arena);
        let mut fn_ty = ret_ty;
        for &domain in param_domains.iter().rev() {
            fn_ty = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: fn_ty,
            });
        }
        if let Some(pos) = self.signature.entries.iter().position(|entry| {
            matches!(
                &entry.kind,
                SignatureEntryKind::Function { machine, .. } if *machine == handle
            )
        }) && self
            .signature
            .declarations
            .get(pos)
            .is_some_and(|existing| {
                self.signature.arena.structurally_equal(existing.ty, fn_ty)
                    && (lifted_call.is_none() || existing.body.is_some())
            })
        {
            let decl = pos as u32;
            self.functions.push((sym, decl));
            return Ok(Some(decl));
        }
        let saved_rec = self.active_recursion.take();
        let saved_fields = std::mem::take(&mut self.saved_fields);
        self.active_functions.push(sym);
        let result = self.ensure_function_body(
            sym,
            handle,
            machine,
            state,
            lifted_call,
            &ret_info,
            ret_ty,
            fn_ty,
            &param_infos,
            &param_syms,
            &param_domains,
            &param_names,
        );
        self.active_functions.pop();
        self.active_recursion = saved_rec;
        self.saved_fields = saved_fields;
        result
    }

    #[allow(clippy::too_many_arguments)]
    fn ensure_function_body(
        &mut self,
        sym: u32,
        handle: SymbolHandle,
        machine: &'syntax Machine,
        state: &'syntax State,
        lifted_call: Option<(u32, u32, Vec<ExpressionHandle>)>,
        ret_info: &TypeInfo,
        ret_ty: TermHandle,
        fn_ty: TermHandle,
        param_infos: &[TypeInfo],
        param_syms: &[Option<u32>],
        param_domains: &[TermHandle],
        param_names: &[&'syntax str],
    ) -> Checked<Option<u32>> {
        let syntax = self.context.syntax;
        if let Some((op_sym, respects_sym, call_args)) = lifted_call {
            return self.ensure_lifted_function(sym, machine, op_sym, respects_sym, &call_args);
        }
        // If this machine is a Pass-1 recursive/record carrier function (e.g.
        // `|nat|::add`, `|rat|::rat_add`, `|rat|::rat_within`, `|metric|::nat_max`),
        // lower it via `declare_carrier_function` so it carries its real defining
        // equations and recursion cases.
        if let Some(carrier_sym) = recursive_result(self.context, machine).or_else(|| {
            data_symbol(self.context, state.return_type)
                .and_then(|s| nested_record_carrier(self.context, s, &mut Vec::new()))
        }) && !requires_pass2_carrier(self.context, carrier_sym)
            && param_syms.iter().all(|sym| {
                sym.is_none_or(|s| {
                    !requires_pass2_carrier(self.context, s)
                        && !is_non_recursive_variant_data(self.context, s)
                })
            })
            && let Some(inductive) = Inductive::declare(self.context, carrier_sym, self.signature)
            && let Some(decl) = declare_carrier_function(
                self.context,
                &inductive,
                self.signature,
                sym,
                machine,
                &mut Vec::new(),
            )
            && self
                .signature
                .declarations
                .get(decl as usize)
                .is_some_and(|existing| self.signature.arena.structurally_equal(existing.ty, fn_ty))
        {
            self.functions.push((sym, decl));
            return Ok(Some(decl));
        }
        if let Some((full_term, cases)) = self.lower_plain_data_recursive_function(
            sym,
            machine,
            state,
            param_infos,
            param_syms,
            param_domains,
            param_names,
            ret_ty,
        )? {
            let decl = self.signature.declarations.len() as u32;
            self.signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Function {
                    machine: handle,
                    cases: Some(cases),
                },
                name: Box::from(machine.name.as_str(syntax)),
            });
            self.signature
                .declarations
                .push(Declaration::definition(0, fn_ty, full_term));
            self.functions.push((sym, decl));
            return Ok(Some(decl));
        }
        let stmts = syntax.items.statements(state.statements);
        let transparent_body = if let Some((&last_stmt, leading)) = stmts.split_last()
            && !machine_is_self_recursive(self.context, sym)
            && leading.iter().all(|&s| {
                matches!(
                    syntax.statements.statement(s),
                    StatementNode::LocalData(_)
                        | StatementNode::Call(_)
                        | StatementNode::Expression(_)
                        | StatementNode::Assignment(_)
                        | StatementNode::ProofOutputBindingStatement(_)
                )
            }) {
            let tail_expr = statement_expression(syntax, last_stmt).or_else(|| {
                match syntax.statements.statement(last_stmt) {
                    StatementNode::Transition(trans_h) => {
                        let trans = syntax.statements.transition(*trans_h);
                        (matches!(trans.guard, TransitionGuardNode::Always)
                            && trans.patterns.is_empty())
                        .then(|| {
                            syntax
                                .statements
                                .transition_target(trans.target)
                                .expression()
                        })
                        .flatten()
                    }
                    StatementNode::Dispatch(disp_h) => {
                        let disp = syntax.statements.dispatch(*disp_h);
                        if disp.subjects.is_empty()
                            && let [arm] = disp.arms.as_ref()
                            && matches!(arm.guard, TransitionGuardNode::Always)
                        {
                            syntax.statements.transition_target(arm.target).expression()
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            });
            if let Some(body_expr) = tail_expr {
                let needs_record_proofs = matches!(
                    ret_info,
                    TypeInfo::Record {
                        strict_conditions,
                        ..
                    } if *strict_conditions > 0
                );
                let count = param_names.len();
                let mut env: Vec<(&str, TermHandle)> = param_names
                    .iter()
                    .enumerate()
                    .map(|(idx, &name)| (name, self.var_term(count - 1 - idx)))
                    .collect();
                let mut locals_ok = true;
                let mut leading_proofs: Vec<TermHandle> = Vec::new();
                for &stmt_h in leading {
                    match syntax.statements.statement(stmt_h) {
                        StatementNode::LocalData(local_h) => {
                            let local = syntax.statements.local_data(*local_h);
                            if !local.initial_value.is_valid() {
                                locals_ok = false;
                                break;
                            }
                            let local_name = local.name.as_str(syntax);
                            if local_name != "_" {
                                if let Some(val) = self.lower_expr(local.initial_value, &env)? {
                                    env.push((local_name, val));
                                } else {
                                    locals_ok = false;
                                    break;
                                }
                            }
                        }
                        StatementNode::Call(call_stmt) if needs_record_proofs => {
                            if let Some(call) =
                                syntax.expressions.call_if_present(call_stmt.expression)
                                && let Some(callee_sym) = call_target_machine_symbol(
                                    self.context,
                                    call_stmt.expression,
                                    call,
                                )
                                && let Some(callee_stmts) = self.ensure_cited_theorem(callee_sym)?
                                && let [stmt_decl] = callee_stmts.as_slice()
                            {
                                let call_args =
                                    syntax.expressions.expression_handles(call.arguments);
                                let mut arg_terms = Vec::with_capacity(call_args.len());
                                let mut args_ok = true;
                                for &arg_h in call_args {
                                    if let Some(arg_term) = self.lower_expr(arg_h, &env)? {
                                        arg_terms.push(arg_term);
                                    } else {
                                        args_ok = false;
                                        break;
                                    }
                                }
                                if args_ok {
                                    let head = self.const_term(*stmt_decl);
                                    let proof_term =
                                        self.signature.arena.apply_arguments(head, &arg_terms);
                                    leading_proofs.push(proof_term);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                if locals_ok {
                    let saved_proofs =
                        std::mem::replace(&mut self.pending_record_proofs, leading_proofs);
                    let body_result = self.lower_expr(body_expr, &env);
                    self.pending_record_proofs = saved_proofs;
                    if let Some(mut body) = body_result? {
                        for &domain in param_domains.iter().rev() {
                            body = self.signature.arena.insert(Term::Lambda { domain, body });
                        }
                        Some(body)
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        };
        let decl = self.signature.declarations.len() as u32;
        self.signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: handle,
                cases: None,
            },
            name: Box::from(machine.name.as_str(syntax)),
        });
        let declaration = match transparent_body {
            Some(body) => Declaration::definition(0, fn_ty, body),
            None => Declaration::assumption(0, fn_ty),
        };
        self.signature.declarations.push(declaration);
        self.functions.push((sym, decl));
        Ok(Some(decl))
    }

    fn lower_nested_transition_arm(
        &mut self,
        enclosing_machine: &'syntax Machine,
        target_expr: ExpressionHandle,
        branch_env: &[(&'syntax str, TermHandle)],
    ) -> Checked<Option<TermHandle>> {
        let syntax = self.context.syntax;
        let Some(call) = syntax.expressions.call_if_present(target_expr) else {
            return Ok(None);
        };
        let nested_callee_name = if !call.target.as_str(syntax).is_empty() {
            call.target.as_str(syntax)
        } else if call.callee.is_valid()
            && let ExpressionNode::Name { members, .. } = syntax.expressions.expression(call.callee)
            && let [ident] = syntax.expressions.identifier_path_members(*members)
        {
            ident.as_str(syntax)
        } else {
            ""
        };
        if nested_callee_name.is_empty() {
            return Ok(None);
        }
        let Some(nested_machine) = enclosing_machine
            .nested_machines
            .handles()
            .filter_map(|item_handle| match syntax.items.item(item_handle) {
                Item::Machine(nested) => Some(nested),
                _ => None,
            })
            .find(|nested| nested.name.as_str(syntax) == nested_callee_name)
        else {
            return Ok(None);
        };
        if !nested_machine.nested_machines.is_empty() {
            return Ok(None);
        }
        let Some(nested_state) = entry(syntax, nested_machine) else {
            return Ok(None);
        };
        let nested_params = syntax.items.state_parameters(nested_state.parameters);
        let call_args = syntax.expressions.expression_handles(call.arguments);
        if nested_params.len() != call_args.len() {
            return Ok(None);
        }
        let mut nested_env: Vec<(&'syntax str, TermHandle)> =
            Vec::with_capacity(nested_params.len());
        for (&param_handle, &arg_expr) in nested_params.iter().zip(call_args.iter()) {
            let param = syntax.items.state_parameter(param_handle);
            let Some(arg_term) = self.lower_expr(arg_expr, branch_env)? else {
                return Ok(None);
            };
            nested_env.push((param.name.as_str(syntax), arg_term));
        }
        let nested_stmts = syntax.items.statements(nested_state.statements);
        let Some((&last_stmt, leading_stmts)) = nested_stmts.split_last() else {
            return Ok(None);
        };
        for &leading_stmt in leading_stmts {
            match syntax.statements.statement(leading_stmt) {
                StatementNode::LocalData(local_handle) => {
                    let local = syntax.statements.local_data(*local_handle);
                    if !local.initial_value.is_valid() {
                        return Ok(None);
                    }
                    let Some(value_term) = self.lower_expr(local.initial_value, &nested_env)?
                    else {
                        return Ok(None);
                    };
                    nested_env.push((local.name.as_str(syntax), value_term));
                }
                StatementNode::Call(_)
                | StatementNode::Expression(_)
                | StatementNode::Assignment(_)
                | StatementNode::ProofOutputBindingStatement(_) => {}
                _ => return Ok(None),
            }
        }
        let Some(tail_expr) = statement_expression(syntax, last_stmt) else {
            return Ok(None);
        };
        self.lower_expr(tail_expr, &nested_env)
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_plain_data_recursive_function(
        &mut self,
        sym: u32,
        machine: &'syntax Machine,
        state: &'syntax State,
        param_infos: &[TypeInfo],
        param_syms: &[Option<u32>],
        param_domains: &[TermHandle],
        param_names: &[&'syntax str],
        ret_ty: TermHandle,
    ) -> Checked<Option<(TermHandle, FunctionCases)>> {
        let syntax = self.context.syntax;
        let stmts = syntax.items.statements(state.statements);
        let Some(selection) = terminal_dispatch_selection(syntax, stmts) else {
            return Ok(None);
        };
        if selection.leading_count != 0 {
            return Ok(None);
        }
        let Some(subject_expr) = selection.subject else {
            return Ok(None);
        };
        let ExpressionNode::Name { members, .. } = syntax.expressions.expression(subject_expr)
        else {
            return Ok(None);
        };
        let [subject_ident] = syntax.expressions.identifier_path_members(*members) else {
            return Ok(None);
        };
        let subject_name = subject_ident.as_str(syntax);
        let Some(subject) = param_names.iter().position(|&name| name == subject_name) else {
            return Ok(None);
        };
        let TypeInfo::PlainData {
            decl: data_decl,
            shape,
        } = &param_infos[subject]
        else {
            return Ok(None);
        };
        let data_decl = *data_decl;
        let shape = shape.clone();
        let Some(subject_sym) = param_syms[subject] else {
            return Ok(None);
        };
        let Some(item_h) = self.context.item_for_symbol(subject_sym) else {
            return Ok(None);
        };
        let Item::Data(data_def) = syntax.items.item(item_h) else {
            return Ok(None);
        };
        let variants: Vec<_> = syntax
            .items
            .data_members(data_def.members)
            .iter()
            .filter_map(|member| match member {
                DataMember::Variant(variant) => Some(variant),
                DataMember::Field(_) | DataMember::Retired(_) => None,
            })
            .collect();
        if variants.len() != shape.cases() {
            return Ok(None);
        }
        let count = param_names.len();
        let others: Vec<usize> = (0..count).filter(|&index| index != subject).collect();
        let rest = others.len() as u32;
        let mut landing = ret_ty;
        for &other_index in others.iter().rev() {
            landing = self.signature.arena.insert(Term::Pi {
                domain: param_domains[other_index],
                codomain: landing,
            });
        }
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: param_domains[subject],
            body: landing,
        });
        let mut branches = Vec::with_capacity(shape.cases());
        for (case_index, variant) in variants.iter().enumerate() {
            let expected_variant = (subject_sym, case_index as u32);
            let Some(arm) = find_variant_arm(self.context, &selection.arms, expected_variant)
            else {
                return Ok(None);
            };
            let Some(target_expr) = arm.value else {
                return Ok(None);
            };
            let payload_fields = syntax.items.data_payload_fields(variant.payload);
            if payload_fields.len() != shape.arity(case_index) as usize {
                return Ok(None);
            }
            let case_value =
                shape.case_value(&mut self.signature.arena, data_decl, case_index, rest);
            let mut branch_env: Vec<(&'syntax str, TermHandle)> =
                Vec::with_capacity(count + payload_fields.len());
            branch_env.push((param_names[subject], case_value));
            for (pos, &other_index) in others.iter().enumerate() {
                branch_env.push((
                    param_names[other_index],
                    self.var_term(others.len() - 1 - pos),
                ));
            }
            let mut recursive_fields = Vec::new();
            let mut case_saved_fields = Vec::with_capacity(payload_fields.len());
            for (field_idx, payload_field) in payload_fields.iter().enumerate() {
                let field_term = shape.field(
                    &mut self.signature.arena,
                    case_index,
                    field_idx as u32,
                    rest,
                );
                case_saved_fields.push((payload_field.name.as_str(syntax), field_term));
                if let Some(ih_term) = shape.hypothesis(
                    &mut self.signature.arena,
                    case_index,
                    field_idx as u32,
                    rest,
                ) {
                    recursive_fields.push((field_term, ih_term));
                }
            }
            if let MatchPattern::Destructure(destructure) = &arm.pattern {
                for (pos, field_pattern) in syntax
                    .expressions
                    .match_fields(destructure.fields)
                    .iter()
                    .enumerate()
                {
                    let field_name = field_pattern.member.as_str(syntax);
                    let field_idx = if field_name.is_empty() {
                        if pos < payload_fields.len() {
                            pos
                        } else {
                            return Ok(None);
                        }
                    } else if let Some(found) = payload_fields
                        .iter()
                        .position(|field| field.name.as_str(syntax) == field_name)
                    {
                        found
                    } else {
                        return Ok(None);
                    };
                    if let MatchFieldAction::Bind(ident) = &field_pattern.action {
                        branch_env.push((ident.as_str(syntax), case_saved_fields[field_idx].1));
                    }
                }
            }
            let prev_rec = self.active_recursion.replace(ActiveRecursion {
                machine_sym: sym,
                subject_param: subject,
                param_count: count,
                recursive_fields,
            });
            let prev_saved = std::mem::replace(&mut self.saved_fields, case_saved_fields);
            let lowered_branch =
                match self.lower_nested_transition_arm(machine, target_expr, &branch_env)? {
                    Some(inlined) => Ok(Some(inlined)),
                    None => self.lower_expr(target_expr, &branch_env),
                };
            self.active_recursion = prev_rec;
            self.saved_fields = prev_saved;
            let Some(mut branch_body) = lowered_branch? else {
                return Ok(None);
            };
            for &other_index in others.iter().rev() {
                branch_body = self.signature.arena.insert(Term::Lambda {
                    domain: param_domains[other_index],
                    body: branch_body,
                });
            }
            branches.push(shape.branch(
                &mut self.signature.arena,
                data_decl,
                motive,
                case_index,
                branch_body,
            ));
        }
        let subject_var = self.var_term(count - 1 - subject);
        let induction = shape.induct(
            &mut self.signature.arena,
            data_decl,
            motive,
            &branches,
            subject_var,
        );
        let other_vars: Vec<TermHandle> = others
            .iter()
            .map(|&other_index| self.var_term(count - 1 - other_index))
            .collect();
        let mut full_term = self.signature.arena.apply_arguments(induction, &other_vars);
        for &domain in param_domains.iter().rev() {
            full_term = self.signature.arena.insert(Term::Lambda {
                domain,
                body: full_term,
            });
        }
        Ok(Some((
            full_term,
            FunctionCases {
                data: data_decl,
                subject: subject as u32,
                arity: count as u32,
                motive,
                branches,
            },
        )))
    }

    /// Lowers a $k$-ary `Quotient::define` / `Quotient::lift` machine into a
    /// transparent nested `QUOTIENT_LIFT` definition in `self.signature`
    /// (zero funext, zero UIP), enabling `QUOTIENT_LIFT_BETA` at every lifted
    /// quotient position.
    fn ensure_lifted_function(
        &mut self,
        sym: u32,
        machine: &Machine,
        op_sym: u32,
        respects_sym: u32,
        call_args: &[ExpressionHandle],
    ) -> Checked<Option<u32>> {
        let syntax = self.context.syntax;
        let Some(state) = entry(syntax, machine) else {
            return Ok(None);
        };
        // Validate `op_sym` and `respects_sym` are bodyful, pure machines.
        let Some(op_item) = self.context.item_for_symbol(op_sym) else {
            return Err(self.fail("Quotient::lift unresolved representative operation"));
        };
        let Item::Machine(op_machine) = syntax.items.item(op_item) else {
            return Err(self.fail("Quotient::lift unresolved representative operation"));
        };
        if op_machine.boundary || op_machine.bodyless || !has_proof_signature(op_machine) {
            return Err(
                self.fail("Quotient::lift representative operation must be pure and bodyful")
            );
        }
        let Some(resp_item) = self.context.item_for_symbol(respects_sym) else {
            return Err(self.fail("Quotient::lift unresolved congruence theorem"));
        };
        let Item::Machine(resp_machine) = syntax.items.item(resp_item) else {
            return Err(self.fail("Quotient::lift unresolved congruence theorem"));
        };
        if resp_machine.boundary || resp_machine.bodyless || !has_proof_signature(resp_machine) {
            return Err(self.fail("Quotient::lift congruence theorem must be pure and bodyful"));
        }

        // Lower return type and verify it has a checked set proof.
        let Some(ret_info) = self.lower_type_ref(state.return_type)? else {
            return Ok(None);
        };
        let ret_ty = ret_info.term(&mut self.signature.arena);
        let Some(ret_set_proof) = ret_info.set_proof(self.signature) else {
            return Err(self.fail("Quotient::lift target type requires checked setness"));
        };
        let ret_quotient = match &ret_info {
            TypeInfo::Quotient(info) => Some(info.clone()),
            _ => None,
        };

        // Lower machine parameters and classify quotient vs non-quotient positions.
        let param_handles = syntax.items.state_parameters(state.parameters);
        let mut param_names: Vec<&str> = Vec::with_capacity(param_handles.len());
        let mut param_infos: Vec<TypeInfo> = Vec::with_capacity(param_handles.len());
        let mut lift_params: Vec<LiftParamSpec> = Vec::with_capacity(param_handles.len());
        for (idx, &param_h) in param_handles.iter().enumerate() {
            let param = syntax.items.state_parameter(param_h);
            let Some(info) = self.lower_type_ref(param.type_reference)? else {
                return Ok(None);
            };
            let domain = info.term(&mut self.signature.arena);
            let quotient = match &info {
                TypeInfo::Quotient(q) => Some(q.clone()),
                _ => None,
            };
            param_names.push(param.name.as_str(syntax));
            param_infos.push(info);
            lift_params.push(LiftParamSpec {
                formal_index: idx,
                quotient,
                domain,
            });
        }

        // Map each `op_sym` call argument back to its formal index in `machine`.
        let mut arg_to_formal: Vec<usize> = Vec::with_capacity(call_args.len());
        for &arg_h in call_args {
            let Some(name) = simple_ident(syntax, arg_h) else {
                return Ok(None);
            };
            let Some(pos) = param_names.iter().position(|&p| p == name) else {
                return Ok(None);
            };
            arg_to_formal.push(pos);
        }

        let quotient_formals: Vec<usize> = lift_params
            .iter()
            .filter(|spec| spec.quotient.is_some())
            .map(|spec| spec.formal_index)
            .collect();
        if quotient_formals.is_empty() {
            return Ok(None);
        }
        let non_quotient_formals: Vec<usize> = lift_params
            .iter()
            .filter(|spec| spec.quotient.is_none())
            .map(|spec| spec.formal_index)
            .collect();

        // Validate `resp_machine`'s contract (`requires`/`ensures`, operation
        // identity, selected quotient relation, no extra non-op/non-carrier
        // premises, and exact argument mapping) BEFORE admitting `respects_decl`.
        self.validate_respects_contract(
            op_sym,
            op_machine,
            resp_machine,
            &lift_params,
            &quotient_formals,
            &non_quotient_formals,
            &arg_to_formal,
            ret_quotient.as_ref(),
        )?;

        // Lower representative operation `op_sym`.
        let Some(op_decl) = self.ensure_function(op_sym)? else {
            return Ok(None);
        };
        let op_const = self.const_term(op_decl);

        let k = quotient_formals.len();
        let n_non_q = non_quotient_formals.len();
        let total_value_binders = 2 * k + n_non_q;
        let total_binders = total_value_binders + k;

        let mut resp_binders: Vec<TermHandle> = Vec::with_capacity(total_binders);
        for &qf in &quotient_formals {
            let carrier = lift_params[qf]
                .quotient
                .as_ref()
                .expect("quotient formal")
                .family
                .carrier;
            resp_binders.push(carrier);
            resp_binders.push(carrier);
        }
        for &nf in &non_quotient_formals {
            resp_binders.push(lift_params[nf].domain);
        }
        for (j, &qf) in quotient_formals.iter().enumerate() {
            let rel = lift_params[qf]
                .quotient
                .as_ref()
                .expect("quotient formal")
                .family
                .relation;
            let depth_now = total_value_binders + j;
            let a_var = self.var_term(depth_now - 1 - (2 * j));
            let b_var = self.var_term(depth_now - 1 - (2 * j + 1));
            let shifted_rel = shift(&mut self.signature.arena, rel, 0, depth_now as u32);
            let rel_ab = self
                .signature
                .arena
                .apply_arguments(shifted_rel, &[a_var, b_var]);
            resp_binders.push(rel_ab);
        }
        let mut op_left_args = Vec::with_capacity(arg_to_formal.len());
        let mut op_right_args = Vec::with_capacity(arg_to_formal.len());
        for &formal_idx in &arg_to_formal {
            if let Some(j) = quotient_formals.iter().position(|&qf| qf == formal_idx) {
                op_left_args.push(self.var_term(total_binders - 1 - (2 * j)));
                op_right_args.push(self.var_term(total_binders - 1 - (2 * j + 1)));
            } else if let Some(nj) = non_quotient_formals.iter().position(|&nf| nf == formal_idx) {
                let v = self.var_term(total_binders - 1 - (2 * k + nj));
                op_left_args.push(v);
                op_right_args.push(v);
            } else {
                return Ok(None);
            }
        }
        let op_left = self
            .signature
            .arena
            .apply_arguments(op_const, &op_left_args);
        let op_right = self
            .signature
            .arena
            .apply_arguments(op_const, &op_right_args);
        let mut resp_ty = match &ret_quotient {
            Some(ret_q) => {
                let shifted_ret_rel = shift(
                    &mut self.signature.arena,
                    ret_q.family.relation,
                    0,
                    total_binders as u32,
                );
                self.signature
                    .arena
                    .apply_arguments(shifted_ret_rel, &[op_left, op_right])
            }
            None => self.signature.arena.insert(Term::Id {
                ty: ret_ty,
                left: op_left,
                right: op_right,
            }),
        };
        for &domain in resp_binders.iter().rev() {
            resp_ty = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: resp_ty,
            });
        }
        let respects_decl = self.signature.declarations.len() as u32;
        self.signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Proof {
                machine: SymbolHandle::from_parts(sym, 1),
            },
            name: Box::from(resp_machine.name.as_str(syntax)),
        });
        self.signature
            .declarations
            .push(Declaration::assumption(0, resp_ty));

        let ret_level = match &ret_quotient {
            Some(ret_q) => {
                if ret_q.family.levels[0] == ret_q.family.levels[1] {
                    ret_q.family.levels[0].clone()
                } else {
                    Level::Maximum(
                        Box::new(ret_q.family.levels[0].clone()),
                        Box::new(ret_q.family.levels[1].clone()),
                    )
                }
            }
            None => Level::Constant(0),
        };
        let arg_templates: Vec<LiftArgTemplate> = arg_to_formal
            .iter()
            .map(|&formal_idx| {
                if quotient_formals.contains(&formal_idx) {
                    LiftArgTemplate::QuotientFormal(formal_idx)
                } else {
                    LiftArgTemplate::NonQuotientFormal(formal_idx)
                }
            })
            .collect();

        let decl = emit_hoisted_lift_into_signature(
            self.signature,
            sym,
            machine.name.as_str(syntax),
            &lift_params,
            &quotient_formals,
            &non_quotient_formals,
            &arg_templates,
            op_const,
            respects_decl,
            ret_ty,
            &ret_level,
            ret_set_proof,
            ret_quotient.as_ref(),
        );
        self.functions.push((sym, decl));
        Ok(Some(decl))
    }

    #[allow(clippy::too_many_arguments)]
    fn validate_respects_contract(
        &self,
        op_sym: u32,
        op_machine: &Machine,
        resp_machine: &Machine,
        lift_params: &[LiftParamSpec],
        quotient_formals: &[usize],
        non_quotient_formals: &[usize],
        arg_to_formal: &[usize],
        ret_quotient: Option<&QuotientInfo>,
    ) -> Checked<()> {
        let syntax = self.context.syntax;
        let Some(resp_state) = entry(syntax, resp_machine) else {
            return Err(self.fail("Quotient::lift congruence theorem has invalid state"));
        };
        let Some(resp_facts) = proof_facts(syntax, resp_machine, resp_state) else {
            return Err(self.fail("Quotient::lift congruence theorem has invalid contract"));
        };
        let k = quotient_formals.len();
        let u = non_quotient_formals.len();
        let resp_param_handles = syntax.items.state_parameters(resp_state.parameters);
        let base_param_count = 2 * k + u;
        let ret_is_boxed = ret_quotient.is_some_and(|ret_q| {
            let rel_decl = match self
                .signature
                .entries
                .get(ret_q.decl as usize)
                .map(|e| &e.kind)
            {
                Some(SignatureEntryKind::Quotient { relation, .. }) => Some(*relation),
                _ => None,
            };
            rel_decl
                .and_then(|d| self.signature.declarations.get(d as usize))
                .and_then(|d| d.body)
                .is_some_and(|outer| {
                    matches!(
                        self.signature.arena.get(outer),
                        Term::Lambda { body: inner, .. }
                            if matches!(
                                self.signature.arena.get(inner),
                                Term::Lambda { body, .. }
                                    if matches!(self.signature.arena.get(body), Term::Box { .. })
                            )
                    )
                })
        });
        if resp_param_handles.len() < base_param_count
            || (resp_param_handles.len() > base_param_count && !ret_is_boxed)
        {
            return Err(self.fail(
                "Quotient::lift congruence theorem formal count does not match the lifted operation",
            ));
        }
        let resp_param_names: Vec<&str> = resp_param_handles
            .iter()
            .map(|&h| syntax.items.state_parameter(h).name.as_str(syntax))
            .collect();

        let unwrap_box_squash_expr = |mut expr: ExpressionHandle| -> ExpressionHandle {
            fn unwrap_type_ref(
                context: &SideTableContext<'_>,
                type_ref: TypeReferenceHandle,
            ) -> Option<ExpressionHandle> {
                let syntax = context.syntax;
                match syntax.type_references.type_reference(type_ref) {
                    TypeReferenceNode::ConstExpression(inner) => Some(*inner),
                    TypeReferenceNode::StaticSelection(sel) => {
                        let is_wrap = super::super::access::library_member(
                            context,
                            &sel.path,
                            &["language", "core", "proof", "foundation"],
                            "Box",
                        ) || super::super::access::library_member(
                            context,
                            &sel.path,
                            &["language", "core", "proof", "foundation"],
                            "Squash",
                        );
                        if !is_wrap {
                            return None;
                        }
                        let [arg] = sel.application.as_ref()?.arguments.as_ref() else {
                            return None;
                        };
                        unwrap_static_arg(context, arg)
                    }
                    TypeReferenceNode::Generic {
                        base_name,
                        arguments,
                        lifetime_arguments,
                    } if lifetime_arguments.is_empty() => {
                        let is_wrap = super::super::access::library_member(
                            context,
                            std::slice::from_ref(base_name),
                            &["language", "core", "proof", "foundation"],
                            "Box",
                        ) || super::super::access::library_member(
                            context,
                            std::slice::from_ref(base_name),
                            &["language", "core", "proof", "foundation"],
                            "Squash",
                        );
                        if !is_wrap {
                            return None;
                        }
                        let [arg_ref] = syntax.type_references.type_reference_handles(*arguments)
                        else {
                            return None;
                        };
                        unwrap_type_ref(context, *arg_ref)
                    }
                    _ => None,
                }
            }
            fn unwrap_static_arg(
                context: &SideTableContext<'_>,
                arg: &syntax_trees::expression::StaticMachineArgument,
            ) -> Option<ExpressionHandle> {
                if arg.type_reference.is_valid() {
                    return unwrap_type_ref(context, arg.type_reference);
                }
                let app = arg.application.as_ref()?;
                let is_wrap = super::super::access::library_member(
                    context,
                    &arg.path,
                    &["language", "core", "proof", "foundation"],
                    "Box",
                ) || super::super::access::library_member(
                    context,
                    &arg.path,
                    &["language", "core", "proof", "foundation"],
                    "Squash",
                );
                if !is_wrap {
                    return None;
                }
                let [inner_arg] = app.arguments.as_ref() else {
                    return None;
                };
                unwrap_static_arg(context, inner_arg)
            }
            for _ in 0..4 {
                if let ExpressionNode::Name {
                    members,
                    application: Some(app),
                } = syntax.expressions.expression(expr)
                {
                    let path = syntax.expressions.identifier_path_members(*members);
                    let is_wrap = super::super::access::library_member(
                        self.context,
                        path,
                        &["language", "core", "proof", "foundation"],
                        "Box",
                    ) || super::super::access::library_member(
                        self.context,
                        path,
                        &["language", "core", "proof", "foundation"],
                        "Squash",
                    );
                    if is_wrap
                        && let [arg] = app.arguments.as_ref()
                        && let Some(inner) = unwrap_static_arg(self.context, arg)
                    {
                        expr = inner;
                        continue;
                    }
                }
                break;
            }
            expr
        };

        // Collect declared carrier invariants (`data Carrier requires ...`) so
        // standing carrier predicates like `Positive` / `Regularity` on `Regular`
        // are recognized while arbitrary extra premises are rejected.
        let mut carrier_invariant_syms: Vec<u32> = Vec::new();
        for &qf in quotient_formals {
            let q_decl = lift_params[qf]
                .quotient
                .as_ref()
                .expect("quotient formal")
                .decl;
            let Some(SignatureEntryKind::Quotient { declaration, .. }) =
                self.signature.entries.get(q_decl as usize).map(|e| &e.kind)
            else {
                continue;
            };
            if let Some(carrier_sym) =
                quotient_carrier_symbol(self.context, declaration.arena_index())
                && let Some(item_h) = self.context.item_for_symbol(carrier_sym)
                && let Item::Data(data_def) = syntax.items.item(item_h)
            {
                for fact in syntax.items.proof_facts(data_def.requires_facts) {
                    let ProofFact::Expression(fact_expr) = *fact else {
                        continue;
                    };
                    let fact_expr = unwrap_box_squash_expr(fact_expr);
                    if let Some(call) = syntax.expressions.call_if_present(fact_expr)
                        && let Some(sym) = call_target_machine_symbol(self.context, fact_expr, call)
                        && !carrier_invariant_syms.contains(&sym)
                    {
                        carrier_invariant_syms.push(sym);
                    }
                }
            }
        }

        // Split `resp_facts` into `requires` and exact `ensures`.
        let mut requires_exprs = Vec::new();
        let mut ensures_exprs = Vec::new();
        for (kind, expr) in resp_facts {
            match kind {
                CapabilityContractKind::Requires => requires_exprs.push(expr),
                CapabilityContractKind::Ensures => ensures_exprs.push(expr),
                _ => {
                    return Err(self.fail(
                        "Quotient::lift congruence theorem has unsupported contract clause",
                    ));
                }
            }
        }
        let [ensures_expr] = ensures_exprs.as_slice() else {
            return Err(self.fail(
                "Quotient::lift congruence theorem must declare exactly one ensures clause",
            ));
        };

        // Helper: find all mathematical definition symbols equivalent to a quotient's
        // selected relation (including transparent aliases and unwrapped Box<Squash<P>>),
        // plus any unfolded `Identity(lhs, rhs)` body `(p0, p1, lhs, rhs)`.
        let accepted_relation_forms = |q_info: &QuotientInfo| -> (
            Vec<u32>,
            Option<(String, String, ExpressionHandle, ExpressionHandle)>,
        ) {
            let mut rel_syms = Vec::new();
            let mut unwrapped_id_body: Option<(
                String,
                String,
                ExpressionHandle,
                ExpressionHandle,
            )> = None;
            let Some(SignatureEntryKind::Quotient {
                declaration,
                relation,
                ..
            }) = self
                .signature
                .entries
                .get(q_info.decl as usize)
                .map(|e| &e.kind)
            else {
                return (rel_syms, unwrapped_id_body);
            };
            let _ = relation;
            let mut queue = Vec::new();
            if let Some(rel_sym) = self
                .context
                .resolved
                .quotient_relation(declaration.arena_index())
            {
                queue.push(rel_sym.raw());
            }
            while let Some(sym) = queue.pop() {
                if rel_syms.contains(&sym) {
                    continue;
                }
                rel_syms.push(sym);
                let Some((_, math_h)) = self
                    .context
                    .resolved
                    .mathematical_definitions
                    .iter()
                    .find(|(s, _)| s.raw() == sym)
                else {
                    continue;
                };
                let def = syntax.root_mathematical_definition(*math_h);
                if let MathematicalDefinitionBody::Definition(expr) = def.body {
                    let expr = unwrap_box_squash_expr(expr);
                    if let Some(call) = syntax.expressions.call_if_present(expr) {
                        if super::super::contracts::is_identity(self.context, expr, call) {
                            let params = syntax.items.mathematical_parameters(def.parameters);
                            if params.len() == 2
                                && let [l_arg, r_arg] =
                                    syntax.expressions.expression_handles(call.arguments)
                            {
                                let p0 = syntax
                                    .items
                                    .mathematical_parameter(params[0])
                                    .name
                                    .as_str(syntax)
                                    .to_owned();
                                let p1 = syntax
                                    .items
                                    .mathematical_parameter(params[1])
                                    .name
                                    .as_str(syntax)
                                    .to_owned();
                                unwrapped_id_body = Some((p0, p1, *l_arg, *r_arg));
                            }
                        } else if let Some(inner_sym) =
                            call_target_machine_symbol(self.context, expr, call)
                        {
                            queue.push(inner_sym);
                        }
                    }
                }
            }
            (rel_syms, unwrapped_id_body)
        };

        fn expr_matches_substituted<F0, F1>(
            context: &SideTableContext<'_>,
            template: ExpressionHandle,
            actual: ExpressionHandle,
            p0: &str,
            match_p0: &F0,
            p1: &str,
            match_p1: &F1,
        ) -> bool
        where
            F0: Fn(ExpressionHandle) -> bool,
            F1: Fn(ExpressionHandle) -> bool,
        {
            let syntax = context.syntax;
            if simple_ident(syntax, template) == Some(p0) {
                return match_p0(actual);
            }
            if simple_ident(syntax, template) == Some(p1) {
                return match_p1(actual);
            }
            match (
                syntax.expressions.expression(template),
                syntax.expressions.expression(actual),
            ) {
                (ExpressionNode::Member(tm), ExpressionNode::Member(am)) => {
                    let tm = syntax.expressions.member(*tm);
                    let am = syntax.expressions.member(*am);
                    tm.member.as_str(syntax) == am.member.as_str(syntax)
                        && expr_matches_substituted(
                            context,
                            tm.receiver,
                            am.receiver,
                            p0,
                            match_p0,
                            p1,
                            match_p1,
                        )
                }
                (ExpressionNode::Call(tc), ExpressionNode::Call(ac)) => {
                    let t_sym = call_target_machine_symbol(context, template, tc);
                    let a_sym = call_target_machine_symbol(context, actual, ac);
                    if t_sym.is_none() || t_sym != a_sym {
                        return false;
                    }
                    let t_args = syntax.expressions.expression_handles(tc.arguments);
                    let a_args = syntax.expressions.expression_handles(ac.arguments);
                    t_args.len() == a_args.len()
                        && t_args.iter().zip(a_args.iter()).all(|(&ta, &aa)| {
                            expr_matches_substituted(context, ta, aa, p0, match_p0, p1, match_p1)
                        })
                }
                (ExpressionNode::Name { .. }, ExpressionNode::Name { .. }) => {
                    let t_sym = context
                        .resolved
                        .expression_symbol(context.dense_index, template);
                    let a_sym = context
                        .resolved
                        .expression_symbol(context.dense_index, actual);
                    t_sym.is_some() && t_sym == a_sym
                }
                (ExpressionNode::Integer(tl), ExpressionNode::Integer(al)) => {
                    tl.value_u64().is_some() && tl.value_u64() == al.value_u64()
                }
                _ => false,
            }
        }

        // Check each quotient formal `j` has its required relation premise and
        // reject any finer relation or unrecognized extra premise.
        let mut matched_quotient_premises = vec![false; k];
        let op_has_requires = entry(syntax, op_machine)
            .and_then(|st| proof_facts(syntax, op_machine, st))
            .is_some_and(|facts| {
                facts
                    .iter()
                    .any(|(kind, _)| *kind == CapabilityContractKind::Requires)
            });

        for &req_expr in &requires_exprs {
            let mut matched = false;
            for (j, &qf) in quotient_formals.iter().enumerate() {
                if matched_quotient_premises[j] {
                    continue;
                }
                let q_info = lift_params[qf].quotient.as_ref().expect("quotient formal");
                let (accepted_rels, id_body) = accepted_relation_forms(q_info);
                let left_name = resp_param_names[2 * j];
                let right_name = resp_param_names[2 * j + 1];
                if let Some(call) = syntax.expressions.call_if_present(req_expr) {
                    if super::super::contracts::is_identity(self.context, req_expr, call) {
                        // Only accept Identity if it literally matches the unfolded Identity body
                        // of the quotient's selected relation with `(p0 -> left_name, p1 -> right_name)`,
                        // NEVER bare `Identity::<Carrier>(a1, a2)` for a coarser relation.
                        if let Some((ref p0, ref p1, body_l, body_r)) = id_body
                            && let [l_arg, r_arg] =
                                syntax.expressions.expression_handles(call.arguments)
                            && expr_matches_substituted(
                                self.context,
                                body_l,
                                *l_arg,
                                p0,
                                &|e| simple_ident(syntax, e) == Some(left_name),
                                p1,
                                &|e| simple_ident(syntax, e) == Some(right_name),
                            )
                            && expr_matches_substituted(
                                self.context,
                                body_r,
                                *r_arg,
                                p0,
                                &|e| simple_ident(syntax, e) == Some(left_name),
                                p1,
                                &|e| simple_ident(syntax, e) == Some(right_name),
                            )
                        {
                            matched_quotient_premises[j] = true;
                            matched = true;
                            break;
                        }
                    } else if let Some(callee_sym) =
                        call_target_machine_symbol(self.context, req_expr, call)
                        && accepted_rels.contains(&callee_sym)
                        && let [l_arg, r_arg] =
                            syntax.expressions.expression_handles(call.arguments)
                        && simple_ident(syntax, *l_arg) == Some(left_name)
                        && simple_ident(syntax, *r_arg) == Some(right_name)
                    {
                        matched_quotient_premises[j] = true;
                        matched = true;
                        break;
                    }
                }
            }
            if matched {
                continue;
            }
            // Allow declared carrier standing invariants (e.g. `Positive`/`Regularity` on `Regular`).
            if let Some(call) = syntax.expressions.call_if_present(req_expr)
                && let Some(callee_sym) = call_target_machine_symbol(self.context, req_expr, call)
                && carrier_invariant_syms.contains(&callee_sym)
            {
                continue;
            }
            if op_has_requires {
                continue;
            }
            return Err(self.fail(
                "Quotient::lift congruence theorem has an extra or mismatched relation premise",
            ));
        }
        if matched_quotient_premises.iter().any(|&ok| !ok) {
            return Err(self.fail(
                "Quotient::lift congruence theorem does not match the quotient's selected relation",
            ));
        }

        // Verify `ensures_expr` calls `op_sym` on both sides with the EXACT mapped
        // `(left_names, right_names)` from `arg_to_formal` (rejecting wrong operation
        // or wrong argument mapping).
        let expected_left_names: Vec<&str> = arg_to_formal
            .iter()
            .map(|&formal_idx| {
                if let Some(j) = quotient_formals.iter().position(|&qf| qf == formal_idx) {
                    resp_param_names[2 * j]
                } else {
                    let nj = non_quotient_formals
                        .iter()
                        .position(|&nf| nf == formal_idx)
                        .expect("non-quotient formal");
                    resp_param_names[2 * k + nj]
                }
            })
            .collect();
        let expected_right_names: Vec<&str> = arg_to_formal
            .iter()
            .map(|&formal_idx| {
                if let Some(j) = quotient_formals.iter().position(|&qf| qf == formal_idx) {
                    resp_param_names[2 * j + 1]
                } else {
                    let nj = non_quotient_formals
                        .iter()
                        .position(|&nf| nf == formal_idx)
                        .expect("non-quotient formal");
                    resp_param_names[2 * k + nj]
                }
            })
            .collect();

        let matches_op_call = |expr: ExpressionHandle, expected_args: &[&str]| -> bool {
            let Some(call) = syntax.expressions.call_if_present(expr) else {
                return false;
            };
            if call_target_machine_symbol(self.context, expr, call) != Some(op_sym) {
                return false;
            }
            let args = syntax.expressions.expression_handles(call.arguments);
            args.len() == expected_args.len()
                && args
                    .iter()
                    .zip(expected_args.iter())
                    .all(|(&arg_h, &exp)| simple_ident(syntax, arg_h) == Some(exp))
        };

        let contains_op_calls = |expr: ExpressionHandle| -> bool {
            // Direct `rel(op(lefts), op(rights))` or `Identity(op(lefts), op(rights))`
            // or `op(lefts) == op(rights)`.
            if let ExpressionNode::Binary(bin) = syntax.expressions.expression(expr)
                && bin.operator == BinaryOperator::Equal
            {
                return ret_quotient.is_none()
                    && matches_op_call(bin.left, &expected_left_names)
                    && matches_op_call(bin.right, &expected_right_names);
            }
            let Some(call) = syntax.expressions.call_if_present(expr) else {
                return false;
            };
            if super::super::contracts::is_identity(self.context, expr, call) {
                let [l_arg, r_arg] = syntax.expressions.expression_handles(call.arguments) else {
                    return false;
                };
                if ret_quotient.is_none() {
                    return matches_op_call(*l_arg, &expected_left_names)
                        && matches_op_call(*r_arg, &expected_right_names);
                }
                // For boxed/unwrapped relations:
                // (a) exact unfolded Identity body of `ret_q`'s selected relation
                if let Some(ret_q) = ret_quotient {
                    let (_, id_body) = accepted_relation_forms(ret_q);
                    if let Some((ref p0, ref p1, body_l, body_r)) = id_body
                        && expr_matches_substituted(
                            self.context,
                            body_l,
                            *l_arg,
                            p0,
                            &|e| matches_op_call(e, &expected_left_names),
                            p1,
                            &|e| matches_op_call(e, &expected_right_names),
                        )
                        && expr_matches_substituted(
                            self.context,
                            body_r,
                            *r_arg,
                            p0,
                            &|e| matches_op_call(e, &expected_left_names),
                            p1,
                            &|e| matches_op_call(e, &expected_right_names),
                        )
                    {
                        return true;
                    }
                }
                // (b) pointwise distance `Identity(distance(op(lefts), op(rights), ...), Zero)`
                if ret_is_boxed && let Some(inner_call) = syntax.expressions.call_if_present(*l_arg)
                {
                    let inner_args = syntax.expressions.expression_handles(inner_call.arguments);
                    if inner_args.len() >= 2
                        && matches_op_call(inner_args[0], &expected_left_names)
                        && matches_op_call(inner_args[1], &expected_right_names)
                    {
                        return true;
                    }
                }
                return false;
            }
            if let Some(ret_q) = ret_quotient {
                let (accepted_rels, _) = accepted_relation_forms(ret_q);
                if let Some(callee_sym) = call_target_machine_symbol(self.context, expr, call)
                    && accepted_rels.contains(&callee_sym)
                    && let [l_arg, r_arg] = syntax.expressions.expression_handles(call.arguments)
                {
                    return matches_op_call(*l_arg, &expected_left_names)
                        && matches_op_call(*r_arg, &expected_right_names);
                }
            }
            false
        };

        if !contains_op_calls(*ensures_expr) {
            return Err(self.fail(
                "Quotient::lift congruence theorem conclusion does not match the lifted operation and argument mapping",
            ));
        }
        Ok(())
    }
}

/// Emits hoisted per-level lift declarations `level_decls[k..=0]`, opaque
/// respect proofs `respect_decls[k-1..=0]`, and the final transparent lifted
/// function declaration for `owner_sym` in `signature`, returning its entry index.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_hoisted_lift_into_signature(
    signature: &mut MathematicalSignature,
    owner_sym: u32,
    base_name: &str,
    lift_params: &[LiftParamSpec],
    quotient_formals: &[usize],
    non_quotient_formals: &[usize],
    arg_templates: &[LiftArgTemplate],
    op_const: TermHandle,
    respects_decl: u32,
    ret_ty: TermHandle,
    ret_level: &Level,
    ret_set_proof: TermHandle,
    ret_quotient: Option<&QuotientInfo>,
) -> u32 {
    let level_0_decl = emit_hoisted_lift_levels(
        signature,
        lift_params,
        quotient_formals,
        non_quotient_formals,
        arg_templates,
        op_const,
        respects_decl,
        ret_ty,
        ret_level,
        ret_set_proof,
        ret_quotient,
        base_name,
    );
    let m = lift_params.len();
    let mut level_0_args = Vec::with_capacity(m);
    for &nf in non_quotient_formals {
        level_0_args.push(signature.arena.insert(Term::Variable((m - 1 - nf) as u32)));
    }
    for &qf in quotient_formals {
        level_0_args.push(signature.arena.insert(Term::Variable((m - 1 - qf) as u32)));
    }
    let level_0_const = signature.arena.insert(Term::Constant {
        declaration: level_0_decl,
        levels: Vec::new(),
    });
    let mut full_body = signature
        .arena
        .apply_arguments(level_0_const, &level_0_args);
    let mut full_ty = ret_ty;
    for spec in lift_params.iter().rev() {
        full_body = signature.arena.insert(Term::Lambda {
            domain: spec.domain,
            body: full_body,
        });
        full_ty = signature.arena.insert(Term::Pi {
            domain: spec.domain,
            codomain: full_ty,
        });
    }

    let decl = signature.declarations.len() as u32;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Function {
            machine: SymbolHandle::from_parts(owner_sym, 1),
            cases: None,
        },
        name: Box::from(base_name),
    });
    signature
        .declarations
        .push(Declaration::definition(0, full_ty, full_body));
    decl
}

#[allow(clippy::too_many_arguments)]
fn emit_hoisted_lift_levels(
    signature: &mut MathematicalSignature,
    lift_params: &[LiftParamSpec],
    quotient_formals: &[usize],
    non_quotient_formals: &[usize],
    arg_templates: &[LiftArgTemplate],
    op_const: TermHandle,
    respects_decl: u32,
    ret_ty: TermHandle,
    ret_level: &Level,
    ret_set_proof: TermHandle,
    ret_quotient: Option<&QuotientInfo>,
    base_name: &str,
) -> u32 {
    let k = quotient_formals.len();
    let u = non_quotient_formals.len();
    let q_infos: Vec<QuotientInfo> = quotient_formals
        .iter()
        .map(|&qf| {
            lift_params[qf]
                .quotient
                .as_ref()
                .expect("quotient formal")
                .clone()
        })
        .collect();
    let non_q_domains: Vec<TermHandle> = non_quotient_formals
        .iter()
        .map(|&nf| lift_params[nf].domain)
        .collect();
    let mut level_decls = vec![0u32; k + 1];
    let mut respect_decls = vec![0u32; k];

    // 1. Base declaration `level_decls[k](a_0..a_{k-1}, w_0..w_{u-1}) : Ret`.
    {
        let total = k + u;
        let q_slots: Vec<usize> = (0..k).collect();
        let non_q_slots: Vec<usize> = (k..k + u).collect();
        let mut op_args = Vec::with_capacity(arg_templates.len());
        for template in arg_templates {
            op_args.push(template.eval_term(
                &mut signature.arena,
                total,
                quotient_formals,
                non_quotient_formals,
                &q_slots,
                &non_q_slots,
            ));
        }
        let applied = signature.arena.apply_arguments(op_const, &op_args);
        let mut body = match ret_quotient {
            Some(ret_q) => ret_q.family.project(&mut signature.arena, applied),
            None => applied,
        };
        let mut ty = ret_ty;
        let mut domains = Vec::with_capacity(total);
        for qi in &q_infos {
            domains.push(qi.family.carrier);
        }
        domains.extend_from_slice(&non_q_domains);
        for &domain in domains.iter().rev() {
            body = signature.arena.insert(Term::Lambda { domain, body });
            ty = signature.arena.insert(Term::Pi {
                domain,
                codomain: ty,
            });
        }
        let decl = signature.declarations.len() as u32;
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(0, 1),
                cases: None,
            },
            name: format!("{base_name}::lift_base").into_boxed_str(),
        });
        signature
            .declarations
            .push(Declaration::definition(0, ty, body));
        level_decls[k] = decl;
    }

    // 2. Step `d` from `k - 1` down to `0`: emit opaque `respect_decls[d]`
    //    and transparent `level_decls[d]`.
    for d in (0..k).rev() {
        let p_total = k + u + 2;
        let mut left_rep_slots: Vec<usize> = (0..d).collect();
        left_rep_slots.push(d + u);
        let mut right_rep_slots: Vec<usize> = (0..d).collect();
        right_rep_slots.push(d + u + 1);
        let non_q_slots: Vec<usize> = (d..d + u).collect();
        let rel_slot = d + u + 2;
        let rem_q_slots: Vec<usize> = (d + u + 3..p_total).collect();

        let mut resp_body = prove_hoisted_respect_in_sig(
            signature,
            &q_infos,
            &level_decls,
            &respect_decls,
            quotient_formals,
            non_quotient_formals,
            arg_templates,
            op_const,
            respects_decl,
            ret_ty,
            ret_level,
            ret_set_proof,
            ret_quotient,
            d,
            d + 1,
            p_total,
            &left_rep_slots,
            &right_rep_slots,
            &non_q_slots,
            rel_slot,
            &rem_q_slots,
        );
        let lvl_next_const = signature.arena.insert(Term::Constant {
            declaration: level_decls[d + 1],
            levels: Vec::new(),
        });
        let lhs = apply_level_at_in_sig(
            signature,
            lvl_next_const,
            p_total,
            &left_rep_slots,
            &non_q_slots,
            &rem_q_slots,
        );
        let rhs = apply_level_at_in_sig(
            signature,
            lvl_next_const,
            p_total,
            &right_rep_slots,
            &non_q_slots,
            &rem_q_slots,
        );
        let mut resp_ty = signature.arena.insert(Term::Id {
            ty: ret_ty,
            left: lhs,
            right: rhs,
        });
        let mut resp_domains = Vec::with_capacity(p_total);
        for qi in &q_infos[..d] {
            resp_domains.push(qi.family.carrier);
        }
        resp_domains.extend_from_slice(&non_q_domains);
        resp_domains.push(q_infos[d].family.carrier);
        resp_domains.push(q_infos[d].family.carrier);
        let x_for_r = signature.arena.insert(Term::Variable(1));
        let y_for_r = signature.arena.insert(Term::Variable(0));
        let shifted_rel = shift(
            &mut signature.arena,
            q_infos[d].family.relation,
            0,
            (d + u + 2) as u32,
        );
        let rel_xy = signature
            .arena
            .apply_arguments(shifted_rel, &[x_for_r, y_for_r]);
        resp_domains.push(rel_xy);
        for qi in &q_infos[d + 1..] {
            resp_domains.push(signature.arena.insert(Term::Constant {
                declaration: qi.decl,
                levels: Vec::new(),
            }));
        }
        for &domain in resp_domains.iter().rev() {
            resp_body = signature.arena.insert(Term::Lambda {
                domain,
                body: resp_body,
            });
            resp_ty = signature.arena.insert(Term::Pi {
                domain,
                codomain: resp_ty,
            });
        }
        let resp_decl = signature.declarations.len() as u32;
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Proof {
                machine: SymbolHandle::from_parts(0, 1),
            },
            name: format!("{base_name}::lift_respect_{d}").into_boxed_str(),
        });
        signature
            .declarations
            .push(Declaration::definition(0, resp_ty, resp_body));
        respect_decls[d] = resp_decl;

        let l_total = k + u;
        let cur_reps: Vec<usize> = (0..d).collect();
        let cur_non_q: Vec<usize> = (d..d + u).collect();
        let cur_z_slot = d + u;
        let cur_rem_q: Vec<usize> = (d + u + 1..l_total).collect();

        let (fn_on_rep, resp_fn) = build_level_lift_pair_in_sig(
            signature,
            &q_infos[d],
            level_decls[d + 1],
            respect_decls[d],
            l_total,
            &cur_reps,
            &cur_non_q,
            &cur_rem_q,
        );
        let z_subject = signature
            .arena
            .insert(Term::Variable((l_total - 1 - cur_z_slot) as u32));
        let mut lvl_body = q_infos[d].family.law(
            &mut signature.arena,
            q_infos[d].family.scheme.lift,
            vec![ret_level.clone()],
            &[ret_ty, ret_set_proof, fn_on_rep, resp_fn, z_subject],
        );
        let mut lvl_ty = ret_ty;
        let mut lvl_domains = Vec::with_capacity(l_total);
        for qi in &q_infos[..d] {
            lvl_domains.push(qi.family.carrier);
        }
        lvl_domains.extend_from_slice(&non_q_domains);
        for qi in &q_infos[d..] {
            lvl_domains.push(signature.arena.insert(Term::Constant {
                declaration: qi.decl,
                levels: Vec::new(),
            }));
        }
        for &domain in lvl_domains.iter().rev() {
            lvl_body = signature.arena.insert(Term::Lambda {
                domain,
                body: lvl_body,
            });
            lvl_ty = signature.arena.insert(Term::Pi {
                domain,
                codomain: lvl_ty,
            });
        }
        let lvl_decl = signature.declarations.len() as u32;
        signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(0, 1),
                cases: None,
            },
            name: format!("{base_name}::lift_level_{d}").into_boxed_str(),
        });
        signature
            .declarations
            .push(Declaration::definition(0, lvl_ty, lvl_body));
        level_decls[d] = lvl_decl;
    }
    level_decls[0]
}

fn apply_level_at_in_sig(
    signature: &mut MathematicalSignature,
    level_const: TermHandle,
    depth: usize,
    rep_slots: &[usize],
    non_q_slots: &[usize],
    rem_q_slots: &[usize],
) -> TermHandle {
    let mut args = Vec::with_capacity(rep_slots.len() + non_q_slots.len() + rem_q_slots.len());
    for &slot in rep_slots {
        args.push(
            signature
                .arena
                .insert(Term::Variable((depth - 1 - slot) as u32)),
        );
    }
    for &slot in non_q_slots {
        args.push(
            signature
                .arena
                .insert(Term::Variable((depth - 1 - slot) as u32)),
        );
    }
    for &slot in rem_q_slots {
        args.push(
            signature
                .arena
                .insert(Term::Variable((depth - 1 - slot) as u32)),
        );
    }
    signature.arena.apply_arguments(level_const, &args)
}

#[allow(clippy::too_many_arguments)]
fn build_level_lift_pair_in_sig(
    signature: &mut MathematicalSignature,
    q_info: &QuotientInfo,
    level_next_decl: u32,
    respect_j_decl: u32,
    depth: usize,
    rep_slots: &[usize],
    non_q_slots: &[usize],
    rem_tail_slots: &[usize],
) -> (TermHandle, TermHandle) {
    let next_const = signature.arena.insert(Term::Constant {
        declaration: level_next_decl,
        levels: Vec::new(),
    });
    let resp_const = signature.arena.insert(Term::Constant {
        declaration: respect_j_decl,
        levels: Vec::new(),
    });

    let fn_depth = depth + 1;
    let mut fn_reps = rep_slots.to_vec();
    fn_reps.push(depth);
    let fn_body = apply_level_at_in_sig(
        signature,
        next_const,
        fn_depth,
        &fn_reps,
        non_q_slots,
        rem_tail_slots,
    );
    let fn_on_rep = signature.arena.insert(Term::Lambda {
        domain: q_info.family.carrier,
        body: fn_body,
    });

    let r_depth = depth + 3;
    let mut r_args =
        Vec::with_capacity(rep_slots.len() + non_q_slots.len() + 3 + rem_tail_slots.len());
    for &slot in rep_slots {
        r_args.push(
            signature
                .arena
                .insert(Term::Variable((r_depth - 1 - slot) as u32)),
        );
    }
    for &slot in non_q_slots {
        r_args.push(
            signature
                .arena
                .insert(Term::Variable((r_depth - 1 - slot) as u32)),
        );
    }
    r_args.push(signature.arena.insert(Term::Variable(2)));
    r_args.push(signature.arena.insert(Term::Variable(1)));
    r_args.push(signature.arena.insert(Term::Variable(0)));
    for &slot in rem_tail_slots {
        r_args.push(
            signature
                .arena
                .insert(Term::Variable((r_depth - 1 - slot) as u32)),
        );
    }
    let r_body = signature.arena.apply_arguments(resp_const, &r_args);
    let x_for_r = signature.arena.insert(Term::Variable(1));
    let y_for_r = signature.arena.insert(Term::Variable(0));
    let shifted_rel = shift(
        &mut signature.arena,
        q_info.family.relation,
        0,
        (depth + 2) as u32,
    );
    let rel_xy = signature
        .arena
        .apply_arguments(shifted_rel, &[x_for_r, y_for_r]);
    let r_lam_r = signature.arena.insert(Term::Lambda {
        domain: rel_xy,
        body: r_body,
    });
    let r_lam_y = signature.arena.insert(Term::Lambda {
        domain: q_info.family.carrier,
        body: r_lam_r,
    });
    let resp_fn = signature.arena.insert(Term::Lambda {
        domain: q_info.family.carrier,
        body: r_lam_y,
    });
    (fn_on_rep, resp_fn)
}

#[allow(clippy::too_many_arguments)]
fn prove_hoisted_respect_in_sig(
    signature: &mut MathematicalSignature,
    q_infos: &[QuotientInfo],
    level_decls: &[u32],
    respect_decls: &[u32],
    quotient_formals: &[usize],
    non_quotient_formals: &[usize],
    arg_templates: &[LiftArgTemplate],
    op_const: TermHandle,
    respects_decl: u32,
    ret_ty: TermHandle,
    ret_level: &Level,
    ret_set_proof: TermHandle,
    ret_quotient: Option<&QuotientInfo>,
    diff_level: usize,
    peel_level: usize,
    depth: usize,
    left_rep_slots: &[usize],
    right_rep_slots: &[usize],
    non_q_slots: &[usize],
    rel_slot: usize,
    rem_q_slots: &[usize],
) -> TermHandle {
    let k = q_infos.len();
    if peel_level == k {
        let mut resp_args = Vec::with_capacity(3 * k + non_q_slots.len());
        for j in 0..k {
            resp_args.push(
                signature
                    .arena
                    .insert(Term::Variable((depth - 1 - left_rep_slots[j]) as u32)),
            );
            resp_args.push(
                signature
                    .arena
                    .insert(Term::Variable((depth - 1 - right_rep_slots[j]) as u32)),
            );
        }
        for &slot in non_q_slots {
            resp_args.push(
                signature
                    .arena
                    .insert(Term::Variable((depth - 1 - slot) as u32)),
            );
        }
        for j in 0..k {
            if j == diff_level {
                resp_args.push(
                    signature
                        .arena
                        .insert(Term::Variable((depth - 1 - rel_slot) as u32)),
                );
            } else {
                let refl = signature.arena.insert(Term::Constant {
                    declaration: q_infos[j].reflexive_decl,
                    levels: Vec::new(),
                });
                let rep_var = signature
                    .arena
                    .insert(Term::Variable((depth - 1 - left_rep_slots[j]) as u32));
                resp_args.push(signature.arena.apply_arguments(refl, &[rep_var]));
            }
        }
        let resp_const = signature.arena.insert(Term::Constant {
            declaration: respects_decl,
            levels: Vec::new(),
        });
        let resp_app = signature.arena.apply_arguments(resp_const, &resp_args);
        return match ret_quotient {
            Some(ret_q) => {
                let mut op_l_args = Vec::with_capacity(arg_templates.len());
                let mut op_r_args = Vec::with_capacity(arg_templates.len());
                for template in arg_templates {
                    op_l_args.push(template.eval_term(
                        &mut signature.arena,
                        depth,
                        quotient_formals,
                        non_quotient_formals,
                        left_rep_slots,
                        non_q_slots,
                    ));
                    op_r_args.push(template.eval_term(
                        &mut signature.arena,
                        depth,
                        quotient_formals,
                        non_quotient_formals,
                        right_rep_slots,
                        non_q_slots,
                    ));
                }
                let op_l = signature.arena.apply_arguments(op_const, &op_l_args);
                let op_r = signature.arena.apply_arguments(op_const, &op_r_args);
                ret_q
                    .family
                    .sound(&mut signature.arena, op_l, op_r, resp_app)
            }
            None => resp_app,
        };
    }

    let j = peel_level;
    let qj = &q_infos[j];
    let z_slot = rem_q_slots[0];
    let rem_tail = &rem_q_slots[1..];
    let lvl_j_const = signature.arena.insert(Term::Constant {
        declaration: level_decls[j],
        levels: Vec::new(),
    });
    let lvl_next_const = signature.arena.insert(Term::Constant {
        declaration: level_decls[j + 1],
        levels: Vec::new(),
    });
    let qj_ty = signature.arena.insert(Term::Constant {
        declaration: qj.decl,
        levels: Vec::new(),
    });

    let m_depth = depth + 1;
    let mut m_rem_q = Vec::with_capacity(rem_q_slots.len());
    m_rem_q.push(depth);
    m_rem_q.extend_from_slice(rem_tail);
    let m_left = apply_level_at_in_sig(
        signature,
        lvl_j_const,
        m_depth,
        left_rep_slots,
        non_q_slots,
        &m_rem_q,
    );
    let m_right = apply_level_at_in_sig(
        signature,
        lvl_j_const,
        m_depth,
        right_rep_slots,
        non_q_slots,
        &m_rem_q,
    );
    let motive_body = signature.arena.insert(Term::Id {
        ty: ret_ty,
        left: m_left,
        right: m_right,
    });
    let motive = signature.arena.insert(Term::Lambda {
        domain: qj_ty,
        body: motive_body,
    });

    let is_mere_m = signature
        .arena
        .apply_arguments(ret_set_proof, &[m_left, m_right]);
    let sets_body = qj.family.identity_law(
        &mut signature.arena,
        qj.family.scheme.prop_is_set,
        ret_level.clone(),
        &[motive_body, is_mere_m],
    );
    let sets = signature.arena.insert(Term::Lambda {
        domain: qj_ty,
        body: sets_body,
    });

    let s_depth = depth + 1;
    let mut next_left_reps = left_rep_slots.to_vec();
    next_left_reps.push(depth);
    let mut next_right_reps = right_rep_slots.to_vec();
    next_right_reps.push(depth);
    let inner = prove_hoisted_respect_in_sig(
        signature,
        q_infos,
        level_decls,
        respect_decls,
        quotient_formals,
        non_quotient_formals,
        arg_templates,
        op_const,
        respects_decl,
        ret_ty,
        ret_level,
        ret_set_proof,
        ret_quotient,
        diff_level,
        j + 1,
        s_depth,
        &next_left_reps,
        &next_right_reps,
        non_q_slots,
        rel_slot,
        rem_tail,
    );
    let (f_left, r_left) = build_level_lift_pair_in_sig(
        signature,
        qj,
        level_decls[j + 1],
        respect_decls[j],
        s_depth,
        left_rep_slots,
        non_q_slots,
        rem_tail,
    );
    let (f_right, r_right) = build_level_lift_pair_in_sig(
        signature,
        qj,
        level_decls[j + 1],
        respect_decls[j],
        s_depth,
        right_rep_slots,
        non_q_slots,
        rem_tail,
    );
    let s_var = signature.arena.insert(Term::Variable(0));
    let proj_s = qj.family.project(&mut signature.arena, s_var);
    let mut lvl_l_proj_args =
        Vec::with_capacity(left_rep_slots.len() + non_q_slots.len() + rem_q_slots.len());
    for &slot in left_rep_slots {
        lvl_l_proj_args.push(
            signature
                .arena
                .insert(Term::Variable((s_depth - 1 - slot) as u32)),
        );
    }
    for &slot in non_q_slots {
        lvl_l_proj_args.push(
            signature
                .arena
                .insert(Term::Variable((s_depth - 1 - slot) as u32)),
        );
    }
    lvl_l_proj_args.push(proj_s);
    for &slot in rem_tail {
        lvl_l_proj_args.push(
            signature
                .arena
                .insert(Term::Variable((s_depth - 1 - slot) as u32)),
        );
    }
    let lvl_l_proj_s = signature
        .arena
        .apply_arguments(lvl_j_const, &lvl_l_proj_args);
    let mut lvl_r_proj_args =
        Vec::with_capacity(right_rep_slots.len() + non_q_slots.len() + rem_q_slots.len());
    for &slot in right_rep_slots {
        lvl_r_proj_args.push(
            signature
                .arena
                .insert(Term::Variable((s_depth - 1 - slot) as u32)),
        );
    }
    for &slot in non_q_slots {
        lvl_r_proj_args.push(
            signature
                .arena
                .insert(Term::Variable((s_depth - 1 - slot) as u32)),
        );
    }
    lvl_r_proj_args.push(proj_s);
    for &slot in rem_tail {
        lvl_r_proj_args.push(
            signature
                .arena
                .insert(Term::Variable((s_depth - 1 - slot) as u32)),
        );
    }
    let lvl_r_proj_s = signature
        .arena
        .apply_arguments(lvl_j_const, &lvl_r_proj_args);
    let next_l_s = apply_level_at_in_sig(
        signature,
        lvl_next_const,
        s_depth,
        &next_left_reps,
        non_q_slots,
        rem_tail,
    );
    let next_r_s = apply_level_at_in_sig(
        signature,
        lvl_next_const,
        s_depth,
        &next_right_reps,
        non_q_slots,
        rem_tail,
    );
    let beta_l = qj.family.law(
        &mut signature.arena,
        qj.family.scheme.lift_beta,
        vec![ret_level.clone()],
        &[ret_ty, ret_set_proof, f_left, r_left, s_var],
    );
    let beta_r = qj.family.law(
        &mut signature.arena,
        qj.family.scheme.lift_beta,
        vec![ret_level.clone()],
        &[ret_ty, ret_set_proof, f_right, r_right, s_var],
    );
    let sym_r = qj.family.identity_law(
        &mut signature.arena,
        qj.family.scheme.id_sym,
        ret_level.clone(),
        &[ret_ty, lvl_r_proj_s, next_r_s, beta_r],
    );
    let mid_to_r = qj.family.identity_law(
        &mut signature.arena,
        qj.family.scheme.id_trans,
        ret_level.clone(),
        &[ret_ty, next_l_s, next_r_s, lvl_r_proj_s, inner, sym_r],
    );
    let on_rep_body = qj.family.identity_law(
        &mut signature.arena,
        qj.family.scheme.id_trans,
        ret_level.clone(),
        &[
            ret_ty,
            lvl_l_proj_s,
            next_l_s,
            lvl_r_proj_s,
            beta_l,
            mid_to_r,
        ],
    );
    let on_rep = signature.arena.insert(Term::Lambda {
        domain: qj.family.carrier,
        body: on_rep_body,
    });

    let c_depth = depth + 3;
    let u_var = signature.arena.insert(Term::Variable(2));
    let v_var = signature.arena.insert(Term::Variable(1));
    let rv_var = signature.arena.insert(Term::Variable(0));
    let proj_v = qj.family.project(&mut signature.arena, v_var);
    let motive_3 = shift(&mut signature.arena, motive, 0, 3);
    let on_rep_3 = shift(&mut signature.arena, on_rep, 0, 3);
    let mut lvl_l_pv_args =
        Vec::with_capacity(left_rep_slots.len() + non_q_slots.len() + rem_q_slots.len());
    for &slot in left_rep_slots {
        lvl_l_pv_args.push(
            signature
                .arena
                .insert(Term::Variable((c_depth - 1 - slot) as u32)),
        );
    }
    for &slot in non_q_slots {
        lvl_l_pv_args.push(
            signature
                .arena
                .insert(Term::Variable((c_depth - 1 - slot) as u32)),
        );
    }
    lvl_l_pv_args.push(proj_v);
    for &slot in rem_tail {
        lvl_l_pv_args.push(
            signature
                .arena
                .insert(Term::Variable((c_depth - 1 - slot) as u32)),
        );
    }
    let lvl_l_pv = signature.arena.apply_arguments(lvl_j_const, &lvl_l_pv_args);
    let mut lvl_r_pv_args =
        Vec::with_capacity(right_rep_slots.len() + non_q_slots.len() + rem_q_slots.len());
    for &slot in right_rep_slots {
        lvl_r_pv_args.push(
            signature
                .arena
                .insert(Term::Variable((c_depth - 1 - slot) as u32)),
        );
    }
    for &slot in non_q_slots {
        lvl_r_pv_args.push(
            signature
                .arena
                .insert(Term::Variable((c_depth - 1 - slot) as u32)),
        );
    }
    lvl_r_pv_args.push(proj_v);
    for &slot in rem_tail {
        lvl_r_pv_args.push(
            signature
                .arena
                .insert(Term::Variable((c_depth - 1 - slot) as u32)),
        );
    }
    let lvl_r_pv = signature.arena.apply_arguments(lvl_j_const, &lvl_r_pv_args);
    let d_u = signature.arena.apply_arguments(on_rep_3, &[u_var]);
    let d_v = signature.arena.apply_arguments(on_rep_3, &[v_var]);
    let transported = qj.family.law(
        &mut signature.arena,
        qj.family.scheme.transport,
        vec![ret_level.clone()],
        &[motive_3, u_var, v_var, rv_var, d_u],
    );
    let coh_body = signature
        .arena
        .apply_arguments(ret_set_proof, &[lvl_l_pv, lvl_r_pv, transported, d_v]);
    let u_for_r = signature.arena.insert(Term::Variable(1));
    let v_for_r = signature.arena.insert(Term::Variable(0));
    let shifted_rel = shift(
        &mut signature.arena,
        qj.family.relation,
        0,
        (depth + 2) as u32,
    );
    let rel_uv = signature
        .arena
        .apply_arguments(shifted_rel, &[u_for_r, v_for_r]);
    let coh_r = signature.arena.insert(Term::Lambda {
        domain: rel_uv,
        body: coh_body,
    });
    let coh_v = signature.arena.insert(Term::Lambda {
        domain: qj.family.carrier,
        body: coh_r,
    });
    let coherence = signature.arena.insert(Term::Lambda {
        domain: qj.family.carrier,
        body: coh_v,
    });

    let subject = signature
        .arena
        .insert(Term::Variable((depth - 1 - z_slot) as u32));
    qj.family.law(
        &mut signature.arena,
        qj.family.scheme.elim,
        vec![ret_level.clone()],
        &[motive, sets, on_rep, coherence, subject],
    )
}

impl<'a, 'syntax> Lowerer<'a, 'syntax> {
    fn lower_expr(
        &mut self,
        expr: ExpressionHandle,
        env: &[(&str, TermHandle)],
    ) -> Checked<Option<TermHandle>> {
        let syntax = self.context.syntax;
        match syntax.expressions.expression(expr) {
            ExpressionNode::Name {
                members,
                application: None,
            } => {
                let idents = syntax.expressions.identifier_path_members(*members);
                if let [ident] = idents {
                    let name = ident.as_str(syntax);
                    if let Some(&(_, term)) = env.iter().rev().find(|(k, _)| *k == name) {
                        return Ok(Some(term));
                    }
                }
                // Check for a nullary constructor of a declared plain data type.
                if let Some(sym) = self
                    .context
                    .resolved
                    .expression_symbol(self.context.dense_index, expr)
                    && let Some((owner_sym, variant_idx)) = self.context.resolved.variant_owner(sym)
                    && let Some(TypeInfo::PlainData { decl, shape, .. }) =
                        self.lower_data_symbol(owner_sym.raw())?
                    && shape.arity(variant_idx as usize) == 0
                {
                    let ctor = shape.constructor_entry(decl, variant_idx as usize);
                    return Ok(Some(self.const_term(ctor)));
                }
                Ok(None)
            }
            ExpressionNode::Cast(cast_handle) => {
                let cast = syntax.expressions.cast(*cast_handle);
                let Some(target_sym) = data_symbol(self.context, cast.target_type).or_else(|| {
                    self.context
                        .resolved
                        .type_symbol(self.context.dense_index, cast.target_type)
                        .map(|sym| sym.raw())
                }) else {
                    return Ok(None);
                };
                if is_quotient_symbol(self.context, target_sym) {
                    let Some(q_info) = self.ensure_quotient(target_sym)? else {
                        return Ok(None);
                    };
                    let Some(inner) = self.lower_expr(cast.value, env)? else {
                        return Ok(None);
                    };
                    return Ok(Some(
                        q_info.family.project(&mut self.signature.arena, inner),
                    ));
                }
                self.lower_expr(cast.value, env)
            }
            ExpressionNode::Call(call) => {
                let call_args = syntax.expressions.expression_handles(call.arguments);
                if call.is_runtime_invoke {
                    let Some(callee_term) = self.lower_expr(call.callee, env)? else {
                        return Ok(None);
                    };
                    let mut lowered_args = Vec::with_capacity(call_args.len());
                    for &arg_h in call_args {
                        let Some(arg_term) = self.lower_expr(arg_h, env)? else {
                            return Ok(None);
                        };
                        lowered_args.push(arg_term);
                    }
                    return Ok(Some(
                        self.signature
                            .arena
                            .apply_arguments(callee_term, &lowered_args),
                    ));
                }
                let Some(callee_sym) = call_target_machine_symbol(self.context, expr, call) else {
                    return Ok(None);
                };
                if let Some(rec) = self
                    .active_recursion
                    .as_ref()
                    .filter(|rec| rec.machine_sym == callee_sym)
                    .cloned()
                {
                    if call_args.len() != rec.param_count {
                        return Ok(None);
                    }
                    let Some(subject_arg) = self.lower_expr(call_args[rec.subject_param], env)?
                    else {
                        return Ok(None);
                    };
                    let Some(&(_, ih_term)) = rec
                        .recursive_fields
                        .iter()
                        .find(|&&(field_term, _)| field_term == subject_arg)
                    else {
                        return Ok(None);
                    };
                    let mut other_args = Vec::with_capacity(call_args.len().saturating_sub(1));
                    for (arg_idx, &arg_h) in call_args.iter().enumerate() {
                        if arg_idx == rec.subject_param {
                            continue;
                        }
                        let Some(arg_term) = self.lower_expr(arg_h, env)? else {
                            return Ok(None);
                        };
                        other_args.push(arg_term);
                    }
                    return Ok(Some(
                        self.signature.arena.apply_arguments(ih_term, &other_args),
                    ));
                }
                // Bundled `core/math/cauchy.omg` sequence primitives:
                // `sample(s, n) = s n`, `apply(f, n) = f n`,
                // `pack::<RationalFunction, apply>(from_function(f)) = f`.
                if let Some(item_h) = self.context.item_for_symbol(callee_sym)
                    && let Item::Machine(callee_machine) = syntax.items.item(item_h)
                    && self.is_bundled_cauchy_span(callee_machine.name.source_span())
                {
                    let cauchy_name = callee_machine.name.as_str(syntax);
                    if cauchy_name == "sample" || cauchy_name == "apply" {
                        let [seq_h, idx_h] = call_args else {
                            return Ok(None);
                        };
                        let Some(seq_term) = self.lower_expr(*seq_h, env)? else {
                            return Ok(None);
                        };
                        let Some(idx_term) = self.lower_expr(*idx_h, env)? else {
                            return Ok(None);
                        };
                        return Ok(Some(self.signature.arena.insert(Term::Apply {
                            function: seq_term,
                            argument: idx_term,
                        })));
                    } else if cauchy_name == "pack" {
                        let [seq_h] = call_args else {
                            return Ok(None);
                        };
                        let static_args = static_args_of_call(syntax, call);
                        if let Some(at_arg) = static_args.get(1)
                            && let Some(at_sym) = self
                                .context
                                .resolved
                                .static_argument_symbol(self.context.dense_index, at_arg)
                            && let Some(at_item) = self.context.item_for_symbol(at_sym.raw())
                            && let Item::Machine(at_machine) = syntax.items.item(at_item)
                            && self.is_bundled_cauchy_span(at_machine.name.source_span())
                            && at_machine.name.as_str(syntax) == "apply"
                            && let Some(inner_call) = syntax.expressions.call_if_present(*seq_h)
                            && let Some(inner_sym) =
                                call_target_machine_symbol(self.context, *seq_h, inner_call)
                            && let Some(inner_item) = self.context.item_for_symbol(inner_sym)
                            && let Item::Machine(inner_machine) = syntax.items.item(inner_item)
                            && self.is_bundled_cauchy_span(inner_machine.name.source_span())
                            && inner_machine.name.as_str(syntax) == "from_function"
                            && let [fn_arg] =
                                syntax.expressions.expression_handles(inner_call.arguments)
                        {
                            return self.lower_expr(*fn_arg, env);
                        }
                        return Ok(None);
                    }
                }
                // Partial or full application of a mathematical `let` value definition
                // (e.g. `|sums|::added(pair)` or `|products|::multiplied(pair)`).
                if let Some(&(_, math_h)) = self
                    .context
                    .resolved
                    .mathematical_definitions
                    .iter()
                    .find(|(s, _)| s.raw() == callee_sym)
                {
                    let math_def = syntax.root_mathematical_definition(math_h);
                    if let MathematicalDefinitionBody::Definition(body_expr) = math_def.body {
                        let param_handles =
                            syntax.items.mathematical_parameters(math_def.parameters);
                        if call_args.len() <= param_handles.len() {
                            let remaining = param_handles.len() - call_args.len();
                            let mut supplied = Vec::with_capacity(call_args.len());
                            for &arg_h in call_args {
                                let Some(arg_term) = self.lower_expr(arg_h, env)? else {
                                    return Ok(None);
                                };
                                supplied.push(shift(
                                    &mut self.signature.arena,
                                    arg_term,
                                    0,
                                    remaining as u32,
                                ));
                            }
                            let mut rem_domains = Vec::with_capacity(remaining);
                            let mut inner_env: Vec<(&str, TermHandle)> =
                                Vec::with_capacity(param_handles.len());
                            for (idx, &param_h) in param_handles.iter().enumerate() {
                                let param = syntax.items.mathematical_parameter(param_h);
                                let pname = param.name.as_str(syntax);
                                if idx < call_args.len() {
                                    inner_env.push((pname, supplied[idx]));
                                } else {
                                    let MathematicalTypeNode::Ordinary(type_ref) =
                                        syntax.items.mathematical_type(param.ty)
                                    else {
                                        return Ok(None);
                                    };
                                    let Some(p_info) = self.lower_type_ref(*type_ref)? else {
                                        return Ok(None);
                                    };
                                    rem_domains.push(p_info.term(&mut self.signature.arena));
                                    let rem_pos = idx - call_args.len();
                                    inner_env.push((pname, self.var_term(remaining - 1 - rem_pos)));
                                }
                            }
                            let Some(mut body) = self.lower_expr(body_expr, &inner_env)? else {
                                return Ok(None);
                            };
                            for &domain in rem_domains.iter().rev() {
                                body = self.signature.arena.insert(Term::Lambda { domain, body });
                            }
                            return Ok(Some(body));
                        }
                    }
                    return Ok(None);
                }
                let Some(fn_decl) = self.ensure_function(callee_sym)? else {
                    return Ok(None);
                };
                let mut args = Vec::new();
                for &arg_h in call_args {
                    let Some(arg_term) = self.lower_expr(arg_h, env)? else {
                        return Ok(None);
                    };
                    args.push(arg_term);
                }
                let head = self.const_term(fn_decl);
                Ok(Some(self.signature.arena.apply_arguments(head, &args)))
            }
            ExpressionNode::StructLiteral(lit_h) => {
                let lit = syntax.expressions.struct_literal(*lit_h);
                if let Some(ty) = self.context.effective_expression_type(None, expr)
                    && let Some(row) = self.context.typed.type_pool.row(ty)
                    && matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    && let Some(info) = self.lower_data_symbol(row.data_first)?
                    && let Some(item_h) = self.context.item_for_symbol(row.data_first)
                    && let Item::Data(data_def) = syntax.items.item(item_h)
                {
                    let members = syntax.items.data_members(data_def.members);
                    let lit_fields = syntax.expressions.struct_fields(lit.fields);
                    match info {
                        TypeInfo::PlainData { decl, shape } => {
                            let case_idx = self
                                .context
                                .resolved
                                .expression_symbol(self.context.dense_index, expr)
                                .and_then(|sym| self.context.resolved.variant_owner(sym))
                                .filter(|(owner, _)| owner.raw() == row.data_first)
                                .map(|(_, ordinal)| ordinal as usize)
                                .or_else(|| {
                                    let short_name = lit
                                        .constructor_name
                                        .as_str(syntax)
                                        .rsplit("::")
                                        .next()
                                        .unwrap_or("");
                                    let mut variant_ordinal = 0usize;
                                    for member in members {
                                        if let DataMember::Variant(v) = member {
                                            if v.name.as_str(syntax) == short_name {
                                                return Some(variant_ordinal);
                                            }
                                            variant_ordinal += 1;
                                        }
                                    }
                                    None
                                });
                            if let Some(case_idx) = case_idx
                                && let Some(DataMember::Variant(variant)) = members
                                    .iter()
                                    .filter(|m| matches!(m, DataMember::Variant(_)))
                                    .nth(case_idx)
                            {
                                let payload_fields =
                                    syntax.items.data_payload_fields(variant.payload);
                                let mut arg_terms = Vec::with_capacity(payload_fields.len());
                                for expected_field in payload_fields {
                                    let expected_name = expected_field.name.as_str(syntax);
                                    let Some(lit_field) = lit_fields
                                        .iter()
                                        .find(|f| f.name.as_str(syntax) == expected_name)
                                    else {
                                        return Ok(None);
                                    };
                                    let Some(val) = self.lower_expr(lit_field.value, env)? else {
                                        return Ok(None);
                                    };
                                    arg_terms.push(val);
                                }
                                let ctor = self.const_term(shape.constructor_entry(decl, case_idx));
                                return Ok(Some(
                                    self.signature.arena.apply_arguments(ctor, &arg_terms),
                                ));
                            }
                        }
                        TypeInfo::Record {
                            decl,
                            field_count,
                            strict_conditions,
                            ..
                        } => {
                            let mut field_terms = Vec::with_capacity(field_count);
                            for member in members {
                                let DataMember::Field(decl_field) = member else {
                                    return Ok(None);
                                };
                                if decl_field.relevance == language_core::BindingRelevance::Erased {
                                    continue;
                                }
                                let expected_name = decl_field.name.as_str(syntax);
                                let Some(lit_field) = lit_fields
                                    .iter()
                                    .find(|f| f.name.as_str(syntax) == expected_name)
                                else {
                                    return Ok(None);
                                };
                                let Some(val) = self.lower_expr(lit_field.value, env)? else {
                                    return Ok(None);
                                };
                                field_terms.push(val);
                            }
                            if field_terms.len() == field_count
                                && let Some(tuple_term) = self.signature.arena.tuple(&field_terms)
                            {
                                if strict_conditions == 0 {
                                    return Ok(Some(tuple_term));
                                }
                                if self.pending_record_proofs.len() == strict_conditions
                                    && let Some(record_body) = self
                                        .signature
                                        .declarations
                                        .get(decl as usize)
                                        .and_then(|d| d.body)
                                    && let Term::Sigma { codomain, .. } =
                                        self.signature.arena.get(record_body)
                                {
                                    let mut cond_tys = Vec::with_capacity(strict_conditions);
                                    let mut cursor = codomain;
                                    // Drop non-dependent Sigma binders without inserting `Term::Dummy`,
                                    // which would permanently disable hash-consing on `signature.arena`.
                                    let unused_binder = self.signature.arena.insert_two_zero();
                                    let mut unpacked = true;
                                    for idx in 0..strict_conditions {
                                        if idx + 1 < strict_conditions {
                                            if let Term::Sigma {
                                                domain,
                                                codomain: rest,
                                            } = self.signature.arena.get(cursor)
                                            {
                                                cond_tys.push(domain);
                                                cursor = mathematical_kernel::substitute(
                                                    &mut self.signature.arena,
                                                    rest,
                                                    unused_binder,
                                                );
                                            } else {
                                                unpacked = false;
                                                break;
                                            }
                                        } else {
                                            cond_tys.push(cursor);
                                        }
                                    }
                                    if unpacked && cond_tys.len() == strict_conditions {
                                        let mut wrapped = Vec::with_capacity(strict_conditions);
                                        for (cond_ty, &proof_term) in
                                            cond_tys.into_iter().zip(&self.pending_record_proofs)
                                        {
                                            let inst_cond = mathematical_kernel::substitute(
                                                &mut self.signature.arena,
                                                cond_ty,
                                                tuple_term,
                                            );
                                            let entry_term =
                                                match self.signature.arena.get(inst_cond) {
                                                    Term::Box { ty: inner_ty } => self
                                                        .signature
                                                        .arena
                                                        .insert(Term::BoxIntro {
                                                            ty: inner_ty,
                                                            value: proof_term,
                                                        }),
                                                    _ => proof_term,
                                                };
                                            wrapped.push(entry_term);
                                        }
                                        if let Some(proofs_tuple) =
                                            self.signature.arena.tuple(&wrapped)
                                        {
                                            return Ok(Some(
                                                self.signature
                                                    .arena
                                                    .insert_pair(tuple_term, proofs_tuple),
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                        TypeInfo::InductiveRecord { decl, field_types } => {
                            let field_count = field_types.len();
                            let mut field_terms = Vec::with_capacity(field_count);
                            for member in members {
                                let DataMember::Field(decl_field) = member else {
                                    return Ok(None);
                                };
                                if decl_field.relevance == language_core::BindingRelevance::Erased {
                                    continue;
                                }
                                let expected_name = decl_field.name.as_str(syntax);
                                let Some(lit_field) = lit_fields
                                    .iter()
                                    .find(|f| f.name.as_str(syntax) == expected_name)
                                else {
                                    return Ok(None);
                                };
                                let Some(val) = self.lower_expr(lit_field.value, env)? else {
                                    return Ok(None);
                                };
                                field_terms.push(val);
                            }
                            if field_terms.len() == field_count {
                                let ctor = self.const_term(decl + 1);
                                return Ok(Some(
                                    self.signature.arena.apply_arguments(ctor, &field_terms),
                                ));
                            }
                        }
                        TypeInfo::Quotient(_)
                        | TypeInfo::Integer { .. }
                        | TypeInfo::Function { .. }
                        | TypeInfo::Opaque { .. } => {}
                    }
                }
                Ok(None)
            }
            ExpressionNode::Member(member_h) => {
                let member_expr = syntax.expressions.member(*member_h);
                if matches!(
                    syntax.expressions.expression(member_expr.receiver),
                    ExpressionNode::SavedSubject(_)
                ) {
                    let member_name = member_expr.member.as_str(syntax);
                    if let Some(&(_, term)) = self
                        .saved_fields
                        .iter()
                        .rev()
                        .find(|(k, _)| *k == member_name)
                    {
                        return Ok(Some(term));
                    }
                }
                if let Some(recv_sym) =
                    data_symbol_of_expression(self.context, member_expr.receiver)
                    && let Some(recv_info) = self.lower_data_symbol(recv_sym)?
                    && let Some(item_h) = self.context.item_for_symbol(recv_sym)
                    && let Item::Data(data_def) = syntax.items.item(item_h)
                {
                    let member_name = member_expr.member.as_str(syntax);
                    let mut field_idx: Option<usize> = None;
                    let mut non_erased_pos = 0usize;
                    for member in syntax.items.data_members(data_def.members) {
                        let DataMember::Field(decl_field) = member else {
                            return Ok(None);
                        };
                        if decl_field.relevance == language_core::BindingRelevance::Erased {
                            continue;
                        }
                        let matched = if let Some(pos) = member_expr.position {
                            pos as usize == non_erased_pos
                        } else {
                            decl_field.name.as_str(syntax) == member_name
                        };
                        if matched {
                            field_idx = Some(non_erased_pos);
                            break;
                        }
                        non_erased_pos += 1;
                    }
                    match recv_info {
                        TypeInfo::Record {
                            field_count,
                            strict_conditions,
                            ..
                        } => {
                            if let Some(index) = field_idx
                                && index < field_count
                                && let Some(recv_term) =
                                    self.lower_expr(member_expr.receiver, env)?
                            {
                                let fields_tuple = if strict_conditions > 0 {
                                    self.signature.arena.insert(Term::Fst { pair: recv_term })
                                } else {
                                    recv_term
                                };
                                return Ok(Some(self.signature.arena.tuple_component(
                                    fields_tuple,
                                    index,
                                    field_count,
                                )));
                            }
                        }
                        TypeInfo::InductiveRecord { decl, field_types } => {
                            let field_count = field_types.len();
                            if let Some(index) = field_idx
                                && index < field_count
                                && let Some(recv_term) =
                                    self.lower_expr(member_expr.receiver, env)?
                            {
                                let record_ty = self.const_term(decl);
                                let target_ty = field_types[index];
                                let motive_body = shift(&mut self.signature.arena, target_ty, 0, 1);
                                let motive = self.signature.arena.insert(Term::Lambda {
                                    domain: record_ty,
                                    body: motive_body,
                                });
                                let mut branch = self.var_term(field_count - 1 - index);
                                for &ft in field_types.iter().rev() {
                                    branch = self.signature.arena.insert(Term::Lambda {
                                        domain: ft,
                                        body: branch,
                                    });
                                }
                                let elim_levels = self
                                    .signature
                                    .declarations
                                    .get(decl as usize + 2)
                                    .map(|d| vec![Level::Constant(0); d.level_arity as usize])
                                    .unwrap_or_default();
                                let elim = self.signature.arena.insert(Term::Constant {
                                    declaration: decl + 2,
                                    levels: elim_levels,
                                });
                                return Ok(Some(
                                    self.signature
                                        .arena
                                        .apply_arguments(elim, &[motive, branch, recv_term]),
                                ));
                            }
                        }
                        TypeInfo::Quotient(_)
                        | TypeInfo::PlainData { .. }
                        | TypeInfo::Integer { .. }
                        | TypeInfo::Function { .. }
                        | TypeInfo::Opaque { .. } => {}
                    }
                }
                Ok(None)
            }
            ExpressionNode::Block(block) => {
                if !block.tail.is_valid() {
                    return Ok(None);
                }
                let mut block_env: Vec<(&str, TermHandle)> = env.to_vec();
                for &stmt_h in syntax.statements.block_statements(block.statements) {
                    let StatementNode::LocalData(local_h) = syntax.statements.statement(stmt_h)
                    else {
                        return Ok(None);
                    };
                    let local = syntax.statements.local_data(*local_h);
                    if !local.initial_value.is_valid() {
                        return Ok(None);
                    }
                    let local_name = local.name.as_str(syntax);
                    let Some(val) = self.lower_expr(local.initial_value, &block_env)? else {
                        return Ok(None);
                    };
                    if local_name != "_" {
                        block_env.push((local_name, val));
                    }
                }
                self.lower_expr(block.tail, &block_env)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_)
            | ExpressionNode::Name {
                application: Some(_),
                ..
            } => Ok(None),
        }
    }

    fn ensure_predicate_decl(
        &mut self,
        pred_sym: u32,
        arg_count: usize,
        is_strict: bool,
    ) -> Checked<Option<u32>> {
        if let Some(&(_, decl)) = self.predicates.iter().find(|(s, _)| *s == pred_sym) {
            return Ok(Some(decl));
        }
        let pred_handle = SymbolHandle::from_parts(pred_sym, 1);
        if let Some(pos) = self.signature.entries.iter().position(|entry| {
            matches!(
                &entry.kind,
                SignatureEntryKind::Function { machine, .. } if *machine == pred_handle
            )
        }) {
            let decl = pos as u32;
            self.predicates.push((pred_sym, decl));
            return Ok(Some(decl));
        }
        let syntax = self.context.syntax;
        let Some((_, math_h)) = self
            .context
            .resolved
            .mathematical_definitions
            .iter()
            .find(|(s, _)| s.raw() == pred_sym)
        else {
            return Ok(None);
        };
        let math_def = syntax.root_mathematical_definition(*math_h);
        let param_handles = syntax.items.mathematical_parameters(math_def.parameters);
        if param_handles.len() != arg_count {
            return Ok(None);
        }
        let mut domains = Vec::with_capacity(param_handles.len());
        let mut param_names = Vec::with_capacity(param_handles.len());
        for &param_h in param_handles {
            let param = syntax.items.mathematical_parameter(param_h);
            let MathematicalTypeNode::Ordinary(type_ref) = syntax.items.mathematical_type(param.ty)
            else {
                return Ok(None);
            };
            let Some(info) = self.lower_type_ref(*type_ref)? else {
                return Ok(None);
            };
            domains.push(info.term(&mut self.signature.arena));
            param_names.push(param.name.as_str(syntax));
        }
        let result_sort = match syntax.items.mathematical_type(math_def.result) {
            MathematicalTypeNode::Ordinary(reference)
                if self
                    .context
                    .resolved
                    .is_strict_type(self.context.dense_index, *reference) =>
            {
                self.strict0()
            }
            _ if is_strict => self.strict0(),
            _ => self.type0(),
        };
        let mut pred_ty = result_sort;
        for &domain in domains.iter().rev() {
            pred_ty = self.signature.arena.insert(Term::Pi {
                domain,
                codomain: pred_ty,
            });
        }
        let body_opt = match math_def.body {
            MathematicalDefinitionBody::Definition(body_expr) => {
                let count = param_names.len();
                let env: Vec<(&str, TermHandle)> = param_names
                    .iter()
                    .enumerate()
                    .map(|(idx, &name)| (name, self.var_term(count - 1 - idx)))
                    .collect();
                if let Some(mut body) = self.lower_proposition(body_expr, &env)? {
                    for &domain in domains.iter().rev() {
                        body = self.signature.arena.insert(Term::Lambda { domain, body });
                    }
                    Some(body)
                } else {
                    None
                }
            }
            MathematicalDefinitionBody::DependentArrow { binders, body } => {
                let binder_handles = syntax.items.mathematical_parameters(binders);
                let mut binder_domains = Vec::with_capacity(binder_handles.len());
                let mut binder_names = Vec::with_capacity(binder_handles.len());
                let mut ok = true;
                for &binder_h in binder_handles {
                    let binder = syntax.items.mathematical_parameter(binder_h);
                    let MathematicalTypeNode::Ordinary(type_ref) =
                        syntax.items.mathematical_type(binder.ty)
                    else {
                        ok = false;
                        break;
                    };
                    let Some(info) = self.lower_type_ref(*type_ref)? else {
                        ok = false;
                        break;
                    };
                    binder_domains.push(info.term(&mut self.signature.arena));
                    binder_names.push(binder.name.as_str(syntax));
                }
                if ok {
                    let total = param_names.len() + binder_names.len();
                    let mut env: Vec<(&str, TermHandle)> = Vec::with_capacity(total);
                    for (idx, &name) in param_names.iter().enumerate() {
                        env.push((name, self.var_term(total - 1 - idx)));
                    }
                    for (idx, &name) in binder_names.iter().enumerate() {
                        env.push((name, self.var_term(binder_names.len() - 1 - idx)));
                    }
                    if let Some(mut lowered_body) = self.lower_proposition(body, &env)? {
                        for &domain in binder_domains.iter().rev() {
                            lowered_body = self.signature.arena.insert(Term::Pi {
                                domain,
                                codomain: lowered_body,
                            });
                        }
                        for &domain in domains.iter().rev() {
                            lowered_body = self.signature.arena.insert(Term::Lambda {
                                domain,
                                body: lowered_body,
                            });
                        }
                        Some(lowered_body)
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            MathematicalDefinitionBody::Assumption => None,
        };
        let decl = self.signature.declarations.len() as u32;
        self.signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(pred_sym, 1),
                cases: None,
            },
            name: Box::from(math_def.name.as_str(syntax)),
        });
        let declaration = match body_opt {
            Some(body) => Declaration::definition(0, pred_ty, body),
            None => Declaration::assumption(0, pred_ty),
        };
        self.signature.declarations.push(declaration);
        self.predicates.push((pred_sym, decl));
        Ok(Some(decl))
    }

    fn lower_proposition_static_arg(
        &mut self,
        arg: &syntax_trees::expression::StaticMachineArgument,
        env: &[(&str, TermHandle)],
    ) -> Checked<Option<TermHandle>> {
        if arg.type_reference.is_valid() {
            return self.lower_proposition_type_ref(arg.type_reference, env);
        }
        if let Some(app) = &arg.application {
            if !app.lifetime_arguments.is_empty() || app.member.is_valid() {
                return Ok(None);
            }
            let is_squash = super::super::access::library_member(
                self.context,
                &arg.path,
                &["language", "core", "proof", "foundation"],
                "Squash",
            );
            let is_box = super::super::access::library_member(
                self.context,
                &arg.path,
                &["language", "core", "proof", "foundation"],
                "Box",
            );
            if !is_squash && !is_box {
                return Ok(None);
            }
            let [inner_arg] = app.arguments.as_ref() else {
                return Ok(None);
            };
            let Some(inner) = self.lower_proposition_static_arg(inner_arg, env)? else {
                return Ok(None);
            };
            return Ok(Some(if is_box {
                self.signature.arena.insert(Term::Box { ty: inner })
            } else {
                self.signature.arena.insert(Term::Squash { ty: inner })
            }));
        }
        Ok(None)
    }

    fn lower_proposition_type_ref(
        &mut self,
        type_ref: TypeReferenceHandle,
        env: &[(&str, TermHandle)],
    ) -> Checked<Option<TermHandle>> {
        let syntax = self.context.syntax;
        let node = syntax.type_references.type_reference(type_ref);
        if let TypeReferenceNode::ConstExpression(inner_expr) = node {
            return self.lower_proposition(*inner_expr, env);
        }
        if let TypeReferenceNode::StaticSelection(selection) = node {
            let is_squash = super::super::access::library_member(
                self.context,
                &selection.path,
                &["language", "core", "proof", "foundation"],
                "Squash",
            );
            let is_box = super::super::access::library_member(
                self.context,
                &selection.path,
                &["language", "core", "proof", "foundation"],
                "Box",
            );
            if !is_squash && !is_box {
                return Ok(None);
            }
            let Some(app) = selection.application.as_ref() else {
                return Ok(None);
            };
            if !app.lifetime_arguments.is_empty() || app.member.is_valid() {
                return Ok(None);
            }
            let [arg] = app.arguments.as_ref() else {
                return Ok(None);
            };
            let Some(inner) = self.lower_proposition_static_arg(arg, env)? else {
                return Ok(None);
            };
            return Ok(Some(if is_box {
                self.signature.arena.insert(Term::Box { ty: inner })
            } else {
                self.signature.arena.insert(Term::Squash { ty: inner })
            }));
        }
        if let TypeReferenceNode::Generic {
            base_name,
            arguments,
            lifetime_arguments,
        } = node
            && lifetime_arguments.is_empty()
        {
            let is_squash = super::super::access::library_member(
                self.context,
                std::slice::from_ref(base_name),
                &["language", "core", "proof", "foundation"],
                "Squash",
            );
            let is_box = super::super::access::library_member(
                self.context,
                std::slice::from_ref(base_name),
                &["language", "core", "proof", "foundation"],
                "Box",
            );
            if !is_squash && !is_box {
                return Ok(None);
            }
            let arg_handles = syntax.type_references.type_reference_handles(*arguments);
            let [arg_ref] = arg_handles else {
                return Ok(None);
            };
            let Some(inner) = self.lower_proposition_type_ref(*arg_ref, env)? else {
                return Ok(None);
            };
            return Ok(Some(if is_box {
                self.signature.arena.insert(Term::Box { ty: inner })
            } else {
                self.signature.arena.insert(Term::Squash { ty: inner })
            }));
        }
        Ok(None)
    }

    fn lower_proposition(
        &mut self,
        expr: ExpressionHandle,
        env: &[(&str, TermHandle)],
    ) -> Checked<Option<TermHandle>> {
        let syntax = self.context.syntax;
        match syntax.expressions.expression(expr) {
            ExpressionNode::Name {
                members,
                application: Some(app),
            } => {
                let path = syntax.expressions.identifier_path_members(*members);
                if super::super::access::library_member(
                    self.context,
                    path,
                    &["language", "core", "proof", "foundation"],
                    "Squash",
                ) {
                    let [arg] = app.arguments.as_ref() else {
                        return Ok(None);
                    };
                    let Some(inner) = self.lower_proposition_static_arg(arg, env)? else {
                        return Ok(None);
                    };
                    return Ok(Some(
                        self.signature.arena.insert(Term::Squash { ty: inner }),
                    ));
                }
                if super::super::access::library_member(
                    self.context,
                    path,
                    &["language", "core", "proof", "foundation"],
                    "Box",
                ) {
                    let [arg] = app.arguments.as_ref() else {
                        return Ok(None);
                    };
                    let Some(inner) = self.lower_proposition_static_arg(arg, env)? else {
                        return Ok(None);
                    };
                    return Ok(Some(self.signature.arena.insert(Term::Box { ty: inner })));
                }
                Ok(None)
            }
            ExpressionNode::Call(call) => {
                if super::super::contracts::is_identity(self.context, expr, call) {
                    let [left_h, right_h] = syntax.expressions.expression_handles(call.arguments)
                    else {
                        return Ok(None);
                    };
                    let static_args = static_args_of_call(syntax, call);
                    let id_ty = if let Some(first_static) = static_args.first()
                        && first_static.type_reference.is_valid()
                    {
                        let Some(info) = self.lower_type_ref(first_static.type_reference)? else {
                            return Ok(None);
                        };
                        info.term(&mut self.signature.arena)
                    } else if let Some(first_static) = static_args.first()
                        && let Some(sym) = self
                            .context
                            .resolved
                            .static_argument_symbol(self.context.dense_index, first_static)
                    {
                        let Some(info) = self.lower_data_symbol(sym.raw())? else {
                            return Ok(None);
                        };
                        info.term(&mut self.signature.arena)
                    } else if let Some(sym) = data_symbol_of_expression(self.context, *left_h) {
                        let Some(info) = self.lower_data_symbol(sym)? else {
                            return Ok(None);
                        };
                        info.term(&mut self.signature.arena)
                    } else {
                        return Ok(None);
                    };
                    let Some(left) = self.lower_expr(*left_h, env)? else {
                        return Ok(None);
                    };
                    let Some(right) = self.lower_expr(*right_h, env)? else {
                        return Ok(None);
                    };
                    return Ok(Some(self.signature.arena.insert(Term::Id {
                        ty: id_ty,
                        left,
                        right,
                    })));
                }
                if super::super::contracts::is_mere_call(self.context, expr, call) {
                    let [inner_h] = syntax.expressions.expression_handles(call.arguments) else {
                        return Ok(None);
                    };
                    let Some(prop) = self.lower_proposition(*inner_h, env)? else {
                        return Ok(None);
                    };
                    let prop_1 = shift(&mut self.signature.arena, prop, 0, 1);
                    let prop_2 = shift(&mut self.signature.arena, prop, 0, 2);
                    let v1 = self.var_term(1);
                    let v0 = self.var_term(0);
                    let eq = self.signature.arena.insert(Term::Id {
                        ty: prop_2,
                        left: v1,
                        right: v0,
                    });
                    let inner = self.signature.arena.insert(Term::Pi {
                        domain: prop_1,
                        codomain: eq,
                    });
                    return Ok(Some(self.signature.arena.insert(Term::Pi {
                        domain: prop,
                        codomain: inner,
                    })));
                }
                if let Some(pred_sym) = call_target_machine_symbol(self.context, expr, call) {
                    let call_args = syntax.expressions.expression_handles(call.arguments);
                    let Some(pred_decl) =
                        self.ensure_predicate_decl(pred_sym, call_args.len(), false)?
                    else {
                        return Ok(None);
                    };
                    let mut args = Vec::with_capacity(call_args.len());
                    for &arg_h in call_args {
                        let Some(arg) = self.lower_expr(arg_h, env)? else {
                            return Ok(None);
                        };
                        args.push(arg);
                    }
                    let head = self.const_term(pred_decl);
                    return Ok(Some(self.signature.arena.apply_arguments(head, &args)));
                }
                Ok(None)
            }
            ExpressionNode::Binary(bin) if bin.operator == BinaryOperator::Equal => {
                let Some(sym) = data_symbol_of_expression(self.context, bin.left) else {
                    return Ok(None);
                };
                let Some(info) = self.lower_data_symbol(sym)? else {
                    return Ok(None);
                };
                let id_ty = info.term(&mut self.signature.arena);
                let Some(left) = self.lower_expr(bin.left, env)? else {
                    return Ok(None);
                };
                let Some(right) = self.lower_expr(bin.right, env)? else {
                    return Ok(None);
                };
                Ok(Some(self.signature.arena.insert(Term::Id {
                    ty: id_ty,
                    left,
                    right,
                })))
            }
            ExpressionNode::TypeExpression(type_ref) => {
                self.lower_proposition_type_ref(*type_ref, env)
            }
            ExpressionNode::Binary(_)
            | ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::ZeroValue(_)
            | ExpressionNode::Name {
                application: None, ..
            } => Ok(None),
        }
    }

    /// Registers algebraic conformance licenses (for example `Nat`'s
    /// `CommutativeSemiring` laws) for every recursive `PlainData` carrier
    /// already present in `self.signature` whenever new functions have been
    /// declared, so straight-line helper theorems over `InductiveRecord` values
    /// (such as `Rat`) receive the same semiring normalization as Pass-1 laws.
    fn ensure_declared_conformance_licenses(&mut self) {
        let mut carriers: Vec<u32> = Vec::new();
        let mut declared_functions: Vec<(u32, u32)> = Vec::new();
        for (decl_idx, entry) in self.signature.entries.iter().enumerate() {
            match &entry.kind {
                SignatureEntryKind::Data { declaration, .. } => {
                    let sym = declaration.arena_index();
                    if is_recursive(self.context, sym) && !carriers.contains(&sym) {
                        carriers.push(sym);
                    }
                }
                SignatureEntryKind::Function { machine, .. } => {
                    declared_functions.push((machine.arena_index(), decl_idx as u32));
                }
                SignatureEntryKind::Quotient { .. }
                | SignatureEntryKind::Record { .. }
                | SignatureEntryKind::Boolean
                | SignatureEntryKind::FunctionType
                | SignatureEntryKind::GenericData { .. }
                | SignatureEntryKind::TypeParameter { .. }
                | SignatureEntryKind::Constructor { .. }
                | SignatureEntryKind::Encoding { .. }
                | SignatureEntryKind::Statement { .. }
                | SignatureEntryKind::BodyGuarantee { .. }
                | SignatureEntryKind::Proof { .. }
                | SignatureEntryKind::Assumption { .. }
                | SignatureEntryKind::Scheme => {}
            }
        }
        if declared_functions.is_empty() || declared_functions.len() == self.licensed_function_count
        {
            return;
        }
        for carrier_sym in carriers {
            if let Some(carrier) = Inductive::declare(self.context, carrier_sym, self.signature) {
                let mut in_progress = Vec::new();
                let _ = ensure_conformance_licenses(
                    self.context,
                    &carrier,
                    self.signature,
                    &declared_functions,
                    &mut in_progress,
                );
            }
        }
        self.licensed_function_count = self
            .signature
            .entries
            .iter()
            .filter(|e| matches!(e.kind, SignatureEntryKind::Function { .. }))
            .count();
    }

    fn collect_matching_law_statements(
        &self,
        theorem_sym: u32,
        param_count: usize,
        expected_formals: Option<&[TermHandle]>,
    ) -> Vec<u32> {
        let mut matches: Vec<(u32, u32)> = self
            .signature
            .laws
            .iter()
            .filter_map(|law| {
                if law.machine != SymbolHandle::from_parts(theorem_sym, 1)
                    || law.formals.len() != param_count
                {
                    return None;
                }
                if let Some(expected) = expected_formals
                    && !law.formals.iter().zip(expected.iter()).all(
                        |(&existing_ty, &expected_ty)| {
                            self.signature
                                .arena
                                .structurally_equal(existing_ty, expected_ty)
                        },
                    )
                {
                    return None;
                }
                Some((law.clause, law.statement))
            })
            .collect();
        matches.sort_by_key(|&(clause, _)| clause);
        matches.dedup_by_key(|entry| entry.0);
        matches.into_iter().map(|(_, stmt)| stmt).collect()
    }

    /// Lowers a single proof-citation call expression inside a representative,
    /// direct, or structurally inductive quotient theorem body into checked
    /// `Citation`s (one per ensures clause of the callee, or
    /// `Evidence::Hypothesis` for a direct recursive call on a constructor
    /// field). Fails closed if the callee cannot be verified as a checked
    /// theorem in `self.signature`.
    fn lower_body_citation_call_with_self(
        &mut self,
        expr: ExpressionHandle,
        env: &[(&str, TermHandle)],
        self_ind: Option<&SelfInduction<'_>>,
    ) -> Checked<Vec<Citation>> {
        let syntax = self.context.syntax;
        let call = syntax
            .expressions
            .call_if_present(expr)
            .ok_or_else(|| self.fail("unsupported statement in quotient theorem body"))?;
        let callee_sym = call_target_machine_symbol(self.context, expr, call)
            .ok_or_else(|| self.fail("unresolved citation in quotient theorem body"))?;
        let call_args = syntax.expressions.expression_handles(call.arguments);
        if let Some(ind) = self_ind
            && callee_sym == ind.theorem_sym
        {
            if call_args.len() != ind.param_count {
                return Err(self.fail(
                    "recursive theorem citation argument count does not match theorem formals",
                ));
            }
            let mut lowered_args = Vec::with_capacity(call_args.len());
            for &arg_h in call_args {
                let lowered = self.lower_expr(arg_h, env)?.ok_or_else(|| {
                    self.fail("unsupported recursive citation argument in quotient theorem body")
                })?;
                lowered_args.push(lowered);
            }
            let subject_arg = lowered_args[ind.subject_idx];
            let Some(&(_, field_idx)) = ind
                .recursive_field_vars
                .iter()
                .find(|&&(field_var, _)| field_var == subject_arg)
            else {
                return Err(self.fail(
                    "recursive theorem citation in quotient induction must pass a direct recursive field",
                ));
            };
            let other_args: Vec<TermHandle> = lowered_args
                .into_iter()
                .enumerate()
                .filter_map(|(idx, arg)| (idx != ind.subject_idx).then_some(arg))
                .collect();
            return Ok(vec![Citation {
                evidence: Evidence::Hypothesis {
                    field: field_idx,
                    at: None,
                },
                arguments: other_args,
                descent: None,
            }]);
        }
        let callee_stmts = self
            .ensure_cited_theorem(callee_sym)?
            .ok_or_else(|| self.fail("quotient theorem cites an unverified machine"))?;
        let mut arguments = Vec::with_capacity(call_args.len());
        for &arg_h in call_args {
            let lowered = self.lower_expr(arg_h, env)?.ok_or_else(|| {
                self.fail("unsupported citation argument in quotient theorem body")
            })?;
            arguments.push(lowered);
        }
        Ok(callee_stmts
            .into_iter()
            .map(|stmt| Citation {
                evidence: Evidence::Statement(stmt),
                arguments: arguments.clone(),
                descent: None,
            })
            .collect())
    }

    fn is_proof_machine_call(&self, expr: ExpressionHandle) -> bool {
        let syntax = self.context.syntax;
        let Some(call) = syntax.expressions.call_if_present(expr) else {
            return false;
        };
        let Some(callee_sym) = call_target_machine_symbol(self.context, expr, call) else {
            return false;
        };
        find_existing_law_statement(self.signature, callee_sym).is_some()
            || self.context.item_for_symbol(callee_sym).is_some_and(|item_h| {
                matches!(syntax.items.item(item_h), Item::Machine(m)
                    if entry(syntax, m).and_then(|s| proof_facts(syntax, m, s))
                        .is_some_and(|facts| facts.iter().any(|(kind, _)| *kind == CapabilityContractKind::Ensures)))
            })
    }

    /// Lowers every statement in `theorem_state`'s body into local value
    /// bindings, checked theorem citations, and (for non-Unit proof machines)
    /// the pure returned value expression. Fails closed on unsupported
    /// statements (never fabricating `LawProof::Assumed`).
    fn lower_theorem_body_citations(
        &mut self,
        theorem_state: &'syntax State,
        formal_env: &[(&'syntax str, TermHandle)],
    ) -> Checked<(Vec<Citation>, Option<TermHandle>)> {
        self.lower_theorem_body_citations_with_self(theorem_state, formal_env, None)
    }

    fn lower_theorem_body_citations_with_self(
        &mut self,
        theorem_state: &'syntax State,
        formal_env: &[(&'syntax str, TermHandle)],
        self_ind: Option<&SelfInduction<'_>>,
    ) -> Checked<(Vec<Citation>, Option<TermHandle>)> {
        let syntax = self.context.syntax;
        let unit_return = returns_unit(syntax, theorem_state);
        let statements = syntax.items.statements(theorem_state.statements);
        let mut body_env: Vec<(&'syntax str, TermHandle)> = formal_env.to_vec();
        let mut citations = Vec::new();
        let mut return_value = None;
        for (stmt_idx, &stmt_h) in statements.iter().enumerate() {
            let is_last = stmt_idx + 1 == statements.len();
            match syntax.statements.statement(stmt_h) {
                StatementNode::LocalData(local_h) => {
                    let local = syntax.statements.local_data(*local_h);
                    if !local.initial_value.is_valid() {
                        continue;
                    }
                    let local_name = local.name.as_str(syntax);
                    if self.is_proof_machine_call(local.initial_value) {
                        citations.extend(self.lower_body_citation_call_with_self(
                            local.initial_value,
                            &body_env,
                            self_ind,
                        )?);
                    }
                    if local_name != "_"
                        && let Some(val) = self.lower_expr(local.initial_value, &body_env)?
                    {
                        body_env.push((local_name, val));
                    }
                }
                StatementNode::Call(call_stmt) => {
                    citations.extend(self.lower_body_citation_call_with_self(
                        call_stmt.expression,
                        &body_env,
                        self_ind,
                    )?);
                }
                StatementNode::Expression(expr) => {
                    if self.is_proof_machine_call(*expr) {
                        citations.extend(
                            self.lower_body_citation_call_with_self(*expr, &body_env, self_ind)?,
                        );
                        if !unit_return && is_last {
                            return_value = self.lower_expr(*expr, &body_env)?;
                        }
                    } else if !unit_return && is_last {
                        let lowered = self.lower_expr(*expr, &body_env)?.ok_or_else(|| {
                            self.fail("unsupported return expression in quotient theorem body")
                        })?;
                        return_value = Some(lowered);
                    } else {
                        citations.extend(
                            self.lower_body_citation_call_with_self(*expr, &body_env, self_ind)?,
                        );
                    }
                }
                StatementNode::Assignment(assign) => {
                    citations.extend(self.lower_body_citation_call_with_self(
                        assign.value,
                        &body_env,
                        self_ind,
                    )?);
                }
                StatementNode::ProofOutputBindingStatement(binding) => {
                    citations.extend(self.lower_body_citation_call_with_self(
                        binding.call,
                        &body_env,
                        self_ind,
                    )?);
                }
                StatementNode::Transition(trans_h) if !unit_return && is_last => {
                    let trans = syntax.statements.transition(*trans_h);
                    let ret_expr = (matches!(trans.guard, TransitionGuardNode::Always)
                        && trans.patterns.is_empty())
                    .then(|| {
                        syntax
                            .statements
                            .transition_target(trans.target)
                            .expression()
                    })
                    .flatten()
                    .ok_or_else(|| self.fail("unsupported statement in quotient theorem body"))?;
                    if self.is_proof_machine_call(ret_expr) {
                        citations.extend(
                            self.lower_body_citation_call_with_self(ret_expr, &body_env, self_ind)?,
                        );
                    }
                    let lowered = self.lower_expr(ret_expr, &body_env)?.ok_or_else(|| {
                        self.fail("unsupported return expression in quotient theorem body")
                    })?;
                    return_value = Some(lowered);
                }
                StatementNode::Dispatch(disp_h) if !unit_return && is_last => {
                    let disp = syntax.statements.dispatch(*disp_h);
                    let ret_expr = if disp.subjects.is_empty()
                        && let [arm] = disp.arms.as_ref()
                        && matches!(arm.guard, TransitionGuardNode::Always)
                    {
                        syntax.statements.transition_target(arm.target).expression()
                    } else {
                        None
                    }
                    .ok_or_else(|| self.fail("unsupported statement in quotient theorem body"))?;
                    if self.is_proof_machine_call(ret_expr) {
                        citations.extend(
                            self.lower_body_citation_call_with_self(ret_expr, &body_env, self_ind)?,
                        );
                    }
                    let lowered = self.lower_expr(ret_expr, &body_env)?.ok_or_else(|| {
                        self.fail("unsupported return expression in quotient theorem body")
                    })?;
                    return_value = Some(lowered);
                }
                StatementNode::Transition(_)
                | StatementNode::Dispatch(_)
                | StatementNode::Assembly(_)
                | StatementNode::RootBinding(_)
                | StatementNode::AssemblyFact(_)
                | StatementNode::AuthoredAssembly(_) => {
                    return Err(self.fail("unsupported statement in quotient theorem body"));
                }
            }
        }
        Ok((citations, return_value))
    }

    /// Ensures the cited or direct quotient theorem `theorem_sym` is declared
    /// and checked in `self.signature` with its exact formals, `requires`
    /// premises, `ensures` conclusion(s), and lowered body citations (never
    /// `LawProof::Assumed`).
    fn ensure_cited_theorem(&mut self, theorem_sym: u32) -> Checked<Option<Vec<u32>>> {
        if let Some((_, stmts)) = self
            .theorem_statements
            .iter()
            .find(|(s, _)| *s == theorem_sym)
        {
            return Ok(Some(stmts.clone()));
        }
        if self.active_theorems.contains(&theorem_sym) {
            return Err(self.fail("recursive theorem citation in quotient proof is not supported"));
        }
        let syntax = self.context.syntax;
        let Some(item_h) = self.context.item_for_symbol(theorem_sym) else {
            return Ok(None);
        };
        let Item::Machine(theorem_machine) = syntax.items.item(item_h) else {
            return Ok(None);
        };
        if theorem_machine.boundary
            || theorem_machine.bodyless
            || !has_proof_signature(theorem_machine)
        {
            return Err(self.fail("quotient theorem must be a pure, bodyful proof machine"));
        }
        let Some(theorem_state) = entry(syntax, theorem_machine) else {
            return Ok(None);
        };
        let Some(facts) = proof_facts(syntax, theorem_machine, theorem_state) else {
            return Ok(None);
        };
        let param_handles = syntax.items.state_parameters(theorem_state.parameters);
        let mut expected_formals: Vec<TermHandle> = Vec::with_capacity(param_handles.len());
        let mut has_inductive_record_formal = false;
        let mut all_formals_known = true;
        for &param_h in param_handles {
            let param = syntax.items.state_parameter(param_h);
            if let Some(info) = self.lower_type_ref(param.type_reference)? {
                if matches!(info, TypeInfo::InductiveRecord { .. }) {
                    has_inductive_record_formal = true;
                }
                expected_formals.push(info.term(&mut self.signature.arena));
            } else {
                all_formals_known = false;
                break;
            }
        }
        let matching_existing_stmts = self.collect_matching_law_statements(
            theorem_sym,
            param_handles.len(),
            all_formals_known.then_some(expected_formals.as_slice()),
        );

        // If a prior law already verified this machine with matching formal types, reuse all its clauses.
        if !matching_existing_stmts.is_empty() {
            self.theorem_statements
                .push((theorem_sym, matching_existing_stmts.clone()));
            return Ok(Some(matching_existing_stmts));
        }
        let existing_law_idx = self.signature.laws.iter().position(|law| {
            law.machine == SymbolHandle::from_parts(theorem_sym, 1) && law.clause == 0
        });
        if existing_law_idx.is_none()
            && contains_quotient_induct_call(self.context, theorem_machine)
        {
            self.active_theorems.push(theorem_sym);
            let res = append_quotient_induct_law(
                self.context,
                self.signature,
                theorem_machine,
                theorem_sym,
                self.machine_id,
            );
            self.active_theorems.pop();
            res?;
            let stmts = self.collect_matching_law_statements(
                theorem_sym,
                param_handles.len(),
                all_formals_known.then_some(expected_formals.as_slice()),
            );
            if !stmts.is_empty() {
                self.theorem_statements.push((theorem_sym, stmts.clone()));
                return Ok(Some(stmts));
            }
            return Ok(None);
        }

        // If this machine is a Pass-1 structural law (`law_carrier.is_some()`) over
        // Identity/Equal contracts whose formals are all on the recursive carrier or
        // plain Sigma records over it (not `InductiveRecord`), pre-lower its cited
        // helper proof machines first and then lower via `append_law`.
        if !has_inductive_record_formal
            && let Some(carrier_sym) = law_carrier(self.context, theorem_machine)
            && !requires_pass2_carrier(self.context, carrier_sym)
            && facts
                .iter()
                .all(|(_, expr)| match syntax.expressions.expression(*expr) {
                    ExpressionNode::Call(call) => {
                        super::super::contracts::is_identity(self.context, *expr, call)
                    }
                    ExpressionNode::Binary(bin) => bin.operator == BinaryOperator::Equal,
                    _ => false,
                })
            && param_handles.iter().all(|&param_h| {
                let param = syntax.items.state_parameter(param_h);
                data_symbol(self.context, param.type_reference).is_some_and(|sym| {
                    !requires_pass2_carrier(self.context, sym)
                        && !is_non_recursive_variant_data(self.context, sym)
                        && (sym == carrier_sym
                            || is_recursive(self.context, sym)
                            || nested_record_carrier(self.context, sym, &mut Vec::new())
                                == Some(carrier_sym))
                })
            })
        {
            if existing_law_idx.is_none() {
                // For laws whose parameters are all directly on the recursive
                // carrier (e.g. `nat::add_comm`, `nat::mul_comm`), prefer
                // `lower_proof_law_machine`, which respects base-conformance
                // ordering and lowers helper laws without premature license
                // recursion dropping citations.
                let all_on_carrier = param_handles.iter().all(|&param_h| {
                    let param = syntax.items.state_parameter(param_h);
                    data_symbol(self.context, param.type_reference) == Some(carrier_sym)
                });
                let lowered_via_proof_machine = if all_on_carrier
                    && let Some(carrier) =
                        Inductive::declare(self.context, carrier_sym, self.signature)
                {
                    let mut in_progress = Vec::new();
                    lower_proof_law_machine(
                        self.context,
                        &carrier,
                        self.signature,
                        theorem_sym,
                        theorem_machine,
                        &[],
                        &mut in_progress,
                    )
                    .is_some()
                } else {
                    false
                };
                let needs_pass1_append = !lowered_via_proof_machine
                    && (!all_on_carrier
                        || machine_is_self_recursive(self.context, theorem_sym)
                        || !theorem_machine.nested_machines.is_empty());
                if needs_pass1_append {
                    self.active_theorems.push(theorem_sym);
                    let mut cited_helpers = Vec::new();
                    collect_machine_proof_callees(
                        self.context,
                        theorem_machine,
                        &mut cited_helpers,
                    );
                    let mut helper_err = None;
                    for helper_sym in cited_helpers {
                        if helper_sym == theorem_sym
                            || self.active_theorems.contains(&helper_sym)
                            || find_existing_law_statement(self.signature, helper_sym).is_some()
                        {
                            continue;
                        }
                        if let Err(err) = self.ensure_cited_theorem(helper_sym) {
                            helper_err = Some(err);
                            break;
                        }
                    }
                    let res = match helper_err {
                        Some(err) => Err(err),
                        None => append_law(
                            self.context,
                            self.signature,
                            theorem_machine,
                            theorem_sym,
                            self.machine_id,
                            carrier_sym,
                            &mut FuelContext::default(),
                        ),
                    };
                    self.active_theorems.pop();
                    res?;
                }
            }
            let stmts = self.collect_matching_law_statements(
                theorem_sym,
                param_handles.len(),
                all_formals_known.then_some(expected_formals.as_slice()),
            );
            if !stmts.is_empty() {
                self.theorem_statements.push((theorem_sym, stmts.clone()));
                return Ok(Some(stmts));
            }
        }
        let theorem_name = theorem_machine.name.as_str(syntax);
        let theorem_origin = crate::SourceOrigin::of(theorem_machine.name.source_span());
        let n = param_handles.len();
        let mut formals = Vec::with_capacity(n);
        let mut formal_infos = Vec::with_capacity(n);
        let mut formal_syms = Vec::with_capacity(n);
        let mut formal_names = Vec::with_capacity(n);
        let mut env: Vec<(&'syntax str, TermHandle)> = Vec::with_capacity(n);
        for (idx, &param_h) in param_handles.iter().enumerate() {
            let param = syntax.items.state_parameter(param_h);
            if param.is_mutable {
                return Err(self.fail("quotient theorem formal parameter cannot be mutable"));
            }
            let Some(info) = self.lower_type_ref(param.type_reference)? else {
                let param_name = param.name.as_str(syntax);
                return Err(crate::reject(
                    self.machine_id,
                    theorem_origin,
                    format!(
                        "quotient theorem `{theorem_name}` has unsupported formal `{param_name}` type"
                    ),
                ));
            };
            formals.push(info.term(&mut self.signature.arena));
            formal_infos.push(info);
            formal_syms.push(data_symbol(self.context, param.type_reference));
            let name = param.name.as_str(syntax);
            formal_names.push(Box::from(name));
            env.push((name, self.var_term(n - 1 - idx)));
        }

        // Lower `requires` premises first (they cannot reference `result`),
        // then lower the body to obtain both citations and any pure `result`
        // term (or structural induction cases), and finally lower all `ensures`
        // conclusions with `result` bound.
        let mut premises = Vec::new();
        let mut ensures_exprs = Vec::new();
        for &(ref kind, expr) in &facts {
            match kind {
                CapabilityContractKind::Requires => {
                    let Some(prop) = self.lower_proposition(expr, &env)? else {
                        let text = render_expr_text(syntax, expr);
                        return Err(crate::reject(
                            self.machine_id,
                            theorem_origin,
                            format!(
                                "quotient theorem `{theorem_name}` has unsupported contract proposition `{text}`"
                            ),
                        ));
                    };
                    premises.push(prop);
                }
                CapabilityContractKind::Ensures => {
                    ensures_exprs.push(expr);
                }
                CapabilityContractKind::EnsuresForResultCase { .. }
                | CapabilityContractKind::Crashes { .. }
                | CapabilityContractKind::CallbackDelegation { .. } => {
                    return Err(self.fail(
                        "Quotient::induct cited theorem supports only requires and ensures clauses",
                    ));
                }
            }
        }
        if ensures_exprs.is_empty() {
            return Err(self.fail("Quotient::induct cited theorem has no ensures contract"));
        }

        // Lower every body citation BEFORE emitting `stmt_decl` so every cited
        // helper theorem precedes this theorem in `self.signature`.
        let saved_fields = std::mem::take(&mut self.saved_fields);
        self.active_theorems.push(theorem_sym);
        let inductive_cases_result = self.lower_theorem_inductive_cases(
            theorem_sym,
            theorem_machine,
            theorem_state,
            &formal_infos,
            &formal_syms,
            &formal_names,
            &env,
        );
        let (inductive_cases, base_citations, return_value) = match inductive_cases_result {
            Ok(Some(cases_spec)) => {
                self.active_theorems.pop();
                self.saved_fields = saved_fields;
                (Some(cases_spec), Vec::new(), None)
            }
            Ok(None) => {
                let body_result = self.lower_theorem_body_citations(theorem_state, &env);
                self.active_theorems.pop();
                self.saved_fields = saved_fields;
                let (citations, ret) = body_result?;
                (None, citations, ret)
            }
            Err(err) => {
                self.active_theorems.pop();
                self.saved_fields = saved_fields;
                return Err(err);
            }
        };

        let mut ensures_env = env;
        if let Some(ret_term) = return_value {
            ensures_env.push(("result", ret_term));
        }
        let mut goals: Vec<(TermHandle, ExpressionHandle)> =
            Vec::with_capacity(ensures_exprs.len());
        for expr in ensures_exprs {
            let Some(prop) = self.lower_proposition(expr, &ensures_env)? else {
                let text = render_expr_text(syntax, expr);
                return Err(crate::reject(
                    self.machine_id,
                    theorem_origin,
                    format!(
                        "quotient theorem `{theorem_name}` has unsupported contract proposition `{text}`"
                    ),
                ));
            };
            goals.push((prop, expr));
        }

        // Ensure algebraic conformance licenses (e.g. `Nat`'s `CommutativeSemiring`)
        // precede this theorem in `self.signature` so Stage 06 semiring
        // normalization works for `InductiveRecord` helper theorems too.
        self.ensure_declared_conformance_licenses();

        let name: Box<str> = Box::from(theorem_machine.name.as_str(syntax));
        let mut emitted_stmts = Vec::with_capacity(goals.len());
        for (clause_idx, (goal, goal_expr)) in goals.into_iter().enumerate() {
            let proof = if let Some((formal, data, ref cases)) = inductive_cases {
                LawProof::Cases {
                    formal,
                    data,
                    cases: cases.clone(),
                    mutual: Vec::new(),
                }
            } else {
                let mut citations = base_citations.clone();
                // Pointwise citation lifting: if a theorem cites a premise-free law at
                // trailing formal parameter(s) that do not appear in its own premises
                // or goal (for example `sum_commutes(left, right, index)` citing
                // `sum_swap_at(left, right, index)` for a `Pointwise` goal), also supply
                // the partial application `callee(fixed_args...)` so Stage 06 can match
                // the universally quantified `Pi` goal directly.
                let mut pointwise_citations = Vec::new();
                for citation in &citations {
                    let Evidence::Statement(cited_stmt) = citation.evidence else {
                        continue;
                    };
                    let cited_has_premises = self
                        .signature
                        .laws
                        .iter()
                        .find(|law| law.statement == cited_stmt)
                        .is_none_or(|law| !law.premises.is_empty());
                    if cited_has_premises || citation.arguments.is_empty() {
                        continue;
                    }
                    let mut trailing = 0usize;
                    let mut seen_vars = Vec::new();
                    for &arg in citation.arguments.iter().rev() {
                        let Term::Variable(var_idx) = self.signature.arena.get(arg) else {
                            break;
                        };
                        if (var_idx as usize) >= n
                            || seen_vars.contains(&var_idx)
                            || self.signature.arena.contains_free_variable(goal, var_idx)
                            || premises
                                .iter()
                                .any(|&p| self.signature.arena.contains_free_variable(p, var_idx))
                        {
                            break;
                        }
                        seen_vars.push(var_idx);
                        trailing += 1;
                    }
                    if trailing > 0 {
                        pointwise_citations.push(Citation {
                            evidence: citation.evidence,
                            arguments: citation.arguments[..citation.arguments.len() - trailing]
                                .to_vec(),
                            descent: None,
                        });
                    }
                }
                citations.extend(pointwise_citations);
                LawProof::Direct(LawCase {
                    citations,
                    field_names: Vec::new(),
                    source: Some(theorem_machine.name.source_span()),
                    split: None,
                })
            };

            let stmt_ty = statement(self.signature, &formals, &premises, goal);
            let stmt_decl = self.signature.declarations.len() as u32;
            let law_index = self.signature.laws.len() as u32;
            self.signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Statement { law: law_index },
                name: name.clone(),
            });
            self.signature
                .declarations
                .push(Declaration::assumption(0, stmt_ty));

            self.signature.laws.push(Law {
                machine: SymbolHandle::from_parts(theorem_sym, 1),
                clause: clause_idx as u32,
                statement: stmt_decl,
                formals: formals.clone(),
                premises: premises.clone(),
                goal,
                declared: None,
                proof,
                formal_names: formal_names.clone(),
                machine_name: name.clone(),
                text: render_expr_text(syntax, goal_expr).into_boxed_str(),
                source: Some(theorem_machine.name.source_span()),
            });
            emitted_stmts.push(stmt_decl);
        }
        self.theorem_statements
            .push((theorem_sym, emitted_stmts.clone()));
        Ok(Some(emitted_stmts))
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_theorem_inductive_cases(
        &mut self,
        theorem_sym: u32,
        theorem_machine: &'syntax Machine,
        theorem_state: &'syntax State,
        formal_infos: &[TypeInfo],
        formal_syms: &[Option<u32>],
        formal_names: &[Box<str>],
        outer_env: &[(&'syntax str, TermHandle)],
    ) -> Checked<Option<(u32, u32, Vec<LawCase>)>> {
        let syntax = self.context.syntax;
        if !returns_unit(syntax, theorem_state) {
            return Ok(None);
        }
        let stmts = syntax.items.statements(theorem_state.statements);
        let Some(selection) = terminal_dispatch_selection(syntax, stmts) else {
            return Ok(None);
        };
        let Some(subject_expr) = selection.subject else {
            return Ok(None);
        };
        let ExpressionNode::Name { members, .. } = syntax.expressions.expression(subject_expr)
        else {
            return Ok(None);
        };
        let [subject_ident] = syntax.expressions.identifier_path_members(*members) else {
            return Ok(None);
        };
        let subject_name = subject_ident.as_str(syntax);
        let Some(subject_idx) = formal_names
            .iter()
            .position(|name| name.as_ref() == subject_name)
        else {
            return Ok(None);
        };
        let TypeInfo::PlainData {
            decl: data_decl,
            shape,
        } = &formal_infos[subject_idx]
        else {
            return Ok(None);
        };
        let data_decl = *data_decl;
        let shape = shape.clone();
        let Some(subject_sym) = formal_syms[subject_idx] else {
            return Ok(None);
        };
        let Some(item_h) = self.context.item_for_symbol(subject_sym) else {
            return Ok(None);
        };
        let Item::Data(data_def) = syntax.items.item(item_h) else {
            return Ok(None);
        };
        let variants: Vec<_> = syntax
            .items
            .data_members(data_def.members)
            .iter()
            .filter_map(|member| match member {
                DataMember::Variant(variant) => Some(variant),
                DataMember::Field(_) | DataMember::Retired(_) => None,
            })
            .collect();
        if variants.len() != shape.cases() {
            return Ok(None);
        }
        let n = formal_names.len();
        let mut leading_env: Vec<(&'syntax str, TermHandle)> = outer_env.to_vec();
        let mut leading_locals: Vec<(&'syntax str, TermHandle)> = Vec::new();
        let mut leading_citations: Vec<Citation> = Vec::new();
        for &stmt_h in &stmts[..selection.leading_count] {
            match syntax.statements.statement(stmt_h) {
                StatementNode::LocalData(local_h) => {
                    let local = syntax.statements.local_data(*local_h);
                    if !local.initial_value.is_valid() {
                        continue;
                    }
                    let local_name = local.name.as_str(syntax);
                    if self.is_proof_machine_call(local.initial_value) {
                        leading_citations.extend(self.lower_body_citation_call_with_self(
                            local.initial_value,
                            &leading_env,
                            None,
                        )?);
                    }
                    if local_name != "_"
                        && let Some(val) = self.lower_expr(local.initial_value, &leading_env)?
                    {
                        leading_env.push((local_name, val));
                        leading_locals.push((local_name, val));
                    }
                }
                StatementNode::Call(call_stmt) => {
                    leading_citations.extend(self.lower_body_citation_call_with_self(
                        call_stmt.expression,
                        &leading_env,
                        None,
                    )?);
                }
                _ => {
                    return Err(
                        self.fail("unsupported leading statement before quotient induction")
                    );
                }
            }
        }
        let mut cases = Vec::with_capacity(shape.cases());
        for (case_index, variant) in variants.iter().enumerate() {
            let expected_variant = (subject_sym, case_index as u32);
            let arm = find_variant_arm(self.context, &selection.arms, expected_variant)
                .ok_or_else(|| {
                    self.fail("missing variant case in quotient structural induction")
                })?;
            let payload_fields = syntax.items.data_payload_fields(variant.payload);
            let arity = shape.arity(case_index) as usize;
            if payload_fields.len() != arity {
                return Err(self.fail("mismatched variant arity in quotient structural induction"));
            }
            let mut case_env: Vec<(&'syntax str, TermHandle)> =
                Vec::with_capacity(n + leading_locals.len() + arity);
            for (idx, &(fname, _)) in outer_env.iter().enumerate() {
                case_env.push((fname, self.var_term(n + arity - 1 - idx)));
            }
            for &(lname, lval) in &leading_locals {
                let shifted = if arity == 0 {
                    lval
                } else {
                    shift(&mut self.signature.arena, lval, 0, arity as u32)
                };
                case_env.push((lname, shifted));
            }
            let mut case_saved_fields = Vec::with_capacity(arity);
            let mut recursive_field_vars = Vec::new();
            let mut field_names: Vec<Box<str>> = Vec::with_capacity(arity);
            for (field_idx, payload_field) in payload_fields.iter().enumerate() {
                let field_var = self.var_term(arity - 1 - field_idx);
                let field_name = payload_field.name.as_str(syntax);
                case_saved_fields.push((field_name, field_var));
                field_names.push(Box::from(field_name));
                if shape
                    .hypothesis(&mut self.signature.arena, case_index, field_idx as u32, 0)
                    .is_some()
                {
                    recursive_field_vars.push((field_var, field_idx as u32));
                }
            }
            if let MatchPattern::Destructure(destructure) = &arm.pattern {
                for (pos, field_pattern) in syntax
                    .expressions
                    .match_fields(destructure.fields)
                    .iter()
                    .enumerate()
                {
                    let field_name = field_pattern.member.as_str(syntax);
                    let field_idx = if field_name.is_empty() {
                        if pos < arity {
                            pos
                        } else {
                            return Err(self.fail(
                                "invalid positional pattern field in quotient structural induction",
                            ));
                        }
                    } else if let Some(found) = payload_fields
                        .iter()
                        .position(|field| field.name.as_str(syntax) == field_name)
                    {
                        found
                    } else {
                        return Err(
                            self.fail("unknown pattern field in quotient structural induction")
                        );
                    };
                    if let MatchFieldAction::Bind(ident) = &field_pattern.action {
                        let bound_name = ident.as_str(syntax);
                        case_env.push((bound_name, case_saved_fields[field_idx].1));
                        field_names[field_idx] = Box::from(bound_name);
                    }
                }
            }
            let mut case_citations: Vec<Citation> = leading_citations
                .iter()
                .map(|citation| Citation {
                    evidence: citation.evidence,
                    arguments: citation
                        .arguments
                        .iter()
                        .map(|&arg| {
                            if arity == 0 {
                                arg
                            } else {
                                shift(&mut self.signature.arena, arg, 0, arity as u32)
                            }
                        })
                        .collect(),
                    descent: citation.descent,
                })
                .collect();
            let self_ind = SelfInduction {
                theorem_sym,
                subject_idx,
                param_count: n,
                recursive_field_vars: &recursive_field_vars,
            };
            let prev_saved = std::mem::replace(&mut self.saved_fields, case_saved_fields);
            let arm_result: Checked<Vec<Citation>> = match arm.value {
                None => Ok(Vec::new()),
                Some(arm_expr) => {
                    if let ExpressionNode::Call(call) = syntax.expressions.expression(arm_expr) {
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
                            && let Some(nested) = theorem_machine
                                .nested_machines
                                .handles()
                                .filter_map(|item_handle| match syntax.items.item(item_handle) {
                                    Item::Machine(nested_machine) => Some(nested_machine),
                                    _ => None,
                                })
                                .find(|nested| nested.name.as_str(syntax) == callee_name)
                            && let Some(nested_state) = entry(syntax, nested)
                        {
                            let arg_handles = syntax.expressions.expression_handles(call.arguments);
                            let nested_params =
                                syntax.items.state_parameters(nested_state.parameters);
                            if nested_params.len() != arg_handles.len() {
                                Err(self.fail(
                                    "nested induction case argument count does not match parameters",
                                ))
                            } else {
                                let mut nested_env: Vec<(&'syntax str, TermHandle)> =
                                    Vec::with_capacity(nested_params.len());
                                let mut args_ok = true;
                                for (&param_h, &arg_h) in
                                    nested_params.iter().zip(arg_handles.iter())
                                {
                                    let param = syntax.items.state_parameter(param_h);
                                    if let Some(val) = self.lower_expr(arg_h, &case_env)? {
                                        nested_env.push((param.name.as_str(syntax), val));
                                    } else {
                                        args_ok = false;
                                        break;
                                    }
                                }
                                if args_ok {
                                    let (nested_citations, _) = self
                                        .lower_theorem_body_citations_with_self(
                                            nested_state,
                                            &nested_env,
                                            Some(&self_ind),
                                        )?;
                                    Ok(nested_citations)
                                } else {
                                    Err(self.fail(
                                        "unsupported nested induction case argument in quotient theorem",
                                    ))
                                }
                            }
                        } else {
                            self.lower_body_citation_call_with_self(
                                arm_expr,
                                &case_env,
                                Some(&self_ind),
                            )
                        }
                    } else {
                        Err(self
                            .fail("unsupported transition arm in quotient structural induction"))
                    }
                }
            };
            self.saved_fields = prev_saved;
            case_citations.extend(arm_result?);
            cases.push(LawCase {
                citations: case_citations,
                field_names,
                source: Some(arm.source_span),
                split: None,
            });
        }
        Ok(Some((subject_idx as u32, data_decl, cases)))
    }
}

fn collect_proof_callees_in_expr(
    context: &SideTableContext<'_>,
    expr_h: ExpressionHandle,
    out: &mut Vec<u32>,
) {
    if !expr_h.is_valid() {
        return;
    }
    let syntax = context.syntax;
    match syntax.expressions.expression(expr_h) {
        ExpressionNode::Call(call) => {
            if let Some(callee_sym) = call_target_machine_symbol(context, expr_h, call)
                && !out.contains(&callee_sym)
                && context.item_for_symbol(callee_sym).is_some_and(|item_h| {
                    matches!(syntax.items.item(item_h), Item::Machine(m)
                        if !m.boundary
                            && !m.bodyless
                            && has_proof_signature(m)
                            && entry(syntax, m)
                                .and_then(|s| proof_facts(syntax, m, s))
                                .is_some_and(|facts| {
                                    facts.iter().any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
                                }))
                })
            {
                out.push(callee_sym);
            }
            for &arg_h in syntax.expressions.expression_handles(call.arguments) {
                collect_proof_callees_in_expr(context, arg_h, out);
            }
        }
        ExpressionNode::StructLiteral(lit_h) => {
            let lit = syntax.expressions.struct_literal(*lit_h);
            for field in syntax.expressions.struct_fields(lit.fields) {
                collect_proof_callees_in_expr(context, field.value, out);
            }
        }
        ExpressionNode::Member(member_h) => {
            let member = syntax.expressions.member(*member_h);
            collect_proof_callees_in_expr(context, member.receiver, out);
        }
        ExpressionNode::Cast(cast_h) => {
            let cast = syntax.expressions.cast(*cast_h);
            collect_proof_callees_in_expr(context, cast.value, out);
        }
        ExpressionNode::Binary(bin) => {
            collect_proof_callees_in_expr(context, bin.left, out);
            collect_proof_callees_in_expr(context, bin.right, out);
        }
        ExpressionNode::Unary(unary) => {
            collect_proof_callees_in_expr(context, unary.operand, out);
        }
        ExpressionNode::Block(block) => {
            for &stmt_h in syntax.statements.block_statements(block.statements) {
                collect_proof_callees_in_stmt(context, stmt_h, out);
            }
            collect_proof_callees_in_expr(context, block.tail, out);
        }
        ExpressionNode::Match(match_expr) => {
            for &capture_h in syntax.expressions.match_captures(*match_expr) {
                let subj = syntax.expressions.match_subject(capture_h).subject;
                collect_proof_callees_in_expr(context, subj, out);
            }
            for arm in syntax.expressions.match_arms(match_expr.arms) {
                collect_proof_callees_in_expr(context, arm.value, out);
            }
        }
        ExpressionNode::Name { .. }
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::String(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
    }
}

fn collect_proof_callees_in_stmt(
    context: &SideTableContext<'_>,
    stmt_h: syntax_trees::statement::StatementHandle,
    out: &mut Vec<u32>,
) {
    let syntax = context.syntax;
    match syntax.statements.statement(stmt_h) {
        StatementNode::LocalData(local_h) => {
            let local = syntax.statements.local_data(*local_h);
            collect_proof_callees_in_expr(context, local.initial_value, out);
        }
        StatementNode::Call(call_stmt) => {
            collect_proof_callees_in_expr(context, call_stmt.expression, out);
        }
        StatementNode::Expression(expr) => {
            collect_proof_callees_in_expr(context, *expr, out);
        }
        StatementNode::Assignment(assign) => {
            collect_proof_callees_in_expr(context, assign.value, out);
        }
        StatementNode::ProofOutputBindingStatement(binding) => {
            collect_proof_callees_in_expr(context, binding.call, out);
        }
        StatementNode::Transition(trans_h) => {
            let trans = syntax.statements.transition(*trans_h);
            if let Some(expr_h) = syntax
                .statements
                .transition_target(trans.target)
                .expression()
            {
                collect_proof_callees_in_expr(context, expr_h, out);
            }
        }
        StatementNode::Dispatch(disp_h) => {
            let disp = syntax.statements.dispatch(*disp_h);
            for &subj_h in syntax.expressions.expression_handles(disp.subjects) {
                collect_proof_callees_in_expr(context, subj_h, out);
            }
            for arm in disp.arms.iter() {
                if let Some(expr_h) = syntax.statements.transition_target(arm.target).expression() {
                    collect_proof_callees_in_expr(context, expr_h, out);
                }
            }
        }
        StatementNode::Assembly(_)
        | StatementNode::RootBinding(_)
        | StatementNode::AssemblyFact(_)
        | StatementNode::AuthoredAssembly(_) => {}
    }
}

fn collect_machine_proof_callees(
    context: &SideTableContext<'_>,
    machine: &Machine,
    out: &mut Vec<u32>,
) {
    let syntax = context.syntax;
    for &state_h in syntax.items.state_handles(machine.states) {
        let state = syntax.items.state(state_h);
        for &stmt_h in syntax.items.statements(state.statements) {
            collect_proof_callees_in_stmt(context, stmt_h, out);
        }
    }
    for nested_h in machine.nested_machines.handles() {
        let Item::Machine(nested) = syntax.items.item(nested_h) else {
            continue;
        };
        collect_machine_proof_callees(context, nested, out);
    }
}

pub(super) fn append_quotient_induct_law(
    context: &SideTableContext<'_>,
    signature: &mut MathematicalSignature,
    machine: &Machine,
    owner: u32,
    id: MachineId,
) -> Checked<()> {
    if find_existing_law_statement(signature, owner).is_some() {
        return Ok(());
    }
    let syntax = context.syntax;
    let fail = |msg: &'static str| Unserved::Call(msg).at_machine(id);
    let state = entry(syntax, machine).ok_or_else(|| fail("invalid Quotient::induct machine"))?;
    let facts = proof_facts(syntax, machine, state)
        .ok_or_else(|| fail("Quotient::induct machine requires an ensures contract"))?;
    let Some(induct_expr) = find_induct_call_expr(context, state) else {
        // Direct quotient law (empty body or bodyful proof with citations):
        // lower its body citations into `LawProof::Direct` so Stage 06 proves or refuses it.
        let mut lowerer = Lowerer::new(context, signature, id);
        lowerer.ensure_quotient_scheme();
        lowerer
            .ensure_cited_theorem(owner)?
            .ok_or_else(|| fail("could not lower direct quotient law"))?;
        return Ok(());
    };
    let call = syntax
        .expressions
        .call_if_present(induct_expr)
        .ok_or_else(|| fail("invalid Quotient::induct call"))?;
    let induct_span = syntax.expressions.source_span(induct_expr);

    // 1. Validate static `<theorem>` argument eligibility.
    let static_args = static_args_of_call(syntax, call);
    if static_args.len() != 1 {
        return Err(fail(
            "Quotient::induct requires exactly one static theorem argument",
        ));
    }
    let theorem_sym = context
        .resolved
        .static_argument_symbol(context.dense_index, &static_args[0])
        .ok_or_else(|| fail("unresolved Quotient::induct theorem argument"))?
        .raw();
    if theorem_sym == owner
        || machine_transitively_calls(context, theorem_sym, owner, &mut Vec::new())
    {
        return Err(fail(
            "Quotient::induct cannot cite a circular or recursive theorem",
        ));
    }
    let theorem_item = context
        .item_for_symbol(theorem_sym)
        .ok_or_else(|| fail("Quotient::induct target must be a checked theorem machine"))?;
    let Item::Machine(theorem_machine) = syntax.items.item(theorem_item) else {
        return Err(fail(
            "Quotient::induct target must be a checked theorem machine",
        ));
    };
    if theorem_machine.boundary || theorem_machine.bodyless {
        return Err(fail(
            "Quotient::induct requires a checked, bodyful theorem (not a boundary or bodyless declaration)",
        ));
    }
    if !has_proof_signature(theorem_machine) {
        return Err(fail(
            "Quotient::induct target theorem must be pure and effect-free",
        ));
    }
    let theorem_state = entry(syntax, theorem_machine)
        .ok_or_else(|| fail("invalid Quotient::induct target theorem"))?;
    if !returns_unit(syntax, theorem_state) {
        return Err(fail("Quotient::induct target theorem must be resultless"));
    }

    // 2. Pair each `Quotient::induct::<theorem>(args...)` value argument against
    //    the corresponding formal of `<theorem>`.
    let call_args = syntax.expressions.expression_handles(call.arguments);
    let theorem_params = syntax.items.state_parameters(theorem_state.parameters);
    if call_args.len() != theorem_params.len() {
        return Err(fail(
            "Quotient::induct argument count does not match the cited theorem",
        ));
    }
    let outer_params = syntax.items.state_parameters(state.parameters);
    let outer_param_names: Vec<&str> = outer_params
        .iter()
        .map(|&h| syntax.items.state_parameter(h).name.as_str(syntax))
        .collect();

    let mut lowerer = Lowerer::new(context, signature, id);
    lowerer.ensure_quotient_scheme();

    let mut outer_formals = Vec::with_capacity(outer_params.len());
    let mut outer_formal_infos = Vec::with_capacity(outer_params.len());
    let mut outer_formal_syms: Vec<Option<u32>> = Vec::with_capacity(outer_params.len());
    for &param_h in outer_params {
        let param = syntax.items.state_parameter(param_h);
        if param.is_mutable {
            return Err(fail("Quotient::induct formal parameter cannot be mutable"));
        }
        let info = lowerer
            .lower_type_ref(param.type_reference)?
            .ok_or_else(|| fail("unsupported Quotient::induct formal type"))?;
        outer_formals.push(info.term(&mut lowerer.signature.arena));
        outer_formal_infos.push(info);
        outer_formal_syms.push(data_symbol(context, param.type_reference));
    }

    // Classify every citation argument: either a quotient formal paired with its
    // exact carrier formal in `theorem`, or a pass-through argument.
    enum PairedArg {
        QuotientPos(usize), // index into `positions`
        PassThrough(ExpressionHandle),
    }
    let mut positions: Vec<(u32, u32)> = Vec::new();
    let mut paired_args: Vec<PairedArg> = Vec::with_capacity(call_args.len());
    for (&arg_h, &t_param_h) in call_args.iter().zip(theorem_params.iter()) {
        let t_param = syntax.items.state_parameter(t_param_h);
        let t_param_sym = data_symbol(context, t_param.type_reference);
        let arg_data_sym = data_symbol_of_expression(context, arg_h);

        if let Some(q_sym) = arg_data_sym
            && let Some(carrier_sym) = quotient_carrier_symbol(context, q_sym)
            && t_param_sym == Some(carrier_sym)
        {
            // Must be an unambiguous formal of the enclosing machine!
            let Some(ident) = simple_ident(syntax, arg_h) else {
                return Err(fail(
                    "Quotient::induct quotient argument must name a formal parameter unambiguously",
                ));
            };
            let Some(formal_slot) = outer_param_names.iter().position(|&name| name == ident) else {
                return Err(fail(
                    "Quotient::induct quotient argument must name a formal parameter unambiguously",
                ));
            };
            let TypeInfo::Quotient(q_info) = &outer_formal_infos[formal_slot] else {
                return Err(fail(
                    "Quotient::induct formal parameter does not have a quotient type",
                ));
            };
            let pos_idx = if let Some(existing) = positions
                .iter()
                .position(|&(slot, _)| slot == formal_slot as u32)
            {
                existing
            } else {
                let idx = positions.len();
                positions.push((formal_slot as u32, q_info.decl));
                idx
            };
            paired_args.push(PairedArg::QuotientPos(pos_idx));
        } else if let Some(q_sym) = arg_data_sym
            && is_quotient_symbol(context, q_sym)
            && t_param_sym != Some(q_sym)
        {
            return Err(fail(
                "Quotient::induct theorem parameter does not match the quotient's exact carrier",
            ));
        } else {
            paired_args.push(PairedArg::PassThrough(arg_h));
        }
    }
    if positions.is_empty() {
        return Err(fail(
            "Quotient::induct requires at least one quotient argument paired with a carrier formal",
        ));
    }

    // 3. Lower the cited representative theorem.
    let theorem_stmts = lowerer
        .ensure_cited_theorem(theorem_sym)?
        .ok_or_else(|| fail("could not lower cited Quotient::induct theorem"))?;
    let [theorem_stmt] = theorem_stmts.as_slice() else {
        return Err(fail(
            "Quotient::induct cited theorem must have one unambiguous ensures goal",
        ));
    };
    let theorem_stmt = *theorem_stmt;

    // 4. Lower enclosing machine's `requires` premises and `ensures` goal.
    let n = outer_formals.len();
    let mut env: Vec<(&str, TermHandle)> = Vec::with_capacity(n);
    for (idx, &name) in outer_param_names.iter().enumerate() {
        env.push((name, lowerer.var_term(n - 1 - idx)));
    }
    let mut premises = Vec::new();
    let mut goal = None;
    let mut goal_expr = None;
    for &(ref kind, expr) in &facts {
        let prop = lowerer
            .lower_proposition(expr, &env)?
            .ok_or_else(|| fail("unsupported proposition in Quotient::induct contract"))?;
        match kind {
            CapabilityContractKind::Requires => premises.push(prop),
            CapabilityContractKind::Ensures => {
                if goal.is_some() {
                    return Err(fail(
                        "Quotient::induct machine must have one unambiguous ensures goal",
                    ));
                }
                goal = Some(prop);
                goal_expr = Some(expr);
            }
            CapabilityContractKind::EnsuresForResultCase { .. }
            | CapabilityContractKind::Crashes { .. }
            | CapabilityContractKind::CallbackDelegation { .. } => {
                return Err(fail(
                    "Quotient::induct machine supports only requires and ensures clauses",
                ));
            }
        }
    }
    let goal = goal.ok_or_else(|| fail("Quotient::induct machine has no ensures contract"))?;

    // 5. Build citation arguments under `names = [formal_0..formal_{n-1}, rep_0..rep_{k-1}]`.
    let k = positions.len();
    let mut script_env: Vec<(&str, TermHandle)> = Vec::with_capacity(n);
    for (idx, &name) in outer_param_names.iter().enumerate() {
        script_env.push((name, lowerer.var_term(n + k - 1 - idx)));
    }
    let mut citation_args = Vec::with_capacity(paired_args.len());
    for paired in paired_args {
        match paired {
            PairedArg::QuotientPos(pos_idx) => {
                citation_args.push(lowerer.var_term(k - 1 - pos_idx));
            }
            PairedArg::PassThrough(arg_h) => {
                let lowered = lowerer
                    .lower_expr(arg_h, &script_env)?
                    .ok_or_else(|| fail("unsupported pass-through argument in Quotient::induct"))?;
                citation_args.push(lowered);
            }
        }
    }

    // 6. Emit the law statement and `LawProof::QuotientInduction`.
    let stmt_ty = statement(lowerer.signature, &outer_formals, &premises, goal);
    let stmt_decl = lowerer.signature.declarations.len() as u32;
    let law_index = lowerer.signature.laws.len() as u32;
    let name: Box<str> = Box::from(machine.name.as_str(syntax));
    lowerer.signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Statement { law: law_index },
        name: name.clone(),
    });
    lowerer
        .signature
        .declarations
        .push(Declaration::assumption(0, stmt_ty));
    let formal_names: Vec<Box<str>> = outer_param_names
        .iter()
        .map(|&name| Box::from(name))
        .collect();
    lowerer.signature.laws.push(Law {
        machine: SymbolHandle::from_parts(owner, 1),
        clause: 0,
        statement: stmt_decl,
        formals: outer_formals,
        premises,
        goal,
        declared: None,
        proof: LawProof::QuotientInduction {
            positions,
            script: LawCase {
                citations: vec![Citation {
                    evidence: Evidence::Statement(theorem_stmt),
                    arguments: citation_args,
                    descent: None,
                }],
                field_names: Vec::new(),
                source: Some(induct_span),
                split: None,
            },
        },
        formal_names,
        machine_name: name,
        text: goal_expr
            .map(|expr| render_expr_text(syntax, expr))
            .unwrap_or_else(|| String::from("ensures"))
            .into_boxed_str(),
        source: Some(machine.name.source_span()),
    });
    Ok(())
}
