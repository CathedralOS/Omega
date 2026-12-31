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
use mathematical_kernel::{
    QUOTIENT_ELIM, QUOTIENT_ID_SYM, QUOTIENT_ID_TRANS, QUOTIENT_LIFT, QUOTIENT_LIFT_BETA,
    QUOTIENT_PROP_IS_SET, QUOTIENT_SET, QUOTIENT_TRANSPORT,
};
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

/// Returns true when `machine` is a pure, resultless, empty-bodied proof machine
/// taking at least one quotient-typed formal and stating an `ensures` clause
/// (so dropping a `Quotient::induct` citation cannot silently bypass checking).
pub(super) fn is_direct_quotient_law(context: &SideTableContext<'_>, machine: &Machine) -> bool {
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
    if !returns_unit(syntax, state) || !state.statements.is_empty() {
        return false;
    }
    let has_quotient_formal =
        syntax
            .items
            .state_parameters(state.parameters)
            .iter()
            .any(|&param_h| {
                let param = syntax.items.state_parameter(param_h);
                data_symbol(context, param.type_reference)
                    .is_some_and(|sym| is_quotient_symbol(context, sym))
            });
    if !has_quotient_formal {
        return false;
    }
    proof_facts(syntax, machine, state).is_some_and(|facts| {
        facts
            .iter()
            .any(|(kind, _)| *kind == CapabilityContractKind::Ensures)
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
struct QuotientInfo {
    decl: u32,
    reflexive_decl: u32,
    family: QuotientFamily,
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
        has_quotient_field: bool,
    },
    Integer {
        decl: u32,
    },
    Opaque {
        decl: u32,
    },
}

impl TypeInfo {
    fn term(&self, arena: &mut mathematical_kernel::TermArena) -> TermHandle {
        let decl = match self {
            Self::Quotient(info) => info.decl,
            Self::PlainData { decl, .. }
            | Self::Record { decl, .. }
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
            Self::Quotient(info) => {
                Some(
                    info.family
                        .law(&mut signature.arena, QUOTIENT_SET, Vec::new(), &[]),
                )
            }
            Self::PlainData { decl, shape, .. } => shape.is_set(&mut signature.arena, *decl),
            Self::Integer { decl } => proof_admission::SourceIntegerTheory::set_proof(
                &mut signature.arena,
                &signature.declarations,
                *decl,
            ),
            Self::Record { .. } | Self::Opaque { .. } => None,
        }
    }
}

struct LiftParamSpec {
    formal_index: usize,
    quotient: Option<QuotientInfo>,
    domain: TermHandle,
}

struct Lowerer<'a, 'syntax> {
    context: &'a SideTableContext<'syntax>,
    signature: &'a mut MathematicalSignature,
    machine_id: MachineId,
    quotients: Vec<(u32, QuotientInfo)>,
    functions: Vec<(u32, u32)>,
    predicates: Vec<(u32, u32)>,
    theorem_statements: Vec<(u32, u32)>,
    active_records: Vec<u32>,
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

    fn ensure_quotient_scheme(&mut self) {
        if self.signature.declarations.is_empty() {
            for declaration in quotient_scheme(&mut self.signature.arena) {
                self.signature.entries.push(SignatureEntry {
                    kind: SignatureEntryKind::Scheme,
                    name: Box::from(""),
                });
                self.signature.declarations.push(declaration);
            }
        }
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

    fn lower_type_ref(&mut self, type_ref: TypeReferenceHandle) -> Checked<Option<TypeInfo>> {
        if !type_ref.is_valid() {
            return Ok(None);
        }
        if let Some(sym) = data_symbol(self.context, type_ref) {
            return self.lower_data_symbol(sym);
        }
        if let Some(type_id) = self.context.type_reference_type(type_ref)
            && let Some(row) = self.context.typed.type_pool.row(type_id)
            && row.kind == TypeKind::Int
        {
            let Some(decl) = self.ensure_integer_carrier() else {
                return Ok(None);
            };
            return Ok(Some(TypeInfo::Integer { decl }));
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
                carrier,
                relation,
                laws: [_, reflexive_decl, _, _],
                ..
            } = &self.signature.entries[pos].kind
            {
                let carrier_decl = *carrier;
                let relation_decl = *relation;
                let reflexive_decl = *reflexive_decl;
                let carrier_ty = self.const_term(carrier_decl);
                let relation_ty = self.const_term(relation_decl);
                let info = QuotientInfo {
                    decl,
                    reflexive_decl,
                    family: QuotientFamily {
                        levels: [Level::Constant(0), Level::Constant(0)],
                        carrier: carrier_ty,
                        relation: relation_ty,
                    },
                };
                self.quotients.push((sym, info.clone()));
                return Ok(Some(TypeInfo::Quotient(info)));
            }
            if let SignatureEntryKind::Record { fields, .. } = &self.signature.entries[pos].kind {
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
                    field_count: fields.len(),
                    has_quotient_field,
                }));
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
            let members = self.context.syntax.items.data_members(def.members);
            let all_unit_variants = !members.is_empty()
                && members.iter().all(|member| {
                    if let DataMember::Variant(variant) = member {
                        variant.requires_facts.is_empty()
                            && self
                                .context
                                .syntax
                                .items
                                .data_payload_fields(variant.payload)
                                .is_empty()
                    } else {
                        false
                    }
                });
            if all_unit_variants
                && let Some(shape) = PlainData::new(vec![Vec::new(); members.len()])
            {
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
                            Box::from(case_name),
                        )
                    } else {
                        (SignatureEntryKind::Encoding { data }, Box::from(name))
                    };
                    self.signature
                        .entries
                        .push(SignatureEntry { kind, name: label });
                    self.signature.declarations.push(declaration);
                }
                return Ok(Some(TypeInfo::PlainData { decl: data, shape }));
            }
            // Plain non-generic unrefined record whose fields all lower cleanly
            // (e.g. `Complex { re: Real; im: Real; }`): declare as a tuple Record
            // so record literals and field projections reduce in the kernel.
            let is_plain_record = def.type_parameters.is_empty()
                && def.quotient.is_none()
                && def.requires_facts.is_empty()
                && !members.is_empty()
                && members
                    .iter()
                    .all(|member| matches!(member, DataMember::Field(_)))
                && !self.active_records.contains(&sym);
            if is_plain_record {
                self.active_records.push(sym);
                let mut field_tys = Vec::new();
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
                    let decl = self.signature.declarations.len() as u32;
                    let field_count = field_tys.len();
                    let type0 = self.type0();
                    let boxed_name: Box<str> = Box::from(name);
                    self.signature.entries.push(SignatureEntry {
                        kind: SignatureEntryKind::Record {
                            declaration: SymbolHandle::from_parts(sym, 1),
                            fields: field_tys,
                            strict_conditions: 0,
                            type_identity: boxed_name.clone(),
                        },
                        name: boxed_name,
                    });
                    self.signature.declarations.push(Declaration::definition(
                        0,
                        type0,
                        product_type,
                    ));
                    return Ok(Some(TypeInfo::Record {
                        decl,
                        field_count,
                        has_quotient_field,
                    }));
                }
            }
            // General refined/function-bearing record or opaque carrier (e.g.
            // `Regular` or `OpaqueTarget`): declare as an opaque carrier type
            // without assuming UIP / setness.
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
                carrier,
                relation,
                laws: [_, reflexive_decl, _, _],
                ..
            } = &self.signature.entries[pos].kind
        {
            let carrier_decl = *carrier;
            let relation_decl = *relation;
            let reflexive_decl = *reflexive_decl;
            let carrier_ty = self.const_term(carrier_decl);
            let relation_ty = self.const_term(relation_decl);
            let info = QuotientInfo {
                decl: pos as u32,
                reflexive_decl,
                family: QuotientFamily {
                    levels: [Level::Constant(0), Level::Constant(0)],
                    carrier: carrier_ty,
                    relation: relation_ty,
                },
            };
            self.quotients.push((quotient_sym, info.clone()));
            return Ok(Some(info));
        }
        self.ensure_quotient_scheme();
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
            | TypeInfo::Integer { decl }
            | TypeInfo::Opaque { decl } => *decl,
        };
        let carrier_ty = carrier_info.term(&mut self.signature.arena);

        // Verify the quotient selects a closed, bodyful `MereEquivalence` conformance.
        let Some(conf_sym) = self.context.resolved.quotient_equivalence(quotient_sym) else {
            return Err(self.fail("quotient must select a closed MereEquivalence conformance"));
        };
        let Some(conf_item) = self.context.item_for_symbol(conf_sym.raw()) else {
            return Err(self.fail("quotient must select a closed MereEquivalence conformance"));
        };
        let Item::Conformance(conformance) = syntax.items.item(conf_item) else {
            return Err(self.fail("quotient must select a closed MereEquivalence conformance"));
        };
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

        // Lower the selected relation `R : carrier_ty -> carrier_ty -> Type<0>`.
        let Some(rel_sym) = self.context.resolved.quotient_relation(quotient_sym) else {
            return Ok(None);
        };
        let rel_name = syntax
            .items
            .identifier_path_members(quotient_def.relation)
            .last()
            .map(|ident| ident.as_str(syntax))
            .unwrap_or("related");
        let type0 = self.type0();
        let rel_pi_inner = self.signature.arena.insert(Term::Pi {
            domain: carrier_ty,
            codomain: type0,
        });
        let rel_ty = self.signature.arena.insert(Term::Pi {
            domain: carrier_ty,
            codomain: rel_pi_inner,
        });
        let mut rel_is_box_squash = false;
        let mut rel_is_transparent_id_on_set = false;
        let rel_handle = SymbolHandle::from_parts(rel_sym.raw(), 1);
        let existing_rel =
            self.predicates
                .iter()
                .find(|(s, _)| *s == rel_sym.raw())
                .map(|&(_, decl)| decl)
                .or_else(|| {
                    self.signature.entries.iter().position(|entry| {
                    matches!(
                        &entry.kind,
                        SignatureEntryKind::Function { machine, .. } if *machine == rel_handle
                    )
                })
                .map(|pos| pos as u32)
                });
        let relation_decl = if let Some(existing) = existing_rel {
            if let Some(decl) = self.signature.declarations.get(existing as usize)
                && let Some(outer_body) = decl.body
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
                        Some(SignatureEntryKind::Data { .. } | SignatureEntryKind::Quotient { .. })
                    )
                {
                    rel_is_transparent_id_on_set = true;
                }
            }
            existing
        } else {
            let mut body_opt = None;
            if let Some((_, math_handle)) = self
                .context
                .resolved
                .mathematical_definitions
                .iter()
                .find(|(sym, _)| *sym == rel_sym)
            {
                let math_def = syntax.root_mathematical_definition(*math_handle);
                if let MathematicalDefinitionBody::Definition(body_expr) = math_def.body {
                    let param_handles = syntax.items.mathematical_parameters(math_def.parameters);
                    if param_handles.len() == 2 {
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
                        if let Some(lowered_body) = self.lower_proposition(body_expr, &env)? {
                            if matches!(self.signature.arena.get(lowered_body), Term::Box { .. }) {
                                rel_is_box_squash = true;
                            } else if let Term::Id { ty: id_ty, .. } =
                                self.signature.arena.get(lowered_body)
                            {
                                // Check whether the Id carrier is a set (plain data / integer / quotient).
                                if let Term::Constant { declaration, .. } =
                                    self.signature.arena.get(id_ty)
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
                            let inner_lam = self.signature.arena.insert(Term::Lambda {
                                domain: carrier_ty,
                                body: lowered_body,
                            });
                            let outer_lam = self.signature.arena.insert(Term::Lambda {
                                domain: carrier_ty,
                                body: inner_lam,
                            });
                            body_opt = Some(outer_lam);
                        }
                    }
                }
            }
            let decl = self.signature.declarations.len() as u32;
            self.signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Function {
                    machine: SymbolHandle::from_parts(rel_sym.raw(), 1),
                    cases: None,
                },
                name: Box::from(rel_name),
            });
            match body_opt {
                Some(body) => self
                    .signature
                    .declarations
                    .push(Declaration::definition(0, rel_ty, body)),
                None => self
                    .signature
                    .declarations
                    .push(Declaration::assumption(0, rel_ty)),
            }
            self.predicates.push((rel_sym.raw(), decl));
            decl
        };
        let relation_ty = self.const_term(relation_decl);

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

        let family = QuotientFamily {
            levels: [Level::Constant(0), Level::Constant(0)],
            carrier: carrier_ty,
            relation: relation_ty,
        };
        let quotient_body = family.quotient(&mut self.signature.arena);
        let quotient_decl = self.signature.declarations.len() as u32;
        self.signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Quotient {
                declaration: SymbolHandle::from_parts(quotient_sym, 1),
                carrier: carrier_decl,
                relation: relation_decl,
                laws: [prop_stmt, refl_stmt, sym_stmt, trans_stmt],
                type_identity: Box::from(quotient_name),
            },
            name: Box::from(quotient_name),
        });
        self.signature
            .declarations
            .push(Declaration::definition(0, type0, quotient_body));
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
        if let Some((op_sym, respects_sym, call_args)) = lift_or_define_call(self.context, machine)
        {
            return self.ensure_lifted_function(sym, machine, op_sym, respects_sym, &call_args);
        }
        let Some(state) = entry(syntax, machine) else {
            return Ok(None);
        };
        let Some(ret_info) = self.lower_type_ref(state.return_type)? else {
            return Ok(None);
        };
        let param_handles = syntax.items.state_parameters(state.parameters);
        let mut param_domains = Vec::with_capacity(param_handles.len());
        let mut param_names = Vec::with_capacity(param_handles.len());
        for &param_h in param_handles {
            let param = syntax.items.state_parameter(param_h);
            let Some(p_info) = self.lower_type_ref(param.type_reference)? else {
                return Ok(None);
            };
            param_domains.push(p_info.term(&mut self.signature.arena));
            param_names.push(param.name.as_str(syntax));
        }
        let mut fn_ty = ret_info.term(&mut self.signature.arena);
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
            .is_some_and(|existing| self.signature.arena.structurally_equal(existing.ty, fn_ty))
        {
            let decl = pos as u32;
            self.functions.push((sym, decl));
            return Ok(Some(decl));
        }
        let keep_record_constructor_symbolic = matches!(
            ret_info,
            TypeInfo::Record {
                has_quotient_field: false,
                ..
            }
        );
        let transparent_body = if let &[stmt_h] = syntax.items.statements(state.statements)
            && let Some(body_expr) = statement_expression(syntax, stmt_h)
            && !machine_is_self_recursive(self.context, sym)
            && !(keep_record_constructor_symbolic
                && matches!(
                    syntax.expressions.expression(body_expr),
                    ExpressionNode::StructLiteral(_)
                )) {
            let count = param_names.len();
            let env: Vec<(&str, TermHandle)> = param_names
                .iter()
                .enumerate()
                .map(|(idx, &name)| (name, self.var_term(count - 1 - idx)))
                .collect();
            if let Some(mut body) = self.lower_expr(body_expr, &env)? {
                for &domain in param_domains.iter().rev() {
                    body = self.signature.arena.insert(Term::Lambda { domain, body });
                }
                Some(body)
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

        // Lower representative operation `op_sym`.
        let Some(op_decl) = self.ensure_function(op_sym)? else {
            return Ok(None);
        };
        let op_const = self.const_term(op_decl);

        // Emit congruence proof entry `respects_decl` (`SignatureEntryKind::Proof`):
        // takes:
        //   - for each quotient formal `q_j` (in order): `a_j : A_j`, `b_j : A_j`
        //   - for each non-quotient formal `p` (in order): `v_p : T_p`
        //   - for each quotient formal `q_j` (in order): `r_j : R_j a_j b_j`
        // returns:
        //   - `R_ret (op lefts) (op rights)` if `Ret` is a quotient
        //   - `Id Ret (op lefts) (op rights)` otherwise.
        let non_quotient_formals: Vec<usize> = lift_params
            .iter()
            .filter(|spec| spec.quotient.is_none())
            .map(|spec| spec.formal_index)
            .collect();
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
            let rel_ab = self.signature.arena.apply_arguments(rel, &[a_var, b_var]);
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
            Some(ret_q) => self
                .signature
                .arena
                .apply_arguments(ret_q.family.relation, &[op_left, op_right]),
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

        // Emit hoisted $O(k)$ level functions (`SignatureEntryKind::Function`,
        // transparent to `lift_points`) and per-level respect proofs
        // (`SignatureEntryKind::Proof`, kernel-checked and opaque to `normal`),
        // avoiding exponential term duplication for $k \ge 3$ quotient inputs.
        let level_0_decl = self.emit_hoisted_lift(
            &lift_params,
            &quotient_formals,
            &non_quotient_formals,
            &arg_to_formal,
            op_const,
            respects_decl,
            ret_ty,
            ret_set_proof,
            ret_quotient.as_ref(),
            machine.name.as_str(syntax),
        );
        let m = lift_params.len();
        let mut level_0_args = Vec::with_capacity(m);
        for &nf in &non_quotient_formals {
            level_0_args.push(self.var_term(m - 1 - nf));
        }
        for &qf in &quotient_formals {
            level_0_args.push(self.var_term(m - 1 - qf));
        }
        let level_0_const = self.const_term(level_0_decl);
        let mut full_body = self
            .signature
            .arena
            .apply_arguments(level_0_const, &level_0_args);
        let mut full_ty = ret_ty;
        for spec in lift_params.iter().rev() {
            full_body = self.signature.arena.insert(Term::Lambda {
                domain: spec.domain,
                body: full_body,
            });
            full_ty = self.signature.arena.insert(Term::Pi {
                domain: spec.domain,
                codomain: full_ty,
            });
        }

        let decl = self.signature.declarations.len() as u32;
        self.signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(sym, 1),
                cases: None,
            },
            name: Box::from(machine.name.as_str(syntax)),
        });
        self.signature
            .declarations
            .push(Declaration::definition(0, full_ty, full_body));
        self.functions.push((sym, decl));
        Ok(Some(decl))
    }

    /// Emits hoisted per-level lift declarations `level_decls[k..=0]` and
    /// opaque proof declarations `respect_decls[k-1..=0]` bottom-up, returning
    /// `level_decls[0]`.
    #[allow(clippy::too_many_arguments)]
    fn emit_hoisted_lift(
        &mut self,
        lift_params: &[LiftParamSpec],
        quotient_formals: &[usize],
        non_quotient_formals: &[usize],
        arg_to_formal: &[usize],
        op_const: TermHandle,
        respects_decl: u32,
        ret_ty: TermHandle,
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
            let mut op_args = Vec::with_capacity(arg_to_formal.len());
            for &formal_idx in arg_to_formal {
                if let Some(j) = quotient_formals.iter().position(|&qf| qf == formal_idx) {
                    op_args.push(self.var_term(total - 1 - j));
                } else {
                    let nj = non_quotient_formals
                        .iter()
                        .position(|&nf| nf == formal_idx)
                        .expect("non-quotient formal");
                    op_args.push(self.var_term(total - 1 - (k + nj)));
                }
            }
            let applied = self.signature.arena.apply_arguments(op_const, &op_args);
            let mut body = match ret_quotient {
                Some(ret_q) => ret_q.family.project(&mut self.signature.arena, applied),
                None => applied,
            };
            let mut ty = ret_ty;
            let mut domains = Vec::with_capacity(total);
            for qi in &q_infos {
                domains.push(qi.family.carrier);
            }
            domains.extend_from_slice(&non_q_domains);
            for &domain in domains.iter().rev() {
                body = self.signature.arena.insert(Term::Lambda { domain, body });
                ty = self.signature.arena.insert(Term::Pi {
                    domain,
                    codomain: ty,
                });
            }
            let decl = self.signature.declarations.len() as u32;
            self.signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Function {
                    machine: SymbolHandle::from_parts(0, 1),
                    cases: None,
                },
                name: format!("{base_name}::lift_base").into_boxed_str(),
            });
            self.signature
                .declarations
                .push(Declaration::definition(0, ty, body));
            level_decls[k] = decl;
        }

        // 2. Step `d` from `k - 1` down to `0`: emit opaque `respect_decls[d]`
        //    and transparent `level_decls[d]`.
        for d in (0..k).rev() {
            // (A) `respect_decls[d]`:
            //     binders: `a_0..a_{d-1}`, `w_0..w_{u-1}`, `x: A_d`, `y: A_d`,
            //     `r: R_d x y`, `z_{d+1}..z_{k-1}` (total `k + u + 2`).
            let p_total = k + u + 2;
            let mut left_rep_slots: Vec<usize> = (0..d).collect();
            left_rep_slots.push(d + u);
            let mut right_rep_slots: Vec<usize> = (0..d).collect();
            right_rep_slots.push(d + u + 1);
            let non_q_slots: Vec<usize> = (d..d + u).collect();
            let rel_slot = d + u + 2;
            let rem_q_slots: Vec<usize> = (d + u + 3..p_total).collect();

            let mut resp_body = self.prove_hoisted_respect(
                &q_infos,
                &level_decls,
                &respect_decls,
                quotient_formals,
                non_quotient_formals,
                arg_to_formal,
                op_const,
                respects_decl,
                ret_ty,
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
            let lvl_next_const = self.const_term(level_decls[d + 1]);
            let lhs = self.apply_level_at(
                lvl_next_const,
                p_total,
                &left_rep_slots,
                &non_q_slots,
                &rem_q_slots,
            );
            let rhs = self.apply_level_at(
                lvl_next_const,
                p_total,
                &right_rep_slots,
                &non_q_slots,
                &rem_q_slots,
            );
            let mut resp_ty = self.signature.arena.insert(Term::Id {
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
            let x_for_r = self.var_term(1);
            let y_for_r = self.var_term(0);
            let rel_xy = self
                .signature
                .arena
                .apply_arguments(q_infos[d].family.relation, &[x_for_r, y_for_r]);
            resp_domains.push(rel_xy);
            for qi in &q_infos[d + 1..] {
                resp_domains.push(self.const_term(qi.decl));
            }
            for &domain in resp_domains.iter().rev() {
                resp_body = self.signature.arena.insert(Term::Lambda {
                    domain,
                    body: resp_body,
                });
                resp_ty = self.signature.arena.insert(Term::Pi {
                    domain,
                    codomain: resp_ty,
                });
            }
            let resp_decl = self.signature.declarations.len() as u32;
            self.signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Proof {
                    machine: SymbolHandle::from_parts(0, 1),
                },
                name: format!("{base_name}::lift_respect_{d}").into_boxed_str(),
            });
            self.signature
                .declarations
                .push(Declaration::definition(0, resp_ty, resp_body));
            respect_decls[d] = resp_decl;

            // (B) `level_decls[d]`:
            //     binders: `a_0..a_{d-1}`, `w_0..w_{u-1}`, `z_d`, `z_{d+1}..z_{k-1}` (total `k + u`).
            let l_total = k + u;
            let cur_reps: Vec<usize> = (0..d).collect();
            let cur_non_q: Vec<usize> = (d..d + u).collect();
            let cur_z_slot = d + u;
            let cur_rem_q: Vec<usize> = (d + u + 1..l_total).collect();

            let (fn_on_rep, resp_fn) = self.build_level_lift_pair(
                &q_infos[d],
                level_decls[d + 1],
                respect_decls[d],
                l_total,
                &cur_reps,
                &cur_non_q,
                &cur_rem_q,
            );
            let z_subject = self.var_term(l_total - 1 - cur_z_slot);
            let mut lvl_body = q_infos[d].family.law(
                &mut self.signature.arena,
                QUOTIENT_LIFT,
                vec![Level::Constant(0)],
                &[ret_ty, ret_set_proof, fn_on_rep, resp_fn, z_subject],
            );
            let mut lvl_ty = ret_ty;
            let mut lvl_domains = Vec::with_capacity(l_total);
            for qi in &q_infos[..d] {
                lvl_domains.push(qi.family.carrier);
            }
            lvl_domains.extend_from_slice(&non_q_domains);
            for qi in &q_infos[d..] {
                lvl_domains.push(self.const_term(qi.decl));
            }
            for &domain in lvl_domains.iter().rev() {
                lvl_body = self.signature.arena.insert(Term::Lambda {
                    domain,
                    body: lvl_body,
                });
                lvl_ty = self.signature.arena.insert(Term::Pi {
                    domain,
                    codomain: lvl_ty,
                });
            }
            let lvl_decl = self.signature.declarations.len() as u32;
            self.signature.entries.push(SignatureEntry {
                kind: SignatureEntryKind::Function {
                    machine: SymbolHandle::from_parts(0, 1),
                    cases: None,
                },
                name: format!("{base_name}::lift_level_{d}").into_boxed_str(),
            });
            self.signature
                .declarations
                .push(Declaration::definition(0, lvl_ty, lvl_body));
            level_decls[d] = lvl_decl;
        }
        level_decls[0]
    }

    fn apply_level_at(
        &mut self,
        level_const: TermHandle,
        depth: usize,
        rep_slots: &[usize],
        non_q_slots: &[usize],
        rem_q_slots: &[usize],
    ) -> TermHandle {
        let mut args = Vec::with_capacity(rep_slots.len() + non_q_slots.len() + rem_q_slots.len());
        for &slot in rep_slots {
            args.push(self.var_term(depth - 1 - slot));
        }
        for &slot in non_q_slots {
            args.push(self.var_term(depth - 1 - slot));
        }
        for &slot in rem_q_slots {
            args.push(self.var_term(depth - 1 - slot));
        }
        self.signature.arena.apply_arguments(level_const, &args)
    }

    /// Builds `(fn_on_rep, resp_fn)` for `QUOTIENT_LIFT` at level `j` in an
    /// environment of `depth` binders using O(1) calls to `level_next_decl`
    /// and `respect_j_decl`.
    #[allow(clippy::too_many_arguments)]
    fn build_level_lift_pair(
        &mut self,
        q_info: &QuotientInfo,
        level_next_decl: u32,
        respect_j_decl: u32,
        depth: usize,
        rep_slots: &[usize],
        non_q_slots: &[usize],
        rem_tail_slots: &[usize],
    ) -> (TermHandle, TermHandle) {
        let next_const = self.const_term(level_next_decl);
        let resp_const = self.const_term(respect_j_decl);

        // `fn_on_rep = λ(x: A_j). level_next(reps..., x, non_q..., rem_tail...)`
        let fn_depth = depth + 1;
        let mut fn_reps = rep_slots.to_vec();
        fn_reps.push(depth);
        let fn_body =
            self.apply_level_at(next_const, fn_depth, &fn_reps, non_q_slots, rem_tail_slots);
        let fn_on_rep = self.signature.arena.insert(Term::Lambda {
            domain: q_info.family.carrier,
            body: fn_body,
        });

        // `resp_fn = λ(x: A_j) (y: A_j) (r: R_j x y). respect_j(reps..., non_q..., x, y, r, rem_tail...)`
        let r_depth = depth + 3;
        let mut r_args =
            Vec::with_capacity(rep_slots.len() + non_q_slots.len() + 3 + rem_tail_slots.len());
        for &slot in rep_slots {
            r_args.push(self.var_term(r_depth - 1 - slot));
        }
        for &slot in non_q_slots {
            r_args.push(self.var_term(r_depth - 1 - slot));
        }
        r_args.push(self.var_term(2)); // x
        r_args.push(self.var_term(1)); // y
        r_args.push(self.var_term(0)); // r
        for &slot in rem_tail_slots {
            r_args.push(self.var_term(r_depth - 1 - slot));
        }
        let r_body = self.signature.arena.apply_arguments(resp_const, &r_args);
        let x_for_r = self.var_term(1);
        let y_for_r = self.var_term(0);
        let rel_xy = self
            .signature
            .arena
            .apply_arguments(q_info.family.relation, &[x_for_r, y_for_r]);
        let r_lam_r = self.signature.arena.insert(Term::Lambda {
            domain: rel_xy,
            body: r_body,
        });
        let r_lam_y = self.signature.arena.insert(Term::Lambda {
            domain: q_info.family.carrier,
            body: r_lam_r,
        });
        let resp_fn = self.signature.arena.insert(Term::Lambda {
            domain: q_info.family.carrier,
            body: r_lam_y,
        });
        (fn_on_rep, resp_fn)
    }

    /// Recursively proves `Id Ret (level[j](left_reps, non_q, rem_q)) (level[j](right_reps, non_q, rem_q))`
    /// in O(k - j) size by peeling each remaining `rem_q` argument via
    /// `QUOTIENT_ELIM` + `QUOTIENT_LIFT_BETA` + `QUOTIENT_PROP_IS_SET` (no funext, no UIP).
    #[allow(clippy::too_many_arguments)]
    fn prove_hoisted_respect(
        &mut self,
        q_infos: &[QuotientInfo],
        level_decls: &[u32],
        respect_decls: &[u32],
        quotient_formals: &[usize],
        non_quotient_formals: &[usize],
        arg_to_formal: &[usize],
        op_const: TermHandle,
        respects_decl: u32,
        ret_ty: TermHandle,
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
            // All `k` quotient positions are now representatives; apply `respects_decl`.
            let mut resp_args = Vec::with_capacity(3 * k + non_q_slots.len());
            for j in 0..k {
                resp_args.push(self.var_term(depth - 1 - left_rep_slots[j]));
                resp_args.push(self.var_term(depth - 1 - right_rep_slots[j]));
            }
            for &slot in non_q_slots {
                resp_args.push(self.var_term(depth - 1 - slot));
            }
            for j in 0..k {
                if j == diff_level {
                    resp_args.push(self.var_term(depth - 1 - rel_slot));
                } else {
                    let refl = self.const_term(q_infos[j].reflexive_decl);
                    let rep_var = self.var_term(depth - 1 - left_rep_slots[j]);
                    resp_args.push(self.signature.arena.apply_arguments(refl, &[rep_var]));
                }
            }
            let resp_const = self.const_term(respects_decl);
            let resp_app = self.signature.arena.apply_arguments(resp_const, &resp_args);
            return match ret_quotient {
                Some(ret_q) => {
                    let mut op_l_args = Vec::with_capacity(arg_to_formal.len());
                    let mut op_r_args = Vec::with_capacity(arg_to_formal.len());
                    for &formal_idx in arg_to_formal {
                        if let Some(j) = quotient_formals.iter().position(|&qf| qf == formal_idx) {
                            op_l_args.push(self.var_term(depth - 1 - left_rep_slots[j]));
                            op_r_args.push(self.var_term(depth - 1 - right_rep_slots[j]));
                        } else {
                            let nj = non_quotient_formals
                                .iter()
                                .position(|&nf| nf == formal_idx)
                                .expect("non-quotient formal");
                            let v = self.var_term(depth - 1 - non_q_slots[nj]);
                            op_l_args.push(v);
                            op_r_args.push(v);
                        }
                    }
                    let op_l = self.signature.arena.apply_arguments(op_const, &op_l_args);
                    let op_r = self.signature.arena.apply_arguments(op_const, &op_r_args);
                    ret_q
                        .family
                        .sound(&mut self.signature.arena, op_l, op_r, resp_app)
                }
                None => resp_app,
            };
        }

        let j = peel_level;
        let qj = &q_infos[j];
        let z_slot = rem_q_slots[0];
        let rem_tail = &rem_q_slots[1..];
        let lvl_j_const = self.const_term(level_decls[j]);
        let lvl_next_const = self.const_term(level_decls[j + 1]);
        let qj_ty = self.const_term(qj.decl);

        // Motive `λ(z: Q_j). Id Ret (level[j](left_reps, non_q, z, rem_tail)) (level[j](right_reps, non_q, z, rem_tail))`.
        let m_depth = depth + 1;
        let mut m_rem_q = Vec::with_capacity(rem_q_slots.len());
        m_rem_q.push(depth); // z at slot `depth`
        m_rem_q.extend_from_slice(rem_tail);
        let m_left =
            self.apply_level_at(lvl_j_const, m_depth, left_rep_slots, non_q_slots, &m_rem_q);
        let m_right =
            self.apply_level_at(lvl_j_const, m_depth, right_rep_slots, non_q_slots, &m_rem_q);
        let motive_body = self.signature.arena.insert(Term::Id {
            ty: ret_ty,
            left: m_left,
            right: m_right,
        });
        let motive = self.signature.arena.insert(Term::Lambda {
            domain: qj_ty,
            body: motive_body,
        });

        // Sets: `λ(z: Q_j). QUOTIENT_PROP_IS_SET (Id Ret (lvl_l z) (lvl_r z)) (ret_set_proof (lvl_l z) (lvl_r z))`.
        let is_mere_m = self
            .signature
            .arena
            .apply_arguments(ret_set_proof, &[m_left, m_right]);
        let sets_body = qj.family.identity_law(
            &mut self.signature.arena,
            QUOTIENT_PROP_IS_SET,
            Level::Constant(0),
            &[motive_body, is_mere_m],
        );
        let sets = self.signature.arena.insert(Term::Lambda {
            domain: qj_ty,
            body: sets_body,
        });

        // `on_rep = λ(s: A_j). trans (beta_l) (trans inner (sym beta_r))`.
        let s_depth = depth + 1;
        let mut next_left_reps = left_rep_slots.to_vec();
        next_left_reps.push(depth);
        let mut next_right_reps = right_rep_slots.to_vec();
        next_right_reps.push(depth);
        let inner = self.prove_hoisted_respect(
            q_infos,
            level_decls,
            respect_decls,
            quotient_formals,
            non_quotient_formals,
            arg_to_formal,
            op_const,
            respects_decl,
            ret_ty,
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
        let (f_left, r_left) = self.build_level_lift_pair(
            qj,
            level_decls[j + 1],
            respect_decls[j],
            s_depth,
            left_rep_slots,
            non_q_slots,
            rem_tail,
        );
        let (f_right, r_right) = self.build_level_lift_pair(
            qj,
            level_decls[j + 1],
            respect_decls[j],
            s_depth,
            right_rep_slots,
            non_q_slots,
            rem_tail,
        );
        let s_var = self.var_term(0);
        let proj_s = qj.family.project(&mut self.signature.arena, s_var);
        let mut lvl_l_proj_args =
            Vec::with_capacity(left_rep_slots.len() + non_q_slots.len() + rem_q_slots.len());
        for &slot in left_rep_slots {
            lvl_l_proj_args.push(self.var_term(s_depth - 1 - slot));
        }
        for &slot in non_q_slots {
            lvl_l_proj_args.push(self.var_term(s_depth - 1 - slot));
        }
        lvl_l_proj_args.push(proj_s);
        for &slot in rem_tail {
            lvl_l_proj_args.push(self.var_term(s_depth - 1 - slot));
        }
        let lvl_l_proj_s = self
            .signature
            .arena
            .apply_arguments(lvl_j_const, &lvl_l_proj_args);
        let mut lvl_r_proj_args =
            Vec::with_capacity(right_rep_slots.len() + non_q_slots.len() + rem_q_slots.len());
        for &slot in right_rep_slots {
            lvl_r_proj_args.push(self.var_term(s_depth - 1 - slot));
        }
        for &slot in non_q_slots {
            lvl_r_proj_args.push(self.var_term(s_depth - 1 - slot));
        }
        lvl_r_proj_args.push(proj_s);
        for &slot in rem_tail {
            lvl_r_proj_args.push(self.var_term(s_depth - 1 - slot));
        }
        let lvl_r_proj_s = self
            .signature
            .arena
            .apply_arguments(lvl_j_const, &lvl_r_proj_args);
        let next_l_s = self.apply_level_at(
            lvl_next_const,
            s_depth,
            &next_left_reps,
            non_q_slots,
            rem_tail,
        );
        let next_r_s = self.apply_level_at(
            lvl_next_const,
            s_depth,
            &next_right_reps,
            non_q_slots,
            rem_tail,
        );
        let beta_l = qj.family.law(
            &mut self.signature.arena,
            QUOTIENT_LIFT_BETA,
            vec![Level::Constant(0)],
            &[ret_ty, ret_set_proof, f_left, r_left, s_var],
        );
        let beta_r = qj.family.law(
            &mut self.signature.arena,
            QUOTIENT_LIFT_BETA,
            vec![Level::Constant(0)],
            &[ret_ty, ret_set_proof, f_right, r_right, s_var],
        );
        let sym_r = qj.family.identity_law(
            &mut self.signature.arena,
            QUOTIENT_ID_SYM,
            Level::Constant(0),
            &[ret_ty, lvl_r_proj_s, next_r_s, beta_r],
        );
        let mid_to_r = qj.family.identity_law(
            &mut self.signature.arena,
            QUOTIENT_ID_TRANS,
            Level::Constant(0),
            &[ret_ty, next_l_s, next_r_s, lvl_r_proj_s, inner, sym_r],
        );
        let on_rep_body = qj.family.identity_law(
            &mut self.signature.arena,
            QUOTIENT_ID_TRANS,
            Level::Constant(0),
            &[
                ret_ty,
                lvl_l_proj_s,
                next_l_s,
                lvl_r_proj_s,
                beta_l,
                mid_to_r,
            ],
        );
        let on_rep = self.signature.arena.insert(Term::Lambda {
            domain: qj.family.carrier,
            body: on_rep_body,
        });

        // Coherence: `λ(u: A_j) (v: A_j) (rv: R_j u v). ret_set_proof (lvl_l (proj v)) (lvl_r (proj v)) (transport motive u v rv (on_rep u)) (on_rep v)`.
        let c_depth = depth + 3;
        let u_var = self.var_term(2);
        let v_var = self.var_term(1);
        let rv_var = self.var_term(0);
        let proj_v = qj.family.project(&mut self.signature.arena, v_var);
        let motive_3 = shift(&mut self.signature.arena, motive, 0, 3);
        let on_rep_3 = shift(&mut self.signature.arena, on_rep, 0, 3);
        let mut lvl_l_pv_args =
            Vec::with_capacity(left_rep_slots.len() + non_q_slots.len() + rem_q_slots.len());
        for &slot in left_rep_slots {
            lvl_l_pv_args.push(self.var_term(c_depth - 1 - slot));
        }
        for &slot in non_q_slots {
            lvl_l_pv_args.push(self.var_term(c_depth - 1 - slot));
        }
        lvl_l_pv_args.push(proj_v);
        for &slot in rem_tail {
            lvl_l_pv_args.push(self.var_term(c_depth - 1 - slot));
        }
        let lvl_l_pv = self
            .signature
            .arena
            .apply_arguments(lvl_j_const, &lvl_l_pv_args);
        let mut lvl_r_pv_args =
            Vec::with_capacity(right_rep_slots.len() + non_q_slots.len() + rem_q_slots.len());
        for &slot in right_rep_slots {
            lvl_r_pv_args.push(self.var_term(c_depth - 1 - slot));
        }
        for &slot in non_q_slots {
            lvl_r_pv_args.push(self.var_term(c_depth - 1 - slot));
        }
        lvl_r_pv_args.push(proj_v);
        for &slot in rem_tail {
            lvl_r_pv_args.push(self.var_term(c_depth - 1 - slot));
        }
        let lvl_r_pv = self
            .signature
            .arena
            .apply_arguments(lvl_j_const, &lvl_r_pv_args);
        let d_u = self.signature.arena.apply_arguments(on_rep_3, &[u_var]);
        let d_v = self.signature.arena.apply_arguments(on_rep_3, &[v_var]);
        let transported = qj.family.law(
            &mut self.signature.arena,
            QUOTIENT_TRANSPORT,
            vec![Level::Constant(0)],
            &[motive_3, u_var, v_var, rv_var, d_u],
        );
        let coh_body = self
            .signature
            .arena
            .apply_arguments(ret_set_proof, &[lvl_l_pv, lvl_r_pv, transported, d_v]);
        let u_for_r = self.var_term(1);
        let v_for_r = self.var_term(0);
        let rel_uv = self
            .signature
            .arena
            .apply_arguments(qj.family.relation, &[u_for_r, v_for_r]);
        let coh_r = self.signature.arena.insert(Term::Lambda {
            domain: rel_uv,
            body: coh_body,
        });
        let coh_v = self.signature.arena.insert(Term::Lambda {
            domain: qj.family.carrier,
            body: coh_r,
        });
        let coherence = self.signature.arena.insert(Term::Lambda {
            domain: qj.family.carrier,
            body: coh_v,
        });

        let subject = self.var_term(depth - 1 - z_slot);
        qj.family.law(
            &mut self.signature.arena,
            QUOTIENT_ELIM,
            vec![Level::Constant(0)],
            &[motive, sets, on_rep, coherence, subject],
        )
    }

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
                let Some(callee_sym) = call_target_machine_symbol(self.context, expr, call) else {
                    return Ok(None);
                };
                let Some(fn_decl) = self.ensure_function(callee_sym)? else {
                    return Ok(None);
                };
                let mut args = Vec::new();
                for &arg_h in syntax.expressions.expression_handles(call.arguments) {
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
                            let variant_name = lit.constructor_name.as_str(syntax);
                            if let Some(case_idx) = members.iter().position(|member| match member {
                                DataMember::Variant(v) => v.name.as_str(syntax) == variant_name,
                                _ => false,
                            }) {
                                let mut arg_terms = Vec::with_capacity(lit_fields.len());
                                for field in lit_fields {
                                    let Some(val) = self.lower_expr(field.value, env)? else {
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
                        TypeInfo::Record { field_count, .. } => {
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
                                return Ok(Some(tuple_term));
                            }
                        }
                        TypeInfo::Quotient(_)
                        | TypeInfo::Integer { .. }
                        | TypeInfo::Opaque { .. } => {}
                    }
                }
                Ok(None)
            }
            ExpressionNode::Member(member_h) => {
                let member_expr = syntax.expressions.member(*member_h);
                if let Some(recv_sym) =
                    data_symbol_of_expression(self.context, member_expr.receiver)
                    && let Some(TypeInfo::Record { field_count, .. }) =
                        self.lower_data_symbol(recv_sym)?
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
                    if let Some(index) = field_idx
                        && index < field_count
                        && let Some(recv_term) = self.lower_expr(member_expr.receiver, env)?
                    {
                        return Ok(Some(self.signature.arena.tuple_component(
                            recv_term,
                            index,
                            field_count,
                        )));
                    }
                }
                Ok(None)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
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
        let decl = self.signature.declarations.len() as u32;
        self.signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Function {
                machine: SymbolHandle::from_parts(pred_sym, 1),
                cases: None,
            },
            name: Box::from(math_def.name.as_str(syntax)),
        });
        self.signature
            .declarations
            .push(Declaration::assumption(0, pred_ty));
        self.predicates.push((pred_sym, decl));
        Ok(Some(decl))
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
                    if !arg.type_reference.is_valid() {
                        return Ok(None);
                    }
                    let TypeReferenceNode::ConstExpression(inner_expr) =
                        syntax.type_references.type_reference(arg.type_reference)
                    else {
                        return Ok(None);
                    };
                    let Some(inner) = self.lower_proposition(*inner_expr, env)? else {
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
                    if !arg.type_reference.is_valid() {
                        return Ok(None);
                    }
                    let TypeReferenceNode::ConstExpression(inner_expr) =
                        syntax.type_references.type_reference(arg.type_reference)
                    else {
                        return Ok(None);
                    };
                    let Some(inner) = self.lower_proposition(*inner_expr, env)? else {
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
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_)
            | ExpressionNode::Name {
                application: None, ..
            } => Ok(None),
        }
    }

    /// Ensures the cited representative theorem `theorem_sym` is declared in
    /// `self.signature` with its exact formals, `requires` premises, and
    /// `ensures` conclusion.
    fn ensure_cited_theorem(&mut self, theorem_sym: u32) -> Checked<Option<u32>> {
        if let Some(&(_, stmt)) = self
            .theorem_statements
            .iter()
            .find(|(s, _)| *s == theorem_sym)
        {
            return Ok(Some(stmt));
        }
        if let Some(existing) = find_existing_law_statement(self.signature, theorem_sym) {
            self.theorem_statements.push((theorem_sym, existing));
            return Ok(Some(existing));
        }
        let syntax = self.context.syntax;
        let Some(item_h) = self.context.item_for_symbol(theorem_sym) else {
            return Ok(None);
        };
        let Item::Machine(theorem_machine) = syntax.items.item(item_h) else {
            return Ok(None);
        };
        let Some(theorem_state) = entry(syntax, theorem_machine) else {
            return Ok(None);
        };
        let Some(facts) = proof_facts(syntax, theorem_machine, theorem_state) else {
            return Ok(None);
        };
        let param_handles = syntax.items.state_parameters(theorem_state.parameters);
        let n = param_handles.len();
        let mut formals = Vec::with_capacity(n);
        let mut formal_names = Vec::with_capacity(n);
        let mut env: Vec<(&str, TermHandle)> = Vec::with_capacity(n);
        for (idx, &param_h) in param_handles.iter().enumerate() {
            let param = syntax.items.state_parameter(param_h);
            let Some(info) = self.lower_type_ref(param.type_reference)? else {
                return Ok(None);
            };
            formals.push(info.term(&mut self.signature.arena));
            let name = param.name.as_str(syntax);
            formal_names.push(Box::from(name));
            env.push((name, self.var_term(n - 1 - idx)));
        }
        let mut premises = Vec::new();
        let mut goal = None;
        let mut goal_expr = None;
        for &(ref kind, expr) in &facts {
            let Some(prop) = self.lower_proposition(expr, &env)? else {
                return Ok(None);
            };
            match kind {
                CapabilityContractKind::Requires => premises.push(prop),
                CapabilityContractKind::Ensures => {
                    if goal.is_some() {
                        return Err(self.fail(
                            "Quotient::induct cited theorem must have one unambiguous ensures goal",
                        ));
                    }
                    goal = Some(prop);
                    goal_expr = Some(expr);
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
        let Some(goal) = goal else {
            return Err(self.fail("Quotient::induct cited theorem has no ensures contract"));
        };
        let stmt_ty = statement(self.signature, &formals, &premises, goal);
        let stmt_decl = self.signature.declarations.len() as u32;
        let law_index = self.signature.laws.len() as u32;
        let name: Box<str> = Box::from(theorem_machine.name.as_str(syntax));
        self.signature.entries.push(SignatureEntry {
            kind: SignatureEntryKind::Statement { law: law_index },
            name: name.clone(),
        });
        self.signature
            .declarations
            .push(Declaration::assumption(0, stmt_ty));

        // Empty-bodied representative theorems MUST be proved directly by Stage 06
        // (e.g. `Refl` or `sound` from premises); never assume an empty body!
        // Bodyful checked representative theorems whose internal steps reach
        // outside this subset (e.g. `real.omg::sum_classes` calling `sum_commutes`)
        // stand at their exact checked statement.
        let proof = if theorem_state.statements.is_empty() {
            LawProof::Direct(LawCase::default())
        } else {
            LawProof::Assumed
        };
        self.signature.laws.push(Law {
            machine: SymbolHandle::from_parts(theorem_sym, 1),
            clause: 0,
            statement: stmt_decl,
            formals,
            premises,
            goal,
            declared: None,
            proof,
            formal_names,
            machine_name: name,
            text: goal_expr
                .map(|expr| render_expr_text(syntax, expr))
                .unwrap_or_else(|| String::from("ensures"))
                .into_boxed_str(),
            source: Some(theorem_machine.name.source_span()),
        });
        self.theorem_statements.push((theorem_sym, stmt_decl));
        Ok(Some(stmt_decl))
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
        // Direct empty-body quotient law (e.g. dropped citation or reflexivity):
        // emit `LawProof::Direct(LawCase::default())` so Stage 06 proves or refuses it.
        let outer_params = syntax.items.state_parameters(state.parameters);
        let outer_param_names: Vec<&str> = outer_params
            .iter()
            .map(|&h| syntax.items.state_parameter(h).name.as_str(syntax))
            .collect();
        let mut lowerer = Lowerer::new(context, signature, id);
        lowerer.ensure_quotient_scheme();
        let mut outer_formals = Vec::with_capacity(outer_params.len());
        for &param_h in outer_params {
            let param = syntax.items.state_parameter(param_h);
            if param.is_mutable {
                return Err(fail("quotient law formal parameter cannot be mutable"));
            }
            let info = lowerer
                .lower_type_ref(param.type_reference)?
                .ok_or_else(|| fail("unsupported quotient law formal type"))?;
            outer_formals.push(info.term(&mut lowerer.signature.arena));
        }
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
                .ok_or_else(|| fail("unsupported proposition in quotient law contract"))?;
            match kind {
                CapabilityContractKind::Requires => premises.push(prop),
                CapabilityContractKind::Ensures => {
                    if goal.is_some() {
                        return Err(fail("quotient law must have one unambiguous ensures goal"));
                    }
                    goal = Some(prop);
                    goal_expr = Some(expr);
                }
                CapabilityContractKind::EnsuresForResultCase { .. }
                | CapabilityContractKind::Crashes { .. }
                | CapabilityContractKind::CallbackDelegation { .. } => {
                    return Err(fail(
                        "quotient law supports only requires and ensures clauses",
                    ));
                }
            }
        }
        let goal = goal.ok_or_else(|| fail("quotient law has no ensures contract"))?;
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
            proof: LawProof::Direct(LawCase::default()),
            formal_names,
            machine_name: name,
            text: goal_expr
                .map(|expr| render_expr_text(syntax, expr))
                .unwrap_or_else(|| String::from("ensures"))
                .into_boxed_str(),
            source: Some(machine.name.source_span()),
        });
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
    let theorem_stmt = lowerer
        .ensure_cited_theorem(theorem_sym)?
        .ok_or_else(|| fail("could not lower cited Quotient::induct theorem"))?;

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
