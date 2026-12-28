// Fuel-bounded recursive unfolding, ranking inspection, and induction-step helpers.

use super::*;

#[derive(Clone, Copy)]
pub(super) struct FuelLoweringEnv<'a, 'syntax> {
    pub context: &'a SideTableContext<'syntax>,
    pub carrier: &'a Inductive<'syntax>,
}

#[derive(Clone, Copy)]
pub(super) struct FuelOwner<'syntax> {
    pub symbol: u32,
    pub id: MachineId,
    pub machine: &'syntax Machine,
}

#[derive(Clone, Copy)]
pub(super) struct FuelMachineTarget<'a, 'syntax> {
    pub symbol: u32,
    pub machine: &'syntax Machine,
    pub state: &'syntax State,
    pub parameters: &'a [&'syntax syntax_trees::item::StateParameterNode],
    pub formals_count: usize,
}

#[derive(Clone, Copy)]
struct NaturalLemmaSpec<'a> {
    kind: symbol_resolved_trees::side_table::NaturalOrderLemmaKind,
    formals_count: usize,
    premises: &'a [TermHandle],
    goal: TermHandle,
    refused_msg: &'a str,
}

#[derive(Clone, Copy)]
pub(super) struct FuelExprContext<'a, 'syntax> {
    pub context: &'a SideTableContext<'syntax>,
    pub carrier: &'a Inductive<'syntax>,
    pub enclosing_machine: &'syntax Machine,
    pub machine_symbol: u32,
    pub ret_ty: TermHandle,
    pub scope_types: &'a [TermHandle],
    pub depth: u32,
}

impl<'a, 'syntax> FuelExprContext<'a, 'syntax> {
    #[inline]
    fn deeper(self) -> Self {
        Self {
            depth: self.depth + 1,
            ..self
        }
    }

    #[inline]
    fn in_scope<'b>(self, scope_types: &'b [TermHandle]) -> FuelExprContext<'b, 'syntax>
    where
        'a: 'b,
    {
        FuelExprContext {
            context: self.context,
            carrier: self.carrier,
            enclosing_machine: self.enclosing_machine,
            machine_symbol: self.machine_symbol,
            ret_ty: self.ret_ty,
            scope_types,
            depth: self.depth + 1,
        }
    }
}

#[derive(Clone, Copy)]
struct GuardedDefinitionSpec<'a> {
    machine_name: &'a str,
    order: u32,
    result_ty: TermHandle,
    ranked: TermHandle,
    rest: TermHandle,
    step: TermHandle,
    all: u32,
    scope: &'a [TermHandle],
    body: TermHandle,
}

#[derive(Clone, Copy)]
pub(super) struct WithinLawSpec<'a> {
    pub owner: u32,
    pub types: &'a [TermHandle],
    pub own_premises: &'a [TermHandle],
    pub goal: TermHandle,
    pub formal_names: &'a [&'a str],
    pub machine_name: &'a str,
    pub source: Option<source_text::SourceSpan>,
}

pub(super) fn ranking_formal_index(
    syntax: &syntax_trees::SyntaxTrees,
    machine: &Machine,
    parameters: &[&syntax_trees::item::StateParameterNode],
) -> Option<usize> {
    let [subject_expr] = syntax
        .expressions
        .expression_handles(machine.ranking_subjects)
    else {
        return None;
    };
    let ExpressionNode::Name { members, .. } = syntax.expressions.expression(*subject_expr) else {
        return None;
    };
    let [ident] = syntax.expressions.identifier_path_members(*members) else {
        return None;
    };
    let rank_name = ident.as_str(syntax);
    parameters
        .iter()
        .position(|param| param.name.as_str(syntax) == rank_name)
}

pub(super) fn is_dispatch_on_formal(
    syntax: &syntax_trees::SyntaxTrees,
    state: &State,
    parameters: &[&syntax_trees::item::StateParameterNode],
) -> bool {
    let Some(last) = syntax.items.statements(state.statements).last() else {
        return false;
    };
    let StatementNode::Dispatch(dispatch_h) = syntax.statements.statement(*last) else {
        return false;
    };
    let dispatch = syntax.statements.dispatch(*dispatch_h);
    let [subject_expr] = syntax.statements.expression_handles(dispatch.subjects) else {
        return false;
    };
    let ExpressionNode::Name { members, .. } = syntax.expressions.expression(*subject_expr) else {
        return false;
    };
    let [ident] = syntax.expressions.identifier_path_members(*members) else {
        return false;
    };
    parameters
        .iter()
        .any(|parameter| parameter.name.as_str(syntax) == ident.as_str(syntax))
}

pub(super) fn expr_calls_machine(
    context: &SideTableContext<'_>,
    machine: &Machine,
    machine_symbol: u32,
    expression: ExpressionHandle,
) -> bool {
    let syntax = context.syntax;
    match syntax.expressions.expression(expression) {
        ExpressionNode::Call(call) => {
            let is_self = call_target_machine_symbol(context, expression, call)
                == Some(machine_symbol)
                || (!call.receiver.is_valid()
                    && call_unqualified_name(syntax, call) == machine.name.as_str(syntax));
            if is_self {
                return true;
            }
            syntax
                .expressions
                .expression_handles(call.arguments)
                .iter()
                .any(|&arg| expr_calls_machine(context, machine, machine_symbol, arg))
        }
        ExpressionNode::Binary(bin) => {
            expr_calls_machine(context, machine, machine_symbol, bin.left)
                || expr_calls_machine(context, machine, machine_symbol, bin.right)
        }
        ExpressionNode::Member(member_handle) => expr_calls_machine(
            context,
            machine,
            machine_symbol,
            syntax.expressions.member(*member_handle).receiver,
        ),
        ExpressionNode::StructLiteral(lit_handle) => syntax
            .expressions
            .struct_fields(syntax.expressions.struct_literal(*lit_handle).fields)
            .iter()
            .any(|field| expr_calls_machine(context, machine, machine_symbol, field.value)),
        _ => false,
    }
}

pub(super) fn state_calls_machine(
    context: &SideTableContext<'_>,
    machine: &Machine,
    machine_symbol: u32,
    state: &State,
) -> bool {
    let syntax = context.syntax;
    for &stmt_h in syntax.items.statements(state.statements) {
        let hit = match syntax.statements.statement(stmt_h) {
            StatementNode::LocalData(local_handle)
                if syntax
                    .statements
                    .local_data(*local_handle)
                    .initial_value
                    .is_valid() =>
            {
                expr_calls_machine(
                    context,
                    machine,
                    machine_symbol,
                    syntax.statements.local_data(*local_handle).initial_value,
                )
            }
            StatementNode::Call(call_stmt) => {
                expr_calls_machine(context, machine, machine_symbol, call_stmt.expression)
            }
            StatementNode::Assignment(assign) => {
                expr_calls_machine(context, machine, machine_symbol, assign.value)
            }
            StatementNode::ProofOutputBindingStatement(binding) => {
                expr_calls_machine(context, machine, machine_symbol, binding.call)
            }
            StatementNode::Expression(expression) => {
                expr_calls_machine(context, machine, machine_symbol, *expression)
            }
            StatementNode::Transition(t_handle) => syntax
                .statements
                .transition_target(syntax.statements.transition(*t_handle).target)
                .expression()
                .is_some_and(|expression| {
                    expr_calls_machine(context, machine, machine_symbol, expression)
                }),
            StatementNode::Dispatch(d_h) => {
                let dispatch = syntax.statements.dispatch(*d_h);
                syntax
                    .statements
                    .expression_handles(dispatch.subjects)
                    .iter()
                    .any(|&subject| expr_calls_machine(context, machine, machine_symbol, subject))
                    || dispatch.arms.iter().any(|arm| {
                        syntax
                            .statements
                            .transition_target(arm.target)
                            .expression()
                            .is_some_and(|expression| {
                                expr_calls_machine(context, machine, machine_symbol, expression)
                            })
                    })
            }
            _ => false,
        };
        if hit {
            return true;
        }
    }
    false
}

pub(super) fn body_calls_machine(
    context: &SideTableContext<'_>,
    machine: &Machine,
    machine_symbol: u32,
) -> bool {
    let syntax = context.syntax;
    if let Some(state) = entry(syntax, machine)
        && state_calls_machine(context, machine, machine_symbol, state)
    {
        return true;
    }
    for nested_h in machine.nested_machines.handles() {
        if let Item::Machine(nested) = syntax.items.item(nested_h)
            && let Some(nested_state) = entry(syntax, nested)
            && state_calls_machine(context, machine, machine_symbol, nested_state)
        {
            return true;
        }
    }
    false
}

pub(super) fn natural_zero_and_succ(carrier: &Inductive<'_>) -> Option<(usize, usize)> {
    if carrier.shape.cases() != 2 || carrier.shape.has_payload() || carrier.shape.is_mutual() {
        return None;
    }
    let zero =
        (0..carrier.shape.cases()).find(|&case_index| carrier.shape.arity(case_index) == 0)?;
    let succ =
        (0..carrier.shape.cases()).find(|&case_index| carrier.shape.arity(case_index) == 1)?;
    Some((zero, succ))
}

pub(super) fn is_pred_definition(
    carrier: &Inductive<'_>,
    signature: &MathematicalSignature,
    decl: u32,
    zero: usize,
    succ: usize,
) -> bool {
    let Some(SignatureEntryKind::Function {
        cases: Some(cases), ..
    }) = signature
        .entries
        .get(decl as usize)
        .map(|entry| &entry.kind)
    else {
        return false;
    };
    if cases.data != carrier.data || cases.subject != 0 || cases.arity != 1 {
        return false;
    }
    let zero_ctor = carrier.shape.constructor_entry(carrier.data, zero);
    let zero_ok = matches!(
        signature.arena.get_ref(cases.branches[zero]),
        Term::Constant { declaration, levels } if *declaration == zero_ctor && levels.is_empty()
    );
    let succ_ok = matches!(
        signature.arena.get_ref(cases.branches[succ]),
        Term::Lambda { body: inner, .. }
            if matches!(
                signature.arena.get_ref(*inner),
                Term::Lambda { body: ret, .. }
                    if matches!(signature.arena.get_ref(*ret), Term::Variable(1))
            )
    );
    zero_ok && succ_ok
}

pub(super) fn is_saturating_sub_definition(
    carrier: &Inductive<'_>,
    signature: &MathematicalSignature,
    declaration: u32,
    zero: usize,
    succ: usize,
) -> bool {
    let Some(SignatureEntryKind::Function {
        cases: Some(cases), ..
    }) = signature
        .entries
        .get(declaration as usize)
        .map(|entry| &entry.kind)
    else {
        return false;
    };
    if cases.data != carrier.data || cases.subject != 1 || cases.arity != 2 {
        return false;
    }
    let zero_ok = matches!(
        signature.arena.get_ref(cases.branches[zero]),
        Term::Lambda { body, .. } if matches!(signature.arena.get_ref(*body), Term::Variable(0))
    );
    let succ_ok = if let Term::Lambda { body: b1, .. } =
        signature.arena.get_ref(cases.branches[succ])
        && let Term::Lambda { body: b2, .. } = signature.arena.get_ref(*b1)
        && let Term::Lambda { body: b3, .. } = signature.arena.get_ref(*b2)
        && let Term::Apply { function, argument } = signature.arena.get_ref(*b3)
        && let Term::Constant {
            declaration: pred_decl,
            levels,
        } = signature.arena.get_ref(*function)
        && levels.is_empty()
        && let Term::Apply {
            function: hyp_fn,
            argument: a_arg,
        } = signature.arena.get_ref(*argument)
        && matches!(signature.arena.get_ref(*hyp_fn), Term::Variable(1))
        && matches!(signature.arena.get_ref(*a_arg), Term::Variable(0))
    {
        is_pred_definition(carrier, signature, *pred_decl, zero, succ)
    } else {
        false
    };
    zero_ok && succ_ok
}

pub(super) fn find_natural_order<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    id: MachineId,
    owner_machine: &'syntax Machine,
) -> Checked<u32> {
    let refused = || {
        crate::reject(
            id,
            crate::SourceOrigin::of(owner_machine.name.source_span()),
            "recursive call at a computed value whose data has no natural order: no machine read so far is the truncated subtraction `saturating_sub` that spells it",
        )
    };
    let Some((zero, succ)) = natural_zero_and_succ(carrier) else {
        return Err(refused());
    };
    for declaration in 0..signature.entries.len() as u32 {
        if is_saturating_sub_definition(carrier, signature, declaration, zero, succ) {
            return Ok(declaration);
        }
    }
    let syntax = context.syntax;
    let mut candidates = Vec::new();
    for &sym in &context.resolved.binary_machines {
        let Some(item_h) = context.item_for_symbol(sym.raw()) else {
            return Err(refused());
        };
        let Item::Machine(machine) = syntax.items.item(item_h) else {
            continue;
        };
        if machine.boundary || machine.bodyless || !machine.type_parameters.is_empty() {
            continue;
        }
        let Some(st) = entry(syntax, machine) else {
            continue;
        };
        if data_symbol(context, st.return_type) != Some(carrier.symbol) {
            continue;
        }
        let parameters = syntax.items.state_parameters(st.parameters);
        if parameters.len() != 2
            || !parameters.iter().all(|&ph| {
                data_symbol(context, syntax.items.state_parameter(ph).type_reference)
                    == Some(carrier.symbol)
            })
        {
            continue;
        }
        if machine.name.as_str(syntax) == "saturating_sub" {
            candidates.push((sym.raw(), machine));
            candidates.rotate_right(1);
        } else {
            candidates.push((sym.raw(), machine));
        }
    }
    for (sym, machine) in candidates {
        if let Some(declaration) =
            declare_carrier_function(context, carrier, signature, sym, machine, &mut Vec::new())
            && is_saturating_sub_definition(carrier, signature, declaration, zero, succ)
        {
            return Ok(declaration);
        }
    }
    Err(refused())
}

fn find_natural_lemma<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    id: MachineId,
    owner_machine: &'syntax Machine,
    spec: NaturalLemmaSpec<'_>,
) -> Checked<u32> {
    let NaturalLemmaSpec {
        kind,
        formals_count,
        premises,
        goal,
        refused_msg,
    } = spec;
    let syntax = context.syntax;
    let nat = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let matches_law = |signature: &MathematicalSignature, law: &Law| -> bool {
        let arena = &signature.arena;
        law.formals.len() == formals_count
            && law
                .formals
                .iter()
                .all(|&formal| arena.structurally_equal(formal, nat))
            && law.premises.len() == premises.len()
            && premises.iter().all(|&expected| {
                law.premises
                    .iter()
                    .any(|&premise| arena.structurally_equal(premise, expected))
            })
            && arena.structurally_equal(law.goal, goal)
    };
    for symbol in context.resolved.natural_order_lemmas_for(kind) {
        let handle = SymbolHandle::from_parts(symbol.raw(), 1);
        for law in &signature.laws {
            if law.machine == handle && matches_law(signature, law) {
                return Ok(law.statement);
            }
        }
    }
    for symbol in context.resolved.natural_order_lemmas_for(kind) {
        let Some(item_h) = context.item_for_symbol(symbol.raw()) else {
            continue;
        };
        let Item::Machine(machine) = syntax.items.item(item_h) else {
            continue;
        };
        if let Some(_stmt) = lower_proof_law_machine(
            context,
            carrier,
            signature,
            symbol.raw(),
            machine,
            &[],
            &mut Vec::new(),
        ) {
            let handle = SymbolHandle::from_parts(symbol.raw(), 1);
            for law in &signature.laws {
                if law.machine == handle && matches_law(signature, law) {
                    return Ok(law.statement);
                }
            }
        }
    }
    Err(crate::reject(
        id,
        crate::SourceOrigin::of(owner_machine.name.source_span()),
        format!("in `{}`: {refused_msg}", owner_machine.name.as_str(syntax)),
    ))
}

pub(super) fn find_order_lemma<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    id: MachineId,
    owner_machine: &'syntax Machine,
    order: u32,
) -> Checked<u32> {
    let (zero_index, succ_index) = natural_zero_and_succ(carrier).expect("natural data");
    let nat = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let zero = signature.arena.insert(Term::Constant {
        declaration: carrier.shape.constructor_entry(carrier.data, zero_index),
        levels: Vec::new(),
    });
    let succ = signature.arena.insert(Term::Constant {
        declaration: carrier.shape.constructor_entry(carrier.data, succ_index),
        levels: Vec::new(),
    });
    let monus = signature.arena.insert(Term::Constant {
        declaration: order,
        levels: Vec::new(),
    });
    let minuend = signature.arena.insert(Term::Variable(2));
    let subtrahend = signature.arena.insert(Term::Variable(1));
    let witness = signature.arena.insert(Term::Variable(0));
    let succ_w = signature.arena.apply_arguments(succ, &[witness]);
    let succ_k = signature.arena.apply_arguments(succ, &[subtrahend]);
    let above_lhs = signature
        .arena
        .apply_arguments(monus, &[minuend, subtrahend]);
    let above = signature.arena.insert(Term::Id {
        ty: nat,
        left: above_lhs,
        right: succ_w,
    });
    let within_lhs = signature.arena.apply_arguments(monus, &[minuend, succ_k]);
    let within = signature.arena.insert(Term::Id {
        ty: nat,
        left: within_lhs,
        right: zero,
    });
    let goal = signature.arena.insert(Term::Id {
        ty: nat,
        left: minuend,
        right: succ_k,
    });
    find_natural_lemma(
        context,
        carrier,
        signature,
        id,
        owner_machine,
        NaturalLemmaSpec {
            kind: symbol_resolved_trees::side_table::NaturalOrderLemmaKind::SuccOfSubBetween,
            formals_count: 3,
            premises: &[above, within],
            goal,
            refused_msg: "recursive call at a computed value whose natural order has no lemma `succ_of_sub_between(a, k, w)`: `saturating_sub(a, k) = Succ w` and `saturating_sub(a, Succ k) = Zero` give `a = Succ k`",
        },
    )
}

pub(super) fn find_equation_lemmas<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    id: MachineId,
    owner_machine: &'syntax Machine,
    order: u32,
) -> Checked<[u32; 3]> {
    let (zero_index, succ_index) = natural_zero_and_succ(carrier).expect("natural data");
    let nat = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let zero = signature.arena.insert(Term::Constant {
        declaration: carrier.shape.constructor_entry(carrier.data, zero_index),
        levels: Vec::new(),
    });
    let succ = signature.arena.insert(Term::Constant {
        declaration: carrier.shape.constructor_entry(carrier.data, succ_index),
        levels: Vec::new(),
    });
    let monus = signature.arena.insert(Term::Constant {
        declaration: order,
        levels: Vec::new(),
    });
    let one = signature.arena.apply_arguments(succ, &[zero]);
    let absurd = signature.arena.insert(Term::Id {
        ty: nat,
        left: one,
        right: zero,
    });
    let natural = signature.arena.insert(Term::Variable(0));
    let succ_x = signature.arena.apply_arguments(succ, &[natural]);
    let at_self_lhs = signature.arena.apply_arguments(monus, &[succ_x, natural]);
    let at_self = signature.arena.insert(Term::Id {
        ty: nat,
        left: at_self_lhs,
        right: zero,
    });
    let at_zero_lhs = signature.arena.apply_arguments(monus, &[succ_x, zero]);
    let at_zero = signature.arena.insert(Term::Id {
        ty: nat,
        left: at_zero_lhs,
        right: zero,
    });
    let left_term = signature.arena.insert(Term::Variable(1));
    let right_term = signature.arena.insert(Term::Variable(0));
    let succ_e = signature.arena.apply_arguments(succ, &[left_term]);
    let succ_p = signature.arena.apply_arguments(succ, &[right_term]);
    let below_lhs = signature.arena.apply_arguments(monus, &[succ_e, succ_p]);
    let below = signature.arena.insert(Term::Id {
        ty: nat,
        left: below_lhs,
        right: zero,
    });
    let stepped_lhs = signature
        .arena
        .apply_arguments(monus, &[left_term, right_term]);
    let stepped = signature.arena.insert(Term::Id {
        ty: nat,
        left: stepped_lhs,
        right: zero,
    });
    let guard = find_natural_lemma(
        context,
        carrier,
        signature,
        id,
        owner_machine,
        NaturalLemmaSpec {
            kind: symbol_resolved_trees::side_table::NaturalOrderLemmaKind::NotSuccLeSelf,
            formals_count: 1,
            premises: &[at_self],
            goal: absurd,
            refused_msg: "recursive call at a computed value whose natural order has no lemma `not_succ_le_self(p)`: `saturating_sub(Succ p, p) = Zero` gives `Succ Zero = Zero`",
        },
    )?;
    let exhausted = find_natural_lemma(
        context,
        carrier,
        signature,
        id,
        owner_machine,
        NaturalLemmaSpec {
            kind: symbol_resolved_trees::side_table::NaturalOrderLemmaKind::NotSuccLeZero,
            formals_count: 1,
            premises: &[at_zero],
            goal: absurd,
            refused_msg: "recursive call at a computed value whose natural order has no lemma `not_succ_le_zero(e)`: `saturating_sub(Succ e, Zero) = Zero` gives `Succ Zero = Zero`",
        },
    )?;
    let step = find_natural_lemma(
        context,
        carrier,
        signature,
        id,
        owner_machine,
        NaturalLemmaSpec {
            kind: symbol_resolved_trees::side_table::NaturalOrderLemmaKind::LeOfSuccLeSucc,
            formals_count: 2,
            premises: &[below],
            goal: stepped,
            refused_msg: "recursive call at a computed value whose natural order has no lemma `le_of_succ_le_succ(e, p)`: `saturating_sub(Succ e, Succ p) = Zero` gives `saturating_sub(e, p) = Zero`",
        },
    )?;
    Ok([guard, exhausted, step])
}

pub(super) fn find_within_lemmas<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    id: MachineId,
    owner_machine: &'syntax Machine,
    order: u32,
) -> Checked<[u32; 3]> {
    let (zero_index, succ_index) = natural_zero_and_succ(carrier).expect("natural data");
    let nat = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let zero = signature.arena.insert(Term::Constant {
        declaration: carrier.shape.constructor_entry(carrier.data, zero_index),
        levels: Vec::new(),
    });
    let succ = signature.arena.insert(Term::Constant {
        declaration: carrier.shape.constructor_entry(carrier.data, succ_index),
        levels: Vec::new(),
    });
    let monus = signature.arena.insert(Term::Constant {
        declaration: order,
        levels: Vec::new(),
    });
    let one = signature.arena.apply_arguments(succ, &[zero]);
    let absurd = signature.arena.insert(Term::Id {
        ty: nat,
        left: one,
        right: zero,
    });
    let exhausted_term = signature.arena.insert(Term::Variable(1));
    let bound_term = signature.arena.insert(Term::Variable(0));
    let at_zero_lhs = signature.arena.apply_arguments(monus, &[bound_term, zero]);
    let at_zero = signature.arena.insert(Term::Id {
        ty: nat,
        left: at_zero_lhs,
        right: zero,
    });
    let succ_e = signature.arena.apply_arguments(succ, &[exhausted_term]);
    let below_lhs = signature
        .arena
        .apply_arguments(monus, &[succ_e, bound_term]);
    let below = signature.arena.insert(Term::Id {
        ty: nat,
        left: below_lhs,
        right: zero,
    });
    let e4 = signature.arena.insert(Term::Variable(3));
    let a4 = signature.arena.insert(Term::Variable(2));
    let k4 = signature.arena.insert(Term::Variable(1));
    let w4 = signature.arena.insert(Term::Variable(0));
    let succ_w = signature.arena.apply_arguments(succ, &[w4]);
    let above_lhs = signature.arena.apply_arguments(monus, &[a4, k4]);
    let above = signature.arena.insert(Term::Id {
        ty: nat,
        left: above_lhs,
        right: succ_w,
    });
    let succ_k = signature.arena.apply_arguments(succ, &[k4]);
    let within_lhs = signature.arena.apply_arguments(monus, &[a4, succ_k]);
    let within = signature.arena.insert(Term::Id {
        ty: nat,
        left: within_lhs,
        right: zero,
    });
    let succ_e4 = signature.arena.apply_arguments(succ, &[e4]);
    let below4_lhs = signature.arena.apply_arguments(monus, &[succ_e4, a4]);
    let below4 = signature.arena.insert(Term::Id {
        ty: nat,
        left: below4_lhs,
        right: zero,
    });
    let reached_lhs = signature.arena.apply_arguments(monus, &[e4, k4]);
    let reached = signature.arena.insert(Term::Id {
        ty: nat,
        left: reached_lhs,
        right: zero,
    });
    let a1 = signature.arena.insert(Term::Variable(0));
    let itself_lhs = signature.arena.apply_arguments(monus, &[a1, a1]);
    let itself = signature.arena.insert(Term::Id {
        ty: nat,
        left: itself_lhs,
        right: zero,
    });
    let exhausted = find_natural_lemma(
        context,
        carrier,
        signature,
        id,
        owner_machine,
        NaturalLemmaSpec {
            kind: symbol_resolved_trees::side_table::NaturalOrderLemmaKind::NotLtOfLeZero,
            formals_count: 2,
            premises: &[at_zero, below],
            goal: absurd,
            refused_msg: "recursive call at a computed value whose natural order has no lemma `not_lt_of_le_zero(e, a)`: `saturating_sub(a, Zero) = Zero` and `saturating_sub(Succ e, a) = Zero` give `Succ Zero = Zero`",
        },
    )?;
    let step = find_natural_lemma(
        context,
        carrier,
        signature,
        id,
        owner_machine,
        NaturalLemmaSpec {
            kind: symbol_resolved_trees::side_table::NaturalOrderLemmaKind::LeOfLtOfSubBetween,
            formals_count: 4,
            premises: &[above, within, below4],
            goal: reached,
            refused_msg: "recursive call at a computed value whose natural order has no lemma `le_of_lt_of_sub_between(e, a, k, w)`: `saturating_sub(a, k) = Succ w`, `saturating_sub(a, Succ k) = Zero` and `saturating_sub(Succ e, a) = Zero` give `saturating_sub(e, k) = Zero`",
        },
    )?;
    let sub_self = find_natural_lemma(
        context,
        carrier,
        signature,
        id,
        owner_machine,
        NaturalLemmaSpec {
            kind: symbol_resolved_trees::side_table::NaturalOrderLemmaKind::SubSelf,
            formals_count: 1,
            premises: &[],
            goal: itself,
            refused_msg: "recursive call at a computed value whose natural order has no lemma `sub_self(a)`: `saturating_sub(a, a) = Zero`",
        },
    )?;
    Ok([exhausted, step, sub_self])
}

pub(super) fn declare_carrier_function_fueled<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    owner: FuelOwner<'syntax>,
    in_progress: &mut Vec<u32>,
    fuel_ctx: &mut FuelContext,
) -> Option<u32> {
    let FuelOwner {
        symbol: machine_symbol,
        id,
        machine,
    } = owner;
    if let Some(existing) = find_existing_function(signature, machine_symbol) {
        return Some(existing);
    }
    if let Some(decl) = declare_carrier_function(
        context,
        carrier,
        signature,
        machine_symbol,
        machine,
        in_progress,
    ) {
        return Some(decl);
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
    let return_declaration = type_decl_for_ref(context, carrier, signature, state.return_type)?;
    if return_declaration != carrier.data {
        return None;
    }
    let parameters: Vec<_> = syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .map(|&param_handle| syntax.items.state_parameter(param_handle))
        .collect();
    if !parameters
        .iter()
        .all(|parameter| data_symbol(context, parameter.type_reference) == Some(carrier.symbol))
    {
        return None;
    }
    let measure = ranking_formal_index(syntax, machine, &parameters)?;
    if !body_calls_machine(context, machine, machine_symbol) {
        return None;
    }
    in_progress.push(machine_symbol);
    let result = declare_carrier_function_by_fuel(
        FuelLoweringEnv { context, carrier },
        signature,
        id,
        FuelMachineTarget {
            symbol: machine_symbol,
            machine,
            state,
            parameters: &parameters,
            formals_count: parameters.len(),
        },
        measure,
        in_progress,
        fuel_ctx,
    );
    in_progress.pop();
    match result {
        Ok(decl) => decl,
        Err(refusal) => {
            fuel_ctx.refusal = Some(refusal);
            None
        }
    }
}

pub(super) fn lower_fuel_state_body<'syntax>(
    env: FuelExprContext<'_, 'syntax>,
    signature: &mut MathematicalSignature,
    state: &'syntax State,
    bindings: &[(String, TermHandle)],
    value_bindings: &[(String, Value)],
    mode: &mut FuelCallMode<'_>,
    in_progress: &mut Vec<u32>,
) -> Option<TermHandle> {
    if env.depth >= 64 {
        return None;
    }
    let FuelExprContext {
        context,
        carrier,
        enclosing_machine,
        ret_ty,
        scope_types,
        ..
    } = env;
    let syntax = context.syntax;
    let statements = syntax.items.statements(state.statements);
    let (tail_statement, leading) = statements.split_last()?;
    let mut local_bindings = bindings.to_vec();
    let mut local_values = value_bindings.to_vec();
    let mut saved_citations = None;
    if let FuelCallMode::Zero {
        branch_citations, ..
    } = mode
    {
        saved_citations = Some(branch_citations.len());
    }
    for &stmt_h in leading {
        match syntax.statements.statement(stmt_h) {
            StatementNode::LocalData(local_handle) => {
                let local = syntax.statements.local_data(*local_handle);
                if !local.initial_value.is_valid() {
                    return None;
                }
                let term = lower_fuel_expr(
                    env.deeper(),
                    signature,
                    local.initial_value,
                    &local_bindings,
                    &local_values,
                    mode,
                    in_progress,
                )?;
                let mut reader = Reader {
                    context,
                    carrier,
                    signature,
                    binders: Vec::new(),
                    applications: Vec::new(),
                    declared_functions: Vec::new(),
                    inline_reduce: true,
                };
                if let Some(initial_value) =
                    reader.proof_value(local.initial_value, &local_values, 0)
                {
                    local_values.push((local.name.as_str(syntax).to_owned(), initial_value));
                }
                local_bindings.push((local.name.as_str(syntax).to_owned(), term));
            }
            StatementNode::Call(_)
            | StatementNode::Assignment(_)
            | StatementNode::ProofOutputBindingStatement(_) => {
                if let FuelCallMode::Zero {
                    owner_symbol,
                    formals_count,
                    branch_citations,
                    extra_binders,
                    ..
                } = mode
                {
                    let mut split_unused = None;
                    let mut dummy_fuel = FuelContext::default();
                    let _ = collect_case_body_from_statement(
                        context,
                        carrier,
                        signature,
                        *owner_symbol,
                        enclosing_machine,
                        stmt_h,
                        &local_values,
                        *formals_count,
                        *extra_binders,
                        None,
                        &[],
                        in_progress,
                        branch_citations,
                        &mut split_unused,
                        &mut dummy_fuel,
                    );
                }
            }
            _ => return None,
        }
    }
    let result = match syntax.statements.statement(*tail_statement) {
        StatementNode::Transition(transfer_handle)
            if {
                let transfer = syntax.statements.transition(*transfer_handle);
                matches!(transfer.guard, TransitionGuardNode::Always)
                    && transfer.patterns.is_empty()
            } =>
        {
            let transfer = syntax.statements.transition(*transfer_handle);
            let expression = syntax
                .statements
                .transition_target(transfer.target)
                .expression()?;
            lower_fuel_expr(
                env.deeper(),
                signature,
                expression,
                &local_bindings,
                &local_values,
                mode,
                in_progress,
            )
        }
        StatementNode::Expression(expression) => lower_fuel_expr(
            env.deeper(),
            signature,
            *expression,
            &local_bindings,
            &local_values,
            mode,
            in_progress,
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
                let expression = syntax
                    .statements
                    .transition_target(arm.target)
                    .expression()?;
                lower_fuel_expr(
                    env.deeper(),
                    signature,
                    expression,
                    &local_bindings,
                    &local_values,
                    mode,
                    in_progress,
                )
            } else {
                let [subject_expr] = syntax.statements.expression_handles(dispatch.subjects) else {
                    return None;
                };
                let subject_term = lower_fuel_expr(
                    env.deeper(),
                    signature,
                    *subject_expr,
                    &local_bindings,
                    &local_values,
                    mode,
                    in_progress,
                )?;
                let subject_operand = {
                    let mut reader = Reader {
                        context,
                        carrier,
                        signature,
                        binders: Vec::new(),
                        applications: Vec::new(),
                        declared_functions: Vec::new(),
                        inline_reduce: true,
                    };
                    match reader.proof_value(*subject_expr, &local_values, 0) {
                        Some(Value::Term(operand)) => Some(operand),
                        _ => None,
                    }
                };
                let carrier_type = signature.arena.insert(Term::Constant {
                    declaration: carrier.data,
                    levels: Vec::new(),
                });
                let outer = scope_types.len() as u32;
                let mut landing = ret_ty;
                for &ty in scope_types.iter().rev() {
                    landing = signature.arena.insert(Term::Pi {
                        domain: ty,
                        codomain: landing,
                    });
                }
                let inner_motive = signature.arena.insert(Term::Lambda {
                    domain: carrier_type,
                    body: landing,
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
                            .is_some_and(|(owner, ordinal)| {
                                (owner.raw(), ordinal) == expected_variant
                            })
                    })?;
                    let target_expression = syntax
                        .statements
                        .transition_target(arm.target)
                        .expression()?;
                    let arity = carrier.shape.arity(case_index);
                    // Re-binding `scope_types` inside each branch keeps every outer variable
                    // at its exact index, matching `FunctionCases` reduction in Stage 06.
                    let mut arm_bindings = local_bindings.clone();
                    let mut arm_values = local_values.clone();
                    let prev_extra = match mode {
                        FuelCallMode::Zero { extra_binders, .. } => *extra_binders,
                        _ => 0,
                    };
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
                            let field_index = if field_name.is_empty() {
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
                                field_index as u32,
                                outer,
                            );
                            arm_bindings.push((
                                saved_subject_field_key(case_field_names[field_index]),
                                field_term,
                            ));
                            arm_bindings.push((ident.as_str(syntax).to_owned(), field_term));
                            arm_values.push((
                                saved_subject_field_key(case_field_names[field_index]),
                                Value::Term(Operand::CaseField(prev_extra + field_index)),
                            ));
                            arm_values.push((
                                ident.as_str(syntax).to_owned(),
                                Value::Term(Operand::CaseField(prev_extra + field_index)),
                            ));
                        }
                    }
                    let mut branch_scope_types =
                        carrier
                            .shape
                            .field_types(&mut signature.arena, carrier.data, case_index);
                    branch_scope_types
                        .extend(vec![landing; carrier.shape.hypotheses(case_index) as usize]);
                    branch_scope_types.extend(scope_types.iter().copied());
                    let mut saved_fact_shift = None;
                    if let FuelCallMode::Zero {
                        formals_count,
                        branch_facts,
                        branch_citations,
                        extra_binders,
                        ..
                    } = mode
                    {
                        let arity_u = arity as usize;
                        saved_fact_shift = Some((
                            *extra_binders,
                            branch_facts.clone(),
                            branch_citations.clone(),
                        ));
                        *extra_binders += arity_u;
                        for fact in branch_facts.iter_mut() {
                            *fact = shift(&mut signature.arena, *fact, 0, arity);
                        }
                        for citation in branch_citations.iter_mut() {
                            for arg in &mut citation.arguments {
                                *arg = shift(&mut signature.arena, *arg, 0, arity);
                            }
                        }
                        if let Some(ref subj_op) = subject_operand {
                            let subj_t = carrier.term_with_extra(
                                signature,
                                subj_op,
                                *formals_count,
                                *extra_binders,
                            );
                            let fields_op: Vec<Operand> = (0..arity_u)
                                .map(|fi| Operand::CaseField(prev_extra + fi))
                                .collect();
                            let ctor_t = carrier.term_with_extra(
                                signature,
                                &Operand::Constructor(case_index, fields_op),
                                *formals_count,
                                *extra_binders,
                            );
                            let eq = signature.arena.insert(Term::Id {
                                ty: carrier_type,
                                left: subj_t,
                                right: ctor_t,
                            });
                            branch_facts.push(eq);
                        }
                    }
                    let branch_body = lower_fuel_expr(
                        env.in_scope(&branch_scope_types),
                        signature,
                        target_expression,
                        &arm_bindings,
                        &arm_values,
                        mode,
                        in_progress,
                    );
                    if let Some((old_extra, old_facts, old_cites)) = saved_fact_shift
                        && let FuelCallMode::Zero {
                            extra_binders,
                            branch_facts,
                            branch_citations,
                            ..
                        } = mode
                    {
                        *extra_binders = old_extra;
                        *branch_facts = old_facts;
                        *branch_citations = old_cites;
                    }
                    let mut branch_body = branch_body?;
                    for &ty in scope_types.iter().rev() {
                        branch_body = signature.arena.insert(Term::Lambda {
                            domain: ty,
                            body: branch_body,
                        });
                    }
                    inner_branches.push(carrier.shape.branch(
                        &mut signature.arena,
                        carrier.data,
                        inner_motive,
                        case_index,
                        branch_body,
                    ));
                }
                let tree = signature.arena.insert(Term::Variable(outer));
                let induction = carrier.shape.induct(
                    &mut signature.arena,
                    carrier.data,
                    inner_motive,
                    &inner_branches,
                    tree,
                );
                let variables: Vec<TermHandle> = (0..outer)
                    .map(|at| signature.arena.insert(Term::Variable(outer - 1 - at)))
                    .collect();
                let mut term = signature.arena.apply_arguments(induction, &variables);
                let mut function_type = ret_ty;
                for &ty in scope_types.iter().rev() {
                    term = signature.arena.insert(Term::Lambda {
                        domain: ty,
                        body: term,
                    });
                    function_type = signature.arena.insert(Term::Pi {
                        domain: ty,
                        codomain: function_type,
                    });
                }
                term = signature.arena.insert(Term::Lambda {
                    domain: carrier_type,
                    body: term,
                });
                function_type = signature.arena.insert(Term::Pi {
                    domain: carrier_type,
                    codomain: function_type,
                });
                let entry = u32::try_from(signature.declarations.len()).ok()?;
                signature.entries.push(SignatureEntry {
                    kind: SignatureEntryKind::Function {
                        machine: SymbolHandle::from_parts(0, 0),
                        cases: Some(FunctionCases {
                            data: carrier.data,
                            subject: 0,
                            arity: outer + 1,
                            motive: inner_motive,
                            branches: inner_branches,
                        }),
                    },
                    name: format!("{} by cases", enclosing_machine.name.as_str(syntax))
                        .into_boxed_str(),
                });
                signature
                    .declarations
                    .push(Declaration::definition(0, function_type, term));
                let head = signature.arena.insert(Term::Constant {
                    declaration: entry,
                    levels: Vec::new(),
                });
                let mut operands = vec![subject_term];
                operands.extend(variables);
                Some(signature.arena.apply_arguments(head, &operands))
            }
        }
        _ => None,
    };
    if let (
        Some(prev_len),
        FuelCallMode::Zero {
            branch_citations, ..
        },
    ) = (saved_citations, mode)
    {
        branch_citations.truncate(prev_len);
    }
    result
}

pub(super) fn lower_fuel_expr<'syntax>(
    env: FuelExprContext<'_, 'syntax>,
    signature: &mut MathematicalSignature,
    expression: ExpressionHandle,
    bindings: &[(String, TermHandle)],
    value_bindings: &[(String, Value)],
    mode: &mut FuelCallMode<'_>,
    in_progress: &mut Vec<u32>,
) -> Option<TermHandle> {
    if env.depth >= 64 {
        return None;
    }
    let FuelExprContext {
        context,
        carrier,
        enclosing_machine,
        machine_symbol,
        ..
    } = env;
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
                .map(|(_, bound_term)| *bound_term)
        }
        ExpressionNode::Member(member_handle) => {
            let member = syntax.expressions.member(*member_handle);
            if matches!(
                syntax.expressions.expression(member.receiver),
                ExpressionNode::SavedSubject(_)
            ) {
                let field_name = member.member.as_str(syntax);
                let field_key = saved_subject_field_key(field_name);
                return bindings
                    .iter()
                    .rev()
                    .find(|(binding_name, _)| *binding_name == field_key)
                    .or_else(|| {
                        bindings
                            .iter()
                            .rev()
                            .find(|(binding_name, _)| binding_name == field_name)
                    })
                    .map(|(_, bound_term)| *bound_term);
            }
            let recv_record_sym = context
                .effective_expression_type(None, member.receiver)
                .and_then(|ty| context.typed.type_pool.row(ty))
                .filter(|row| matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance))
                .map(|row| row.data_first)?;
            if record_carrier(context, recv_record_sym) == Some(carrier.symbol) {
                let field_names = record_field_names(context, recv_record_sym)?;
                let field_index = field_names
                    .iter()
                    .position(|&name| name == member.member.as_str(syntax))?;
                let recv = lower_fuel_expr(
                    env.deeper(),
                    signature,
                    member.receiver,
                    bindings,
                    value_bindings,
                    mode,
                    in_progress,
                )?;
                return Some(
                    signature
                        .arena
                        .tuple_component(recv, field_index, field_names.len()),
                );
            }
            None
        }
        ExpressionNode::StructLiteral(literal_handle) => {
            let literal = syntax.expressions.struct_literal(*literal_handle);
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
                    let argument = lower_fuel_expr(
                        env.deeper(),
                        signature,
                        field.value,
                        bindings,
                        value_bindings,
                        mode,
                        in_progress,
                    )?;
                    function = signature.arena.insert(Term::Apply { function, argument });
                }
                return Some(function);
            }
            None
        }
        ExpressionNode::Call(call) => {
            let argument_handles = syntax.expressions.expression_handles(call.arguments);
            let nested_name = call_unqualified_name(syntax, call);
            if !nested_name.is_empty()
                && let Some(nested) = enclosing_machine
                    .nested_machines
                    .handles()
                    .filter_map(|item_h| match syntax.items.item(item_h) {
                        Item::Machine(nested_machine) => Some(nested_machine),
                        _ => None,
                    })
                    .find(|nested| nested.name.as_str(syntax) == nested_name)
                && let Some(nested_state) = entry(syntax, nested)
            {
                let nested_parameters: Vec<_> = syntax
                    .items
                    .state_parameters(nested_state.parameters)
                    .iter()
                    .map(|&ph| syntax.items.state_parameter(ph))
                    .collect();
                if nested_parameters.len() == argument_handles.len() {
                    let mut nested_bindings = Vec::with_capacity(nested_parameters.len());
                    let mut nested_values = Vec::with_capacity(nested_parameters.len());
                    for (&param, &arg_expr) in nested_parameters.iter().zip(argument_handles.iter())
                    {
                        let argument_term = lower_fuel_expr(
                            env.deeper(),
                            signature,
                            arg_expr,
                            bindings,
                            value_bindings,
                            mode,
                            in_progress,
                        )?;
                        nested_bindings.push((param.name.as_str(syntax).to_owned(), argument_term));
                        let mut reader = Reader {
                            context,
                            carrier,
                            signature,
                            binders: Vec::new(),
                            applications: Vec::new(),
                            declared_functions: Vec::new(),
                            inline_reduce: true,
                        };
                        if let Some(arg_value) = reader.proof_value(arg_expr, value_bindings, 0) {
                            nested_values.push((param.name.as_str(syntax).to_owned(), arg_value));
                        }
                    }
                    return lower_fuel_state_body(
                        env.deeper(),
                        signature,
                        nested_state,
                        &nested_bindings,
                        &nested_values,
                        mode,
                        in_progress,
                    );
                }
            }
            let target_symbol_opt = call_target_machine_symbol(context, expression, call);
            let is_self_call = target_symbol_opt == Some(machine_symbol)
                || crate::side_table_lowering::contracts::resolved_inline_machine(
                    context,
                    None,
                    &[],
                    expression,
                    call,
                )
                .is_some_and(|callee| {
                    callee.name.source_span() == enclosing_machine.name.source_span()
                })
                || (!call.receiver.is_valid()
                    && call_unqualified_name(syntax, call)
                        == enclosing_machine.name.as_str(syntax));
            if is_self_call {
                let mut argument_terms = Vec::with_capacity(argument_handles.len());
                for &arg_h in argument_handles {
                    argument_terms.push(lower_fuel_expr(
                        env.deeper(),
                        signature,
                        arg_h,
                        bindings,
                        value_bindings,
                        mode,
                        in_progress,
                    )?);
                }
                match mode {
                    FuelCallMode::Zero {
                        default,
                        measure,
                        order,
                        owner_symbol,
                        owner_name,
                        formals_count,
                        defining_premises,
                        branch_facts,
                        branch_citations,
                        extra_binders,
                    } => {
                        let mut reader = Reader {
                            context,
                            carrier,
                            signature,
                            binders: Vec::new(),
                            applications: Vec::new(),
                            declared_functions: Vec::new(),
                            inline_reduce: true,
                        };
                        if let Some(&measure_expr) = argument_handles.get(*measure)
                            && let Some(Value::Term(next_op)) =
                                reader.proof_value(measure_expr, value_bindings, 0)
                        {
                            drop(reader);
                            let (zero_index, succ_index) =
                                natural_zero_and_succ(carrier).expect("natural data");
                            let nat = signature.arena.insert(Term::Constant {
                                declaration: carrier.data,
                                levels: Vec::new(),
                            });
                            let zero = signature.arena.insert(Term::Constant {
                                declaration: carrier
                                    .shape
                                    .constructor_entry(carrier.data, zero_index),
                                levels: Vec::new(),
                            });
                            let succ = signature.arena.insert(Term::Constant {
                                declaration: carrier
                                    .shape
                                    .constructor_entry(carrier.data, succ_index),
                                levels: Vec::new(),
                            });
                            let monus = signature.arena.insert(Term::Constant {
                                declaration: *order,
                                levels: Vec::new(),
                            });
                            let total_binders = *formals_count + *extra_binders;
                            let next_term = carrier.term_with_extra(
                                signature,
                                &next_op,
                                *formals_count,
                                *extra_binders,
                            );
                            let ranked_term = signature
                                .arena
                                .insert(Term::Variable((total_binders - 1 - *measure) as u32));
                            let succ_next = signature.arena.apply_arguments(succ, &[next_term]);
                            let diff = signature
                                .arena
                                .apply_arguments(monus, &[succ_next, ranked_term]);
                            let goal = signature.arena.insert(Term::Id {
                                ty: nat,
                                left: diff,
                                right: zero,
                            });
                            let mut all_premises: Vec<TermHandle> = defining_premises
                                .iter()
                                .map(|&premise| {
                                    shift(&mut signature.arena, premise, 0, *extra_binders as u32)
                                })
                                .collect();
                            all_premises.extend(branch_facts.iter().copied());
                            let formals = vec![nat; total_binders];
                            let prop = statement(signature, &formals, &all_premises, goal);
                            let call_span = syntax.expressions.source_span(expression);
                            let statement_index = signature.declarations.len() as u32;
                            let law_idx = signature.laws.len() as u32;
                            signature.entries.push(SignatureEntry {
                                kind: SignatureEntryKind::Statement { law: law_idx },
                                name: format!("{owner_name}#descent_{law_idx}").into_boxed_str(),
                            });
                            signature
                                .declarations
                                .push(Declaration::assumption(0, prop));
                            signature.laws.push(Law {
                                machine: SymbolHandle::from_parts(*owner_symbol, 1),
                                clause: law_idx,
                                statement: statement_index,
                                formals,
                                premises: all_premises,
                                goal,
                                declared: None,
                                proof: LawProof::Direct(LawCase {
                                    citations: branch_citations.clone(),
                                    field_names: Vec::new(),
                                    source: Some(call_span),
                                    split: None,
                                }),
                                formal_names: Vec::new(),
                                machine_name: Box::from(*owner_name),
                                text: format!(
                                    "the descent of `{owner_name}` at its recursive call"
                                )
                                .into_boxed_str(),
                                source: Some(call_span),
                            });
                        }
                        return Some(*default);
                    }
                    FuelCallMode::Step { step_hyp } => {
                        return Some(signature.arena.apply_arguments(*step_hyp, &argument_terms));
                    }
                    FuelCallMode::Ranked { over_fuel, measure } => {
                        let head = signature.arena.insert(Term::Constant {
                            declaration: *over_fuel,
                            levels: Vec::new(),
                        });
                        let mut full_arguments = vec![*argument_terms.get(*measure)?];
                        full_arguments.extend(argument_terms);
                        return Some(signature.arena.apply_arguments(head, &full_arguments));
                    }
                }
            }
            let target_symbol = target_symbol_opt?;
            let callee_machine = crate::side_table_lowering::contracts::resolved_inline_machine(
                context,
                None,
                &[],
                expression,
                call,
            )
            .or_else(|| {
                let item = context.item_for_symbol(target_symbol)?;
                match syntax.items.item(item) {
                    Item::Machine(target_machine) => Some(target_machine),
                    _ => None,
                }
            })?;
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
            for &arg_h in argument_handles {
                let argument = lower_fuel_expr(
                    env.deeper(),
                    signature,
                    arg_h,
                    bindings,
                    value_bindings,
                    mode,
                    in_progress,
                )?;
                function = signature.arena.insert(Term::Apply { function, argument });
            }
            Some(function)
        }
        _ => None,
    }
}

fn build_guarded_definition(
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    spec: GuardedDefinitionSpec<'_>,
) -> Option<TermHandle> {
    let GuardedDefinitionSpec {
        machine_name,
        order,
        result_ty,
        ranked,
        rest,
        step,
        all,
        scope,
        body,
    } = spec;
    let outer = scope.len() as u32;
    let monus = signature.arena.insert(Term::Constant {
        declaration: order,
        levels: Vec::new(),
    });
    let nat = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let own: Vec<TermHandle> = (0..all)
        .map(|position| signature.arena.insert(Term::Variable(all - 1 - position)))
        .collect();
    let variables: Vec<TermHandle> = (0..outer)
        .map(|at| signature.arena.insert(Term::Variable(outer - 1 - at)))
        .collect();
    let mut landing = result_ty;
    for &var_ty in scope.iter().rev() {
        landing = signature.arena.insert(Term::Pi {
            domain: var_ty,
            codomain: landing,
        });
    }
    let motive = signature.arena.insert(Term::Lambda {
        domain: nat,
        body: landing,
    });
    let branches: Vec<TermHandle> = (0..carrier.shape.cases())
        .map(|case| {
            let mut branch = if carrier.shape.arity(case) == 0 {
                signature.arena.apply_arguments(step, &own)
            } else {
                body
            };
            for &var_ty in scope.iter().rev() {
                branch = signature.arena.insert(Term::Lambda {
                    domain: var_ty,
                    body: branch,
                });
            }
            carrier
                .shape
                .branch(&mut signature.arena, carrier.data, motive, case, branch)
        })
        .collect();
    let tree = signature.arena.insert(Term::Variable(outer));
    let induction =
        carrier
            .shape
            .induct(&mut signature.arena, carrier.data, motive, &branches, tree);
    let mut term = signature.arena.apply_arguments(induction, &variables);
    let mut function_type = result_ty;
    for &var_ty in scope.iter().rev() {
        term = signature.arena.insert(Term::Lambda {
            domain: var_ty,
            body: term,
        });
        function_type = signature.arena.insert(Term::Pi {
            domain: var_ty,
            codomain: function_type,
        });
    }
    term = signature.arena.insert(Term::Lambda {
        domain: nat,
        body: term,
    });
    function_type = signature.arena.insert(Term::Pi {
        domain: nat,
        codomain: function_type,
    });
    let subject = signature.arena.apply_arguments(monus, &[ranked, rest]);
    let entry = u32::try_from(signature.declarations.len()).ok()?;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Function {
            machine: SymbolHandle::from_parts(0, 0),
            cases: Some(FunctionCases {
                data: carrier.data,
                subject: 0,
                arity: outer + 1,
                motive,
                branches,
            }),
        },
        name: format!("{machine_name} guarded").into_boxed_str(),
    });
    signature
        .declarations
        .push(Declaration::definition(0, function_type, term));
    let head = signature.arena.insert(Term::Constant {
        declaration: entry,
        levels: Vec::new(),
    });
    let mut operands = vec![subject];
    operands.extend(variables);
    Some(signature.arena.apply_arguments(head, &operands))
}

pub(super) fn collect_body_script<'syntax>(
    env: FuelLoweringEnv<'_, 'syntax>,
    signature: &mut MathematicalSignature,
    target: FuelMachineTarget<'_, 'syntax>,
    extra_fields: usize,
    function_conformance_keys: &[(u32, ConformanceKey)],
    in_progress: &mut Vec<u32>,
    fuel_ctx: &mut FuelContext,
) -> Option<LawCase> {
    let FuelLoweringEnv { context, carrier } = env;
    let FuelMachineTarget {
        symbol: law_symbol,
        machine,
        state,
        parameters,
        formals_count,
    } = target;
    let syntax = context.syntax;
    let mut bindings: Vec<(String, Value)> = parameters
        .iter()
        .enumerate()
        .map(|(param_index, parameter)| {
            (
                parameter.name.as_str(syntax).to_owned(),
                Value::Term(Operand::Formal(param_index)),
            )
        })
        .collect();
    let mut citations = Vec::new();
    let mut split = None;
    for &stmt_h in syntax.items.statements(state.statements) {
        if let StatementNode::LocalData(local_handle) = syntax.statements.statement(stmt_h)
            && let local = syntax.statements.local_data(*local_handle)
            && local.initial_value.is_valid()
        {
            let mut reader = Reader {
                context,
                carrier,
                signature,
                binders: Vec::new(),
                applications: Vec::new(),
                declared_functions: Vec::new(),
                inline_reduce: true,
            };
            if let Some(initial_value) = reader.proof_value(local.initial_value, &bindings, 0) {
                bindings.push((local.name.as_str(syntax).to_owned(), initial_value));
            }
            continue;
        }
        if !collect_case_body_from_statement(
            context,
            carrier,
            signature,
            law_symbol,
            machine,
            stmt_h,
            &bindings,
            formals_count,
            extra_fields,
            None,
            function_conformance_keys,
            in_progress,
            &mut citations,
            &mut split,
            fuel_ctx,
        ) {
            return None;
        }
    }
    Some(LawCase {
        citations,
        field_names: Vec::new(),
        source: Some(machine.name.source_span()),
        split,
    })
}

fn collect_equation_case_script<'syntax>(
    env: FuelLoweringEnv<'_, 'syntax>,
    signature: &mut MathematicalSignature,
    target: FuelMachineTarget<'_, 'syntax>,
    measure: usize,
    ranked_case: usize,
    extra_fields: usize,
    fuel_ctx: &mut FuelContext,
) -> Option<LawCase> {
    let FuelLoweringEnv { context, carrier } = env;
    let FuelMachineTarget {
        symbol: law_symbol,
        machine,
        state,
        parameters,
        ..
    } = target;
    let syntax = context.syntax;
    let count = parameters.len();
    let statements = syntax.items.statements(state.statements);
    if let Some(last) = statements.last()
        && let StatementNode::Dispatch(dispatch_h) = syntax.statements.statement(*last)
        && let dispatch = syntax.statements.dispatch(*dispatch_h)
        && let [subj_expr] = syntax.statements.expression_handles(dispatch.subjects)
        && let ExpressionNode::Name { members, .. } = syntax.expressions.expression(*subj_expr)
        && let [ident] = syntax.expressions.identifier_path_members(*members)
        && ident.as_str(syntax) == parameters[measure].name.as_str(syntax)
    {
        let expected_variant = (carrier.symbol, u32::try_from(ranked_case).ok()?);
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
        let mut bindings: Vec<(String, Value)> = parameters
            .iter()
            .enumerate()
            .map(|(param_index, parameter)| {
                (
                    parameter.name.as_str(syntax).to_owned(),
                    Value::Term(Operand::Formal(param_index)),
                )
            })
            .collect();
        if let [pattern] = arm.patterns.as_ref()
            && let MatchPattern::Destructure(destructure) = &pattern.pattern
        {
            let case_field_names = carrier.case_fields(ranked_case);
            for (position, field_pattern) in syntax
                .expressions
                .match_fields(destructure.fields)
                .iter()
                .enumerate()
            {
                let field_name = field_pattern.member.as_str(syntax);
                let field_index = if field_name.is_empty() {
                    (position < case_field_names.len()).then_some(position)?
                } else {
                    case_field_names
                        .iter()
                        .position(|&expected_field| expected_field == field_name)?
                };
                let MatchFieldAction::Bind(bind_ident) = &field_pattern.action else {
                    continue;
                };
                bindings.push((
                    saved_subject_field_key(case_field_names[field_index]),
                    Value::Term(Operand::CaseField(field_index)),
                ));
                bindings.push((
                    bind_ident.as_str(syntax).to_owned(),
                    Value::Term(Operand::CaseField(field_index)),
                ));
            }
        }
        let mut citations = Vec::new();
        let mut split = None;
        let mut in_progress = vec![law_symbol];
        if let Some(target_expr) = syntax.statements.transition_target(arm.target).expression()
            && !collect_case_body_from_expr(
                context,
                carrier,
                signature,
                law_symbol,
                machine,
                target_expr,
                &bindings,
                count,
                extra_fields,
                None,
                &[],
                &mut in_progress,
                &mut citations,
                &mut split,
                fuel_ctx,
            )
        {
            return None;
        }
        return Some(LawCase {
            citations,
            field_names: Vec::new(),
            source: Some(machine.name.source_span()),
            split,
        });
    }
    let mut in_progress = vec![law_symbol];
    collect_body_script(
        env,
        signature,
        FuelMachineTarget {
            formals_count: count,
            ..target
        },
        extra_fields,
        &[],
        &mut in_progress,
        fuel_ctx,
    )
}

fn declare_carrier_function_by_fuel<'syntax>(
    env: FuelLoweringEnv<'_, 'syntax>,
    signature: &mut MathematicalSignature,
    id: MachineId,
    target: FuelMachineTarget<'_, 'syntax>,
    measure: usize,
    in_progress: &mut Vec<u32>,
    fuel_ctx: &mut FuelContext,
) -> Checked<Option<u32>> {
    let FuelLoweringEnv { context, carrier } = env;
    let FuelMachineTarget {
        symbol: machine_symbol,
        machine,
        state,
        parameters,
        ..
    } = target;
    let syntax = context.syntax;
    let order = find_natural_order(context, carrier, signature, id, machine)?;
    let (zero_index, succ_index) = natural_zero_and_succ(carrier).expect("natural data");
    let count = parameters.len();
    let nat = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let zero_ctor = signature.arena.insert(Term::Constant {
        declaration: carrier.shape.constructor_entry(carrier.data, zero_index),
        levels: Vec::new(),
    });
    let formal_names: Vec<String> = parameters
        .iter()
        .map(|parameter| parameter.name.as_str(syntax).to_owned())
        .collect();
    let base_values: Vec<(String, Value)> = formal_names
        .iter()
        .enumerate()
        .map(|(param_index, formal_name)| {
            (
                formal_name.clone(),
                Value::Term(Operand::Formal(param_index)),
            )
        })
        .collect();
    let mut defining_premises = Vec::new();
    if let Some(facts) = proof_facts(syntax, machine, state) {
        let mut reader = Reader {
            context,
            carrier,
            signature,
            binders: parameters
                .iter()
                .map(|parameter| parameter.name.as_str(syntax))
                .collect(),
            applications: Vec::new(),
            declared_functions: Vec::new(),
            inline_reduce: true,
        };
        let mut eqs = Vec::new();
        for (kind, expression) in facts {
            if kind == CapabilityContractKind::Requires
                && let Some(eq) = lower_clause_equation(&mut reader, expression, &base_values)
            {
                eqs.push(eq);
            }
        }
        drop(reader);
        for eq in eqs {
            defining_premises.push(carrier.equation(signature, &eq, count));
        }
    }
    let types = vec![nat; count];
    let mut landing = nat;
    for &ty in types.iter().rev() {
        landing = signature.arena.insert(Term::Pi {
            domain: ty,
            codomain: landing,
        });
    }
    let motive = signature.arena.insert(Term::Lambda {
        domain: nat,
        body: landing,
    });
    let all = count as u32;
    let initial_bindings: Vec<(String, TermHandle)> = formal_names
        .iter()
        .enumerate()
        .map(|(param_index, formal_name)| {
            (
                formal_name.clone(),
                signature
                    .arena
                    .insert(Term::Variable((count - 1 - param_index) as u32)),
            )
        })
        .collect();
    let mut branches = Vec::with_capacity(carrier.shape.cases());
    let machine_name = machine.name.as_str(syntax);
    for case in 0..carrier.shape.cases() {
        let step_field = carrier
            .shape
            .fields(case)
            .iter()
            .enumerate()
            .find_map(|(fi, field)| matches!(field, PlainField::Recursive).then_some(fi as u32));
        let step = step_field.and_then(|fi| {
            carrier
                .shape
                .hypothesis(&mut signature.arena, case, fi, all)
        });
        let mut scope_types = carrier
            .shape
            .field_types(&mut signature.arena, carrier.data, case);
        scope_types.extend(vec![landing; carrier.shape.hypotheses(case) as usize]);
        scope_types.extend(types.iter().copied());
        let mut mode = if let Some(step_hyp) = step {
            FuelCallMode::Step { step_hyp }
        } else {
            FuelCallMode::Zero {
                default: zero_ctor,
                measure,
                order,
                owner_symbol: machine_symbol,
                owner_name: machine_name,
                formals_count: count,
                defining_premises: &defining_premises,
                branch_facts: Vec::new(),
                branch_citations: Vec::new(),
                extra_binders: 0,
            }
        };
        let Some(mut branch) = lower_fuel_state_body(
            FuelExprContext {
                context,
                carrier,
                enclosing_machine: machine,
                machine_symbol,
                ret_ty: nat,
                scope_types: &scope_types,
                depth: 0,
            },
            signature,
            state,
            &initial_bindings,
            &base_values,
            &mut mode,
            in_progress,
        ) else {
            return Ok(None);
        };
        if let Some(step_hyp) = step {
            let ranked = signature
                .arena
                .insert(Term::Variable((count - 1 - measure) as u32));
            let rest = carrier.shape.field(&mut signature.arena, case, 0, all);
            let Some(guarded) = build_guarded_definition(
                carrier,
                signature,
                GuardedDefinitionSpec {
                    machine_name,
                    order,
                    result_ty: nat,
                    ranked,
                    rest,
                    step: step_hyp,
                    all,
                    scope: &scope_types,
                    body: branch,
                },
            ) else {
                return Ok(None);
            };
            branch = guarded;
        }
        for &ty in types.iter().rev() {
            branch = signature.arena.insert(Term::Lambda {
                domain: ty,
                body: branch,
            });
        }
        branches.push(carrier.shape.branch(
            &mut signature.arena,
            carrier.data,
            motive,
            case,
            branch,
        ));
    }
    let tree = signature.arena.insert(Term::Variable(all));
    let induction =
        carrier
            .shape
            .induct(&mut signature.arena, carrier.data, motive, &branches, tree);
    let own: Vec<TermHandle> = (0..all)
        .map(|position| signature.arena.insert(Term::Variable(all - 1 - position)))
        .collect();
    let mut fuel_term = signature.arena.apply_arguments(induction, &own);
    let mut fuel_type = nat;
    for &ty in types.iter().rev() {
        fuel_term = signature.arena.insert(Term::Lambda {
            domain: ty,
            body: fuel_term,
        });
        fuel_type = signature.arena.insert(Term::Pi {
            domain: ty,
            codomain: fuel_type,
        });
    }
    fuel_term = signature.arena.insert(Term::Lambda {
        domain: nat,
        body: fuel_term,
    });
    fuel_type = signature.arena.insert(Term::Pi {
        domain: nat,
        codomain: fuel_type,
    });
    let Some(over_fuel) = u32::try_from(signature.declarations.len()).ok() else {
        return Ok(None);
    };
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Function {
            machine: SymbolHandle::from_parts(0, 0),
            cases: Some(FunctionCases {
                data: carrier.data,
                subject: 0,
                arity: all + 1,
                motive,
                branches,
            }),
        },
        name: format!("{machine_name} over fuel").into_boxed_str(),
    });
    signature
        .declarations
        .push(Declaration::definition(0, fuel_type, fuel_term));

    let order_lemma = find_order_lemma(context, carrier, signature, id, machine, order)?;
    let total = 1 + count;
    let bound_formals = vec![nat; total];
    let head = signature.arena.insert(Term::Constant {
        declaration: over_fuel,
        levels: Vec::new(),
    });
    let monus = signature.arena.insert(Term::Constant {
        declaration: order,
        levels: Vec::new(),
    });
    let at = |arena: &mut mathematical_kernel::TermArena, position: usize, depth: usize| {
        arena.insert(Term::Variable((depth - 1 - position) as u32))
    };
    let ranked_pos = 1 + measure;
    let mut at_fuel_arguments = vec![at(&mut signature.arena, 0, total)];
    let mut at_ranked_arguments = vec![at(&mut signature.arena, ranked_pos, total)];
    for position in 1..total {
        let var_term = at(&mut signature.arena, position, total);
        at_fuel_arguments.push(var_term);
        at_ranked_arguments.push(var_term);
    }
    let bound_left = signature.arena.apply_arguments(head, &at_fuel_arguments);
    let bound_right = signature.arena.apply_arguments(head, &at_ranked_arguments);
    let bound_goal = signature.arena.insert(Term::Id {
        ty: nat,
        left: bound_left,
        right: bound_right,
    });
    let ranked_t = at(&mut signature.arena, ranked_pos, total);
    let fuel_t = at(&mut signature.arena, 0, total);
    let reached_lhs = signature.arena.apply_arguments(monus, &[ranked_t, fuel_t]);
    let bound_premise = signature.arena.insert(Term::Id {
        ty: nat,
        left: reached_lhs,
        right: zero_ctor,
    });
    let ranked_in = at(&mut signature.arena, ranked_pos, total + 1);
    let rest_in = at(&mut signature.arena, total, total + 1);
    let guard_term = signature
        .arena
        .apply_arguments(monus, &[ranked_in, rest_in]);
    let same_cite = Citation {
        evidence: Evidence::Hypothesis { field: 0, at: None },
        arguments: (1..total)
            .map(|position| at(&mut signature.arena, position, total + 1))
            .collect(),
        descent: None,
    };
    let last_cite = Citation {
        evidence: Evidence::Statement(order_lemma),
        arguments: vec![
            at(&mut signature.arena, ranked_pos, total + 2),
            at(&mut signature.arena, total, total + 2),
            at(&mut signature.arena, total + 1, total + 2),
        ],
        descent: None,
    };
    let mut bound_guarded = vec![LawCase::default(); carrier.shape.cases()];
    bound_guarded[zero_index].citations.push(same_cite);
    bound_guarded[succ_index].citations.push(last_cite);
    let mut bound_cases = vec![LawCase::default(); carrier.shape.cases()];
    bound_cases[succ_index].split = Some(LawSplit {
        subject: SplitSubject::Value(guard_term),
        data: carrier.data,
        cases: bound_guarded,
    });
    let bound_prop = statement(signature, &bound_formals, &[bound_premise], bound_goal);
    let bound_entry = signature.declarations.len() as u32;
    let bound_law_index = signature.laws.len() as u32;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Statement {
            law: bound_law_index,
        },
        name: format!("{machine_name} fuel bound").into_boxed_str(),
    });
    signature
        .declarations
        .push(Declaration::assumption(0, bound_prop));
    let mut bound_names: Vec<Box<str>> = vec![Box::from("fuel")];
    bound_names.extend(formal_names.iter().map(|name| Box::from(name.as_str())));
    signature.laws.push(Law {
        machine: SymbolHandle::from_parts(machine_symbol, 1),
        clause: 0,
        statement: bound_entry,
        formals: bound_formals,
        premises: vec![bound_premise],
        goal: bound_goal,
        declared: None,
        proof: LawProof::Cases {
            formal: 0,
            data: carrier.data,
            cases: bound_cases,
            mutual: Vec::new(),
        },
        formal_names: bound_names,
        machine_name: Box::from(machine_name),
        text: Box::from("fuel that reaches the ranked argument gives the machine's own result"),
        source: Some(machine.name.source_span()),
    });

    let [guard_lemma, exhausted_lemma, step_lemma] =
        find_equation_lemmas(context, carrier, signature, id, machine, order)?;
    let mut ranked_mode = FuelCallMode::Ranked { over_fuel, measure };
    let Some(unfolded) = lower_fuel_state_body(
        FuelExprContext {
            context,
            carrier,
            enclosing_machine: machine,
            machine_symbol,
            ret_ty: nat,
            scope_types: &types,
            depth: 0,
        },
        signature,
        state,
        &initial_bindings,
        &base_values,
        &mut ranked_mode,
        in_progress,
    ) else {
        return Ok(None);
    };
    let mut eq_left_arguments = vec![own[measure]];
    eq_left_arguments.extend(own.iter().copied());
    let eq_left = signature.arena.apply_arguments(head, &eq_left_arguments);
    let eq_goal = signature.arena.insert(Term::Id {
        ty: nat,
        left: eq_left,
        right: unfolded,
    });
    let saved_unf = fuel_ctx.unfolding.replace(UnfoldingMode::Equation {
        machine_symbol,
        measure,
        bound: bound_entry,
        exhausted: exhausted_lemma,
        step: step_lemma,
        successor: false,
    });
    let at_zero =
        collect_equation_case_script(env, signature, target, measure, zero_index, 0, fuel_ctx);
    fuel_ctx.unfolding = Some(UnfoldingMode::Equation {
        machine_symbol,
        measure,
        bound: bound_entry,
        exhausted: exhausted_lemma,
        step: step_lemma,
        successor: true,
    });
    let at_succ =
        collect_equation_case_script(env, signature, target, measure, succ_index, 2, fuel_ctx);
    fuel_ctx.unfolding = saved_unf;
    let (Some(at_zero), Some(at_succ)) = (at_zero, at_succ) else {
        return Ok(None);
    };
    let eq_ranked = signature
        .arena
        .insert(Term::Variable((count - 1 - measure) as u32 + 1));
    let eq_rest = signature.arena.insert(Term::Variable(0));
    let eq_guard_val = signature
        .arena
        .apply_arguments(monus, &[eq_ranked, eq_rest]);
    let mut eq_guarded = vec![LawCase::default(); carrier.shape.cases()];
    eq_guarded[zero_index].citations.push(Citation {
        evidence: Evidence::Statement(guard_lemma),
        arguments: vec![eq_rest],
        descent: None,
    });
    eq_guarded[succ_index] = at_succ;
    let mut eq_cases = vec![LawCase::default(); carrier.shape.cases()];
    eq_cases[zero_index] = at_zero;
    eq_cases[succ_index].split = Some(LawSplit {
        subject: SplitSubject::Value(eq_guard_val),
        data: carrier.data,
        cases: eq_guarded,
    });
    let eq_prop = statement(signature, &types, &defining_premises, eq_goal);
    let eq_entry = signature.declarations.len() as u32;
    let eq_law_index = signature.laws.len() as u32;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Statement { law: eq_law_index },
        name: format!("{machine_name} recursive equation").into_boxed_str(),
    });
    signature
        .declarations
        .push(Declaration::assumption(0, eq_prop));
    signature.laws.push(Law {
        machine: SymbolHandle::from_parts(machine_symbol, 1),
        clause: 0,
        statement: eq_entry,
        formals: types.clone(),
        premises: defining_premises,
        goal: eq_goal,
        declared: None,
        proof: LawProof::Cases {
            formal: measure as u32,
            data: carrier.data,
            cases: eq_cases,
            mutual: Vec::new(),
        },
        formal_names: formal_names
            .into_iter()
            .map(String::into_boxed_str)
            .collect(),
        machine_name: Box::from(machine_name),
        text: Box::from("the machine is its body with each recursive call the machine itself"),
        source: Some(machine.name.source_span()),
    });

    let mut fn_term = eq_left;
    let mut function_type = nat;
    for &ty in types.iter().rev() {
        fn_term = signature.arena.insert(Term::Lambda {
            domain: ty,
            body: fn_term,
        });
        function_type = signature.arena.insert(Term::Pi {
            domain: ty,
            codomain: function_type,
        });
    }
    let Some(fn_decl) = u32::try_from(signature.declarations.len()).ok() else {
        return Ok(None);
    };
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Function {
            machine: SymbolHandle::from_parts(machine_symbol, 1),
            cases: None,
        },
        name: Box::from(machine_name),
    });
    signature
        .declarations
        .push(Declaration::definition(0, function_type, fn_term));
    fuel_ctx.fueled.push(FueledMachine {
        machine_symbol,
        over_fuel,
        measure,
        order,
        equation_stmt: eq_entry,
    });
    Ok(Some(fn_decl))
}

pub(super) fn lower_fuel_law_goal<'syntax>(
    context: &SideTableContext<'syntax>,
    carrier: &Inductive<'syntax>,
    signature: &mut MathematicalSignature,
    state: &'syntax State,
    expression_handle: ExpressionHandle,
    over_fuel: u32,
    count: usize,
) -> Option<TermHandle> {
    let syntax = context.syntax;
    let parameters: Vec<_> = syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .map(|&param_handle| syntax.items.state_parameter(param_handle))
        .collect();
    if parameters.len() != count {
        return None;
    }
    let mut bindings = Vec::with_capacity(count + 1);
    let mut result_arguments = vec![Operand::Formal(0)];
    for (parameter_index, parameter) in parameters.iter().enumerate() {
        bindings.push((
            parameter.name.as_str(syntax).to_owned(),
            Value::Term(Operand::Formal(1 + parameter_index)),
        ));
        result_arguments.push(Operand::Formal(1 + parameter_index));
    }
    bindings.push((
        "result".to_owned(),
        Value::Term(Operand::Apply(over_fuel, result_arguments)),
    ));
    let mut reader = Reader {
        context,
        carrier,
        signature,
        binders: Vec::new(),
        applications: Vec::new(),
        declared_functions: Vec::new(),
        inline_reduce: true,
    };
    let eq = lower_clause_equation(&mut reader, expression_handle, &bindings)?;
    drop(reader);
    Some(carrier.equation(signature, &eq, 1 + count))
}

pub(super) fn build_within_info<'syntax>(
    env: FuelLoweringEnv<'_, 'syntax>,
    signature: &mut MathematicalSignature,
    id: MachineId,
    target: FuelMachineTarget<'_, 'syntax>,
    function_conformance_keys: &[(u32, ConformanceKey)],
    in_progress: &mut Vec<u32>,
    fuel_ctx: &mut FuelContext,
) -> Checked<WithinInfo> {
    let FuelLoweringEnv { context, carrier } = env;
    let FuelMachineTarget {
        symbol: law_symbol,
        machine,
        parameters,
        ..
    } = target;
    let syntax = context.syntax;
    let measure = ranking_formal_index(syntax, machine, parameters).ok_or_else(|| {
        crate::reject(
            id,
            crate::SourceOrigin::of(machine.name.source_span()),
            "law that cites itself without a ranking on one formal",
        )
    })?;
    let order = find_natural_order(context, carrier, signature, id, machine)?;
    let [exhausted, step, sub_self] =
        find_within_lemmas(context, carrier, signature, id, machine, order)?;
    let saved = fuel_ctx.unfolding.replace(UnfoldingMode::Within {
        machine_symbol: law_symbol,
        measure,
        exhausted,
        step,
        successor: false,
    });
    let zero = collect_body_script(
        env,
        signature,
        target,
        0,
        function_conformance_keys,
        in_progress,
        fuel_ctx,
    );
    fuel_ctx.unfolding = Some(UnfoldingMode::Within {
        machine_symbol: law_symbol,
        measure,
        exhausted,
        step,
        successor: true,
    });
    let successor = collect_body_script(
        env,
        signature,
        target,
        2,
        function_conformance_keys,
        in_progress,
        fuel_ctx,
    );
    fuel_ctx.unfolding = saved;
    let (Some(zero), Some(successor)) = (zero, successor) else {
        return Err(Unserved::Contract("unsupported recursive data law").at_machine(id));
    };
    Ok(WithinInfo {
        order,
        measure,
        zero,
        successor,
        sub_self,
    })
}

pub(super) fn emit_within_law(
    carrier: &Inductive<'_>,
    signature: &mut MathematicalSignature,
    within: &WithinInfo,
    spec: WithinLawSpec<'_>,
    text: String,
) -> Option<u32> {
    let WithinLawSpec {
        owner,
        types,
        own_premises,
        goal,
        formal_names,
        machine_name,
        source,
    } = spec;
    let (zero_index, succ_index) = natural_zero_and_succ(carrier)?;
    let count = types.len();
    let nat = signature.arena.insert(Term::Constant {
        declaration: carrier.data,
        levels: Vec::new(),
    });
    let zero_ctor = signature.arena.insert(Term::Constant {
        declaration: carrier.shape.constructor_entry(carrier.data, zero_index),
        levels: Vec::new(),
    });
    let monus = signature.arena.insert(Term::Constant {
        declaration: within.order,
        levels: Vec::new(),
    });
    let ranked = signature
        .arena
        .insert(Term::Variable((count - 1 - within.measure) as u32));
    let fuel = signature.arena.insert(Term::Variable(count as u32));
    let reached_lhs = signature.arena.apply_arguments(monus, &[ranked, fuel]);
    let reached = signature.arena.insert(Term::Id {
        ty: nat,
        left: reached_lhs,
        right: zero_ctor,
    });
    let mut premises = own_premises.to_vec();
    premises.push(reached);
    let ranked_in = signature
        .arena
        .insert(Term::Variable((count - 1 - within.measure) as u32 + 1));
    let rest = signature.arena.insert(Term::Variable(0));
    let guard = signature.arena.apply_arguments(monus, &[ranked_in, rest]);
    let same = Citation {
        evidence: Evidence::Hypothesis { field: 0, at: None },
        arguments: (0..count)
            .map(|position| {
                signature
                    .arena
                    .insert(Term::Variable((count - position) as u32))
            })
            .collect(),
        descent: None,
    };
    let mut guarded = vec![LawCase::default(); carrier.shape.cases()];
    guarded[zero_index].citations.push(same);
    guarded[succ_index] = within.successor.clone();
    let mut cases = vec![LawCase::default(); carrier.shape.cases()];
    cases[zero_index] = within.zero.clone();
    cases[succ_index].split = Some(LawSplit {
        subject: SplitSubject::Value(guard),
        data: carrier.data,
        cases: guarded,
    });
    let mut formals = vec![nat];
    formals.extend_from_slice(types);
    let prop = statement(signature, &formals, &premises, goal);
    let entry = u32::try_from(signature.declarations.len()).ok()?;
    let law_index = u32::try_from(signature.laws.len()).ok()?;
    signature.entries.push(SignatureEntry {
        kind: SignatureEntryKind::Statement { law: law_index },
        name: format!("{machine_name} within fuel").into_boxed_str(),
    });
    signature
        .declarations
        .push(Declaration::assumption(0, prop));
    let mut names: Vec<Box<str>> = vec![Box::from("fuel")];
    names.extend(formal_names.iter().map(|name| Box::from(*name)));
    signature.laws.push(Law {
        machine: SymbolHandle::from_parts(owner, 1),
        clause: 0,
        statement: entry,
        formals,
        premises,
        goal,
        declared: None,
        proof: LawProof::Cases {
            formal: 0,
            data: carrier.data,
            cases,
            mutual: Vec::new(),
        },
        formal_names: names,
        machine_name: Box::from(machine_name),
        text: text.into_boxed_str(),
        source,
    });
    Some(entry)
}
