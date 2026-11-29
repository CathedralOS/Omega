use crate::read::refuse_at;
/*
A clause that calls a pure, total declaration can name the result even when
the declaration has no body. The term records the selected operation, its
supplying record, and each typed argument. A cited law can then prove an
identity about those results for an arbitrary carrier.

For a closed scalar helper such as `domain bool::Held requires premise(self);`,
the reader can also compute the term by reading the helper's body with its
formal parameters bound to the caller's arguments.

`wiki/spec/language/domains.md`: "Eligible total, pure machine calls may
occur as denotational value terms inside propositions", and "Predicate calls
retain their ordinary formation and evaluation obligations."
`wiki/spec/terminal-psi/fact_validity.md`: "Pure call congruence requires the
same admitted operation and unchanged argument values". Unfolding meets that
requirement by construction: two calls of one machine on the same argument
terms unfold to the same proposition, and no fact about the call outlives its
argument terms.

Only a machine whose meaning is exactly one body expression the clause reader
itself accepts is unfolded, so the call adds no operation a clause could not
already state. The callee must be closed (no type parameters or static
arguments) and end in a single value expression. Scalar arguments retain
their exact qualification through the call. Proof-only IEEE views may
declare result guarantees that their checked body establishes for every
input (`float_meaning`). The caller must establish each precondition before
unfolding the body. Recursion through unfolding is refused.
*/

use crate::source_state::expression::TableCallExpression;
use semantic_vocabulary::{MachineId, ScalarTerm, ValueId};
use symbols::{SymbolHandle, SymbolKind};
use terminal_check_tables::Checked;

use super::Program;
use super::clause_terms::ClauseUse;
use super::contracts::{ClauseScope, ResultTerm};
use crate::Unserved;
use crate::body::{Qualification, ValueType};

/// A called machine prepared for unfolding: its parameter bindings, its body
/// expression and its declared result.
pub(super) struct Unfolded<R> {
    pub(super) machine: SymbolHandle,
    pub(super) bound: Vec<(SymbolHandle, ScalarTerm)>,
    pub(super) body: crate::source_state::expression::ExpressionHandle,
    pub(super) result: R,
}

/// A called machine prepared for clause unfolding, including optional record
/// formal slots and preconditions that must be established by the enclosing
/// machine's `requires`.
pub(super) struct UnfoldedCall {
    pub(super) qualifications: Vec<(usize, Qualification)>,
    pub(super) machine: SymbolHandle,
    pub(super) bound: Vec<(SymbolHandle, ScalarTerm)>,
    pub(super) callee_slots: Vec<super::Slot>,
    pub(super) formal_fields: bool,
    pub(super) requires: Vec<crate::source_state::expression::ExpressionHandle>,
    pub(super) body: crate::source_state::expression::ExpressionHandle,
    pub(super) result: ValueType,
}

/// A scalar term forms all its operands. Track substitutions during its
/// expansion so only discarded arguments need a separate formation clause.
pub(super) struct Unfolding {
    /// Plain formals need no domain record. Qualified entries follow the
    /// order of the scalar arguments substituted into the predicate body.
    qualifications: Vec<(usize, Qualification)>,
    machine: SymbolHandle,
    used: Vec<bool>,
}

impl Unfolding {
    pub(super) fn new(
        machine: SymbolHandle,
        arguments: usize,
        qualifications: Vec<(usize, Qualification)>,
    ) -> Self {
        Self {
            machine,
            qualifications,
            used: vec![false; arguments],
        }
    }
}

impl Program<'_> {
    /// Read `body` with `machine` marked as being unfolded, refusing a
    /// machine that is already being unfolded: a recursive predicate has no
    /// finite unfolding.
    pub(super) fn within_unfolding<T>(
        &mut self,
        id: MachineId,
        frame: Unfolding,
        body: impl FnOnce(&mut Self) -> Checked<T>,
    ) -> Checked<(T, Vec<bool>)> {
        self.unfolding_calls.push(frame);
        let outer_premises = self.enclosing_requires.len();
        let read = body(self);
        self.enclosing_requires.truncate(outer_premises);
        let unfolding = self.unfolding_calls.pop().ok_or_else(|| {
            refuse_at(
                id,
                Unserved::Contract("called machine lost its unfolding scope"),
            )
        })?;
        if read.is_ok() {
            self.admitted_declarations.include(unfolding.machine);
            self.admitted_bodies.include(unfolding.machine);
        }
        read.map(|result| (result, unfolding.used))
    }

    pub(super) fn use_unfolded_argument(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        position: usize,
    ) -> Checked<Qualification> {
        if let Some(unfolding) = self
            .unfolding_calls
            .last_mut()
            .filter(|frame| frame.machine == owner)
        {
            let used = unfolding.used.get_mut(position).ok_or_else(|| {
                refuse_at(
                    id,
                    Unserved::Contract("called machine argument is outside its unfolding scope"),
                )
            })?;
            *used = true;
            if let Ok(i) = unfolding
                .qualifications
                .binary_search_by_key(&position, |q| q.0)
            {
                return Ok(unfolding.qualifications[i].1);
            }
        }
        Ok(Qualification::NONE)
    }

    pub(super) fn unfold(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        call: &TableCallExpression,
    ) -> Checked<UnfoldedCall> {
        let unserved = |what| Err(refuse_at(id, Unserved::Contract(what)));
        let machine = self.selected_clause_machine(id, call)?;
        let mut bound = Vec::new();
        self.bind_static_arguments(id, scope, machine, call, &mut bound)?;
        let typed = self.typed;
        let (declaration, state) = self.declaration(id, machine)?;
        self.served(id, machine)?;
        if self
            .unfolding_calls
            .iter()
            .any(|frame| frame.machine == machine)
        {
            return unserved("recursive call in a clause");
        }
        if !declaration.body_is_present
            || declaration.suspends
            || declaration.blocks
            || bound.len() != declaration.type_parameters.len()
        {
            return unserved(
                "called machine in a clause has an unbound input or operational effect",
            );
        }
        let Some(result) = self
            .result_type(id, state.return_type)?
            .filter(|result| result.qualification() == Qualification::NONE)
        else {
            return unserved("called machine in a clause has no unqualified result");
        };
        let Some(body) = state.returned_expression(typed) else {
            return unserved("called machine in a clause is not one value expression");
        };
        let parameters = typed.state_parameters(state);
        let arguments = typed.expression_table.expression_handles(call.arguments);
        if arguments.len() != parameters.len() {
            return unserved("call in a clause with the wrong number of arguments");
        }
        let mut qualifications: Vec<(usize, Qualification)> = Vec::new();
        let mut callee_slots: Vec<super::Slot> = scope
            .slots
            .iter()
            .map(|slot| super::Slot {
                symbol: SymbolHandle::invalid(),
                ..slot.clone()
            })
            .collect();
        let mut has_record_param = false;
        for (parameter, &argument) in parameters.iter().zip(arguments) {
            let (value_type, erased, borrowed) = self.formal(id, parameter)?;
            // A shared borrowed formal is read through `$formal` or its
            // fields. The caller must lend one of its own borrowed formals,
            // so each callee read is the caller's read of the same place at
            // the same point (borrowed_proof_inputs.md).
            if let Some(borrowed) = &borrowed
                && !erased
                && !parameter.is_mutable
                && borrowed.access == language_core::ReferenceAccess::Shared
                && matches!(
                    value_type,
                    ValueType::Scalar(_, Qualification::NONE)
                        | ValueType::Record(_, Qualification::NONE, _)
                )
            {
                let crate::source_state::expression::ExpressionNode::Name(path) =
                    typed.expression_table.expression(argument)
                else {
                    return unserved(
                        "borrowed argument in a clause call must name a borrowed formal",
                    );
                };
                let Some(slot_index) = scope
                    .slots
                    .iter()
                    .position(|slot| slot.symbol == path.symbol)
                else {
                    return unserved(
                        "borrowed argument in a clause call is not a formal slot in scope",
                    );
                };
                let slot = &scope.slots[slot_index];
                // The callee's loan regions are its own names for the
                // caller's loan: one clause reads at one point, so only the
                // type applied at them must agree.
                let same_type = match (slot.value_type, value_type) {
                    (
                        ValueType::Record(lent, lent_qualification, _),
                        ValueType::Record(formal, formal_qualification, _),
                    ) => lent == formal && lent_qualification == formal_qualification,
                    (lent, formal) => lent == formal,
                };
                if slot.borrowed.is_none() || slot.erased || !same_type {
                    return unserved(
                        "borrowed argument in a clause call differs from its parameter type",
                    );
                }
                callee_slots[slot_index].symbol = parameter.symbol;
                has_record_param = true;
                continue;
            }
            if erased || borrowed.is_some() || parameter.is_mutable {
                return unserved("called machine in a clause takes a non-value parameter");
            }
            match value_type {
                ValueType::Scalar(scalar, qualification) => {
                    let (actual, supplied) = self
                        .clause_term(id, scope, argument, ClauseUse::Scalar(Some(scalar)))?
                        .scalar(id)?;
                    if supplied != value_type {
                        return Err(self.mistyped(
                            id,
                            crate::SourceOrigin::of(typed.expression_table.source_span(argument)),
                            super::rejections::Destination::Parameter,
                            Some(value_type),
                            Some(supplied),
                            "argument in a clause call differs from its parameter type",
                        ));
                    }
                    if qualification != Qualification::NONE {
                        qualifications.push((bound.len(), qualification));
                    }
                    bound.push((parameter.symbol, actual));
                }
                ValueType::Record(_, qualification, regions)
                    if qualification == Qualification::NONE
                        && regions == crate::body::Regions::NONE =>
                {
                    let crate::source_state::expression::ExpressionNode::Name(path) =
                        typed.expression_table.expression(argument)
                    else {
                        return unserved(
                            "record argument in a clause call must name a formal slot",
                        );
                    };
                    let Some(slot_index) = scope
                        .slots
                        .iter()
                        .position(|slot| slot.symbol == path.symbol)
                    else {
                        return unserved(
                            "record argument in a clause call is not a formal slot in scope",
                        );
                    };
                    if scope.slots[slot_index].value_type != value_type {
                        return unserved(
                            "record argument in a clause call differs from its parameter type",
                        );
                    }
                    callee_slots[slot_index].symbol = parameter.symbol;
                    has_record_param = true;
                }
                _ => {
                    return unserved("called machine in a clause takes a non-scalar parameter");
                }
            }
        }
        let mut requires = Vec::new();
        for contract in typed
            .machine_contracts(declaration)
            .iter()
            .chain(typed.state_contracts(state).iter())
        {
            if contract.kind != crate::source_state::signature::SignatureContractKind::Requires
                || contract.binding.is_some()
            {
                return unserved("called machine in a clause is not a closed, contract-free body");
            }
            for fact in typed.proof_facts.span_or_empty(contract.facts) {
                // The argument already has its formal's exact static type.
                // Only that formal's own retained membership is discharged
                // by type agreement. Other predicates still need evidence.
                if let crate::source_state::domain::ProofFact::Membership(member) = fact
                    && member.value.is_valid()
                    && member.semantic_domain != semantic_vocabulary::SemanticDomainId::NULL
                    && let crate::source_state::expression::ExpressionNode::Name(path) =
                        typed.expression_table.expression(member.value)
                    && typed.expression_table.name_path_members(path.members).len() == 1
                    && qualifications.iter().any(|&(position, qualification)| {
                        bound[position].0 == path.symbol
                            && qualification.domains.members().any(|domain| {
                                domain.declaration == member.domain_symbol
                                    && domain.identity == member.semantic_domain
                            })
                    })
                {
                    continue;
                }
                let expr = fact.as_expression().copied().ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Contract(
                            "called machine in a clause has a non-expression precondition",
                        ),
                    )
                })?;
                requires.push(expr);
            }
        }
        Ok(UnfoldedCall {
            machine,
            bound,
            qualifications,
            callee_slots: if has_record_param {
                callee_slots
            } else {
                Vec::new()
            },
            formal_fields: has_record_param && scope.formal_fields,
            requires,
            body,
            result,
        })
    }

    /// Read a call of a synthesized structural comparison as its body. Each
    /// operand lends a record the clause names, either a borrowed formal or
    /// `@x` of a by-value formal, so the body's field reads are the
    /// caller's reads of the same places at the same point.
    pub(super) fn unfold_synthesized_comparison(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        call: &TableCallExpression,
        machine: SymbolHandle,
    ) -> Checked<semantic_vocabulary::Proposition> {
        use crate::source_state::expression::ExpressionNode;
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let typed = self.typed;
        if self
            .unfolding_calls
            .iter()
            .any(|frame| frame.machine == machine)
        {
            return Err(unserved("recursive call in a clause"));
        }
        let (_, state) = self.declaration(id, machine)?;
        let body = state
            .returned_expression(typed)
            .ok_or_else(|| unserved("synthesized comparison is not one value expression"))?;
        let parameters = typed.state_parameters(state);
        let arguments = typed.expression_table.expression_handles(call.arguments);
        if parameters.len() != 2 || arguments.len() != 2 {
            return Err(unserved("synthesized comparison takes two operands"));
        }
        let mut callee_slots = Vec::with_capacity(parameters.len());
        let mut actual_places = Vec::with_capacity(parameters.len());
        for (parameter, &argument) in parameters.iter().zip(arguments) {
            let (value_type, erased, borrowed) = self.formal(id, parameter)?;
            if erased
                || parameter.is_mutable
                || borrowed.as_ref().is_none_or(|borrowed| {
                    borrowed.access != language_core::ReferenceAccess::Shared
                })
            {
                return Err(unserved("synthesized comparison lost its shared operands"));
            }
            let (named, lent) = match typed.expression_table.expression(argument) {
                ExpressionNode::Borrow(borrow)
                    if borrow.access == language_core::ReferenceAccess::Shared =>
                {
                    (borrow.target, false)
                }
                _ => (argument, true),
            };
            let ExpressionNode::Name(path) = typed.expression_table.expression(named) else {
                return Err(unserved(
                    "operand of a synthesized comparison in a clause must name a formal",
                ));
            };
            let slot_index = self.slot_of(id, scope.slots, path)?;
            let slot = &scope.slots[slot_index];
            let same_type = match (slot.value_type, value_type) {
                (
                    ValueType::Record(lent, lent_qualification, _),
                    ValueType::Record(formal, formal_qualification, _),
                ) => lent == formal && lent_qualification == formal_qualification,
                _ => false,
            };
            if slot.erased
                || slot.borrowed != lent.then_some(language_core::ReferenceAccess::Shared)
                || !same_type
            {
                return Err(unserved(
                    "operand of a synthesized comparison differs from its parameter type",
                ));
            }
            callee_slots.push(super::Slot {
                symbol: parameter.symbol,
                ..slot.clone()
            });
            actual_places.push((
                super::contracts::formal_place(id, scope.slots, slot_index)?,
                Vec::new(),
            ));
        }
        let formal_fields = scope.formal_fields;
        let frame = Unfolding::new(machine, 0, Vec::new());
        let (proposition, _) = self.within_unfolding(id, frame, |program| {
            let callee = ClauseScope {
                slots: &callee_slots,
                values: &[],
                bound: &[],
                owner: machine,
                result: ResultTerm::Absent("result in a called machine's body"),
                subject: None,
                formal_fields,
                logical: None,
            };
            program.clause(id, &callee, body)
        })?;
        // The body uses its own two formal places. Substitute both at once:
        // one caller place can supply either argument or both of them.
        terminal_semantics::substitution::substitute_proposition_structural_places_with(
            &proposition,
            &|place| actual_places.get(place.get() as usize - 1),
        )
        .map_err(unserved)
    }

    /// Bind a generic helper in the same scalar scope that forms its enclosing clause.
    fn bind_static_arguments(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        machine: SymbolHandle,
        call: &TableCallExpression,
        bound: &mut Vec<(SymbolHandle, ScalarTerm)>,
    ) -> Checked<()> {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::static_applications::StaticMachineBindingValue;

        let unavailable = |reason| refuse_at(id, Unserved::Contract(reason));
        if call.machine_arguments.is_empty() {
            self.applies_nothing(
                id,
                call.target_symbol,
                call.authored_machine_application,
                &[],
            )?;
            return Ok(());
        }
        let typed = self.typed;
        let caller = typed
            .machine_by_own_or_state_symbol(scope.owner)
            .map_or(scope.owner, |machine| machine.symbol);
        let applied = self.application_bindings(
            id,
            caller,
            machine,
            call.authored_machine_application,
            &call.machine_arguments,
        )?;
        bound.reserve(applied.parameters.len());
        for parameter in applied.parameters.iter() {
            let TypeParameterKind::Const { type_reference } = parameter.kind else {
                return Err(unavailable(
                    "a clause helper requires a scalar static parameter",
                ));
            };
            let binding = applied
                .bindings
                .get(&parameter.symbol)
                .ok_or_else(|| unavailable("a clause helper lost a static binding"))?;
            let StaticMachineBindingValue::Const(reference) = binding.value else {
                return Err(unavailable(
                    "a clause helper expected a static scalar argument",
                ));
            };
            let scalar = self.scalar_type(id, type_reference)?;
            let operand = typed
                .static_operand_from_type_reference(reference)
                .map_err(unavailable)?;
            let static_formal = operand.is_bare_declaration()
                && typed
                    .declaration_type_parameters(caller)
                    .iter()
                    .any(|formal| {
                        formal.symbol == operand.symbol
                            && matches!(formal.kind, TypeParameterKind::Const { .. })
                    });
            let supplied = if static_formal
                && let Some((position, (_, value))) = scope
                    .bound
                    .iter()
                    .enumerate()
                    .find(|(_, (symbol, _))| *symbol == operand.symbol)
            {
                let qualification = self.use_unfolded_argument(id, scope.owner, position)?;
                let actual = ValueType::Scalar(value.scalar_type(), qualification);
                if actual != ValueType::plain(scalar) {
                    return Err(self.mistyped(
                        id,
                        self.declared_at(operand.symbol),
                        super::rejections::Destination::Parameter,
                        Some(ValueType::plain(scalar)),
                        Some(actual),
                        "static argument in a clause call differs from its parameter type",
                    ));
                }
                value.clone()
            } else {
                self.bound_scalar_value(id, scalar, &operand, static_formal)?
            };
            bound.push((parameter.symbol, supplied));
        }
        Ok(())
    }

    pub(super) fn clause_call_machine(
        &mut self,
        id: MachineId,
        call: &TableCallExpression,
    ) -> Checked<SymbolHandle> {
        let machine = self.selected_clause_machine(id, call)?;
        self.applies_nothing(
            id,
            call.target_symbol,
            call.authored_machine_application,
            &call.machine_arguments,
        )?;
        Ok(machine)
    }

    fn selected_clause_machine(
        &mut self,
        id: MachineId,
        call: &TableCallExpression,
    ) -> Checked<SymbolHandle> {
        let unserved = |what| Err(refuse_at(id, Unserved::Contract(what)));
        if call.receiver.is_valid()
            || call.runtime_call.is_some()
            || !call.evidence_arguments.is_empty()
            || call.requirement_application.is_valid()
            || call.exact_coercion_target.is_valid()
            || call.build_selection.is_valid()
            || call.static_machine_parameter.is_valid()
            || call.static_requirement_dispatch.is_some()
            || call.quotient_operation.is_some()
            || call.private_layout_operation.is_some()
            || call.installed_interrupt_operation.is_some()
            || call.layout_query.is_some()
            || call.native_code_layout.is_some()
            || call.operational_acknowledgement.acknowledges_suspend
            || call.operational_acknowledgement.acknowledges_block
        {
            return unserved("call in a clause with a receiver, evidence or another selection");
        }
        let target = call.target_symbol;
        if !target.is_valid() || !self.typed.symbols.symbols().nodes().is_valid(target) {
            return unserved("call in a clause without a resolved target");
        }
        let machine = match self.typed.symbols.get(target).kind {
            SymbolKind::Machine | SymbolKind::State => self.call_target_symbol(id, target)?,
            _ => return unserved("call in a clause of something that is not a machine"),
        };
        self.direct_selection(
            id,
            target,
            call.authored_call_selection,
            call.authored_call_binding,
        )?;
        Ok(machine)
    }

    pub(super) fn unfold_definition<R>(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
        machine: SymbolHandle,
        result: impl FnOnce(
            &mut Self,
            &crate::source_state::machine::Machine,
            &crate::source_state::state::State,
        ) -> Checked<R>,
    ) -> Checked<Unfolded<R>> {
        let unserved = |what| Err(refuse_at(id, Unserved::Contract(what)));
        let typed = self.typed;
        let (declaration, state) = self.declaration(id, machine)?;
        self.served(id, machine)?;
        // A clause runs the called machine from its entry, like any call
        // (`call_target_symbol`); the target must name the machine unfolded.
        if self.call_target_symbol(id, target)? != machine {
            return unserved("call in a clause names another machine than the one it unfolds");
        }
        if self
            .unfolding_calls
            .iter()
            .any(|frame| frame.machine == machine)
        {
            return unserved("recursive call in a clause");
        }
        if !declaration.body_is_present
            || declaration.suspends
            || declaration.blocks
            || !declaration.type_parameters.is_empty()
        {
            return unserved("called machine in a clause is not a closed, contract-free body");
        }
        let result = result(self, declaration, state)?;
        let Some(body) = state.returned_expression(typed) else {
            return unserved("called machine in a clause is not one value expression");
        };
        let parameters = typed.state_parameters(state);
        let mut bound = Vec::with_capacity(parameters.len());
        for (position, parameter) in parameters.iter().enumerate() {
            let (value_type, erased, borrowed) = self.formal(id, parameter)?;
            if erased || borrowed.is_some() || parameter.is_mutable {
                return unserved("called machine in a clause takes a non-value parameter");
            }
            let ValueType::Scalar(scalar_type, qualification) = value_type else {
                return unserved("called machine in a clause takes a non-scalar parameter");
            };
            if qualification != Qualification::NONE {
                return unserved("called machine in a clause takes a qualified parameter");
            }
            let formal = ValueId::new(position as u64 + 1)
                .ok_or_else(|| refuse_at(id, Unserved::Contract("too many clause parameters")))?;
            bound.push((parameter.symbol, ScalarTerm::value(formal, scalar_type)));
        }
        Ok(Unfolded {
            machine,
            bound,
            body,
            result,
        })
    }

    /// Substitute actuals simultaneously. Each argument is read in the
    /// caller's scope, independently of the other formals being replaced.
    pub(super) fn bind_call_arguments(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        call: &TableCallExpression,
        bound: &mut [(SymbolHandle, ScalarTerm)],
    ) -> Checked<()> {
        let arguments = self
            .typed
            .expression_table
            .expression_handles(call.arguments);
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        if arguments.len() != bound.len() {
            return Err(unserved(
                "call in a clause with the wrong number of arguments",
            ));
        }
        for ((_, formal), &argument) in bound.iter_mut().zip(arguments) {
            let scalar = formal.scalar_type();
            let (actual, supplied) = self
                .clause_term(id, scope, argument, ClauseUse::Scalar(Some(scalar)))?
                .scalar(id)?;
            if supplied.scalar() != Some(scalar) {
                return Err(unserved(
                    "argument in a clause call differs from its parameter type",
                ));
            }
            *formal = actual;
        }
        Ok(())
    }
}

/// The scope the callee's body is read in: its parameters, each bound to the
/// caller's argument term, and nothing of the caller's own names.
pub(super) fn callee_scope<'b>(
    bound: &'b [(SymbolHandle, ScalarTerm)],
    owner: SymbolHandle,
) -> ClauseScope<'b> {
    ClauseScope {
        slots: &[],
        values: &[],
        bound,
        owner,
        result: ResultTerm::Absent("result in a called machine's body"),
        subject: None,
        formal_fields: false,
        logical: None,
    }
}
