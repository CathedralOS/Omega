use super::calls::identity;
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

Each unfolded result uses the clause reader or an exhaustive Boolean dispatch
over immutable scalar locals. Recursive dispatch requires decreasing concrete
operands and independent executable admission. Scalar arguments retain
their exact qualification through the call. Proof-only IEEE views may
declare result guarantees that their checked body establishes for every
input (`float_meaning`). The caller must establish each precondition before
unfolding the body.
*/

use crate::source_state::expression::TableCallExpression;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, MachineId, PlaceId, ScalarTerm, ValueId,
};
use symbols::{SymbolHandle, SymbolKind};
use terminal_check_tables::Checked;

use crate::body::{Qualification, ValueType};
use crate::read::Program;
use crate::read::authority::Access;
use crate::read::clause_terms::ClauseUse;
use crate::read::contracts::{ClauseScope, ResultTerm};
use crate::{StorageShape, Unserved};

/// A structural local (such as a `DispatchSubject` for `transition r { ... }`)
/// aliased to a storage path while unfolding a called machine in a clause.
pub(in crate::read) struct ClauseDispatchSubject {
    pub(in crate::read) symbol: SymbolHandle,
    pub(in crate::read) root: PlaceId,
    pub(in crate::read) path: Vec<CanonicalStructuralPathSegment>,
    pub(in crate::read) value_type: ValueType,
}

/// A called machine prepared for unfolding: its parameter bindings, its body
/// expression and its declared result.
pub(in crate::read) struct Unfolded<R> {
    pub(in crate::read) machine: SymbolHandle,
    pub(in crate::read) bound: Vec<(SymbolHandle, ScalarTerm)>,
    pub(in crate::read) body: crate::source_state::expression::ExpressionHandle,
    pub(in crate::read) result: R,
}

/// Static arguments bound for a clause call: const scalar values and type
/// arguments applied to the callee's generic binders.
struct StaticClauseBindings {
    bound: Vec<(SymbolHandle, ScalarTerm)>,
    type_scope: Vec<(SymbolHandle, ValueType)>,
    type_sources: Vec<(
        SymbolHandle,
        crate::source_state::types::TypeReferenceHandle,
    )>,
    count: usize,
}

/// A called machine prepared for clause unfolding, including optional record
/// or borrowed formal slots, their caller storage places, static type bindings,
/// and preconditions that must be established by the enclosing clause scope.
pub(in crate::read) struct UnfoldedCall {
    pub(in crate::read) qualifications: Vec<(usize, Qualification)>,
    pub(in crate::read) machine: SymbolHandle,
    pub(in crate::read) entry_state: SymbolHandle,
    pub(in crate::read) bound: Vec<(SymbolHandle, ScalarTerm)>,
    pub(in crate::read) type_scope: Vec<(SymbolHandle, ValueType)>,
    pub(in crate::read) type_sources: Vec<(
        SymbolHandle,
        crate::source_state::types::TypeReferenceHandle,
    )>,
    pub(in crate::read) callee_slots: Vec<crate::read::Slot>,
    pub(in crate::read) actual_places: Vec<(PlaceId, Vec<CanonicalStructuralPathSegment>)>,
    pub(in crate::read) formal_fields: bool,
    pub(in crate::read) requires: Vec<crate::source_state::domain::ProofFact>,
    pub(in crate::read) ensures: Vec<crate::source_state::expression::ExpressionHandle>,
    pub(in crate::read) crash_guards: Vec<crate::source_state::expression::ExpressionHandle>,
    pub(in crate::read) body: Option<crate::source_state::expression::ExpressionHandle>,
    pub(in crate::read) result: ValueType,
}

/// A scalar term forms all its operands. Track substitutions during its
/// expansion so only discarded arguments need a separate formation clause.
pub(in crate::read) struct Unfolding {
    /// Plain formals need no domain record. Qualified entries follow the
    /// order of the scalar arguments substituted into the predicate body.
    qualifications: Vec<(usize, Qualification)>,
    machine: SymbolHandle,
    used: Vec<bool>,
    pub(in crate::read) reading_dispatch: bool,
    pub(in crate::read) closed_arguments: Vec<Option<u128>>,
}

impl Unfolding {
    pub(in crate::read) fn new(
        machine: SymbolHandle,
        arguments: usize,
        qualifications: Vec<(usize, Qualification)>,
    ) -> Self {
        Self {
            machine,
            qualifications,
            used: vec![false; arguments],
            reading_dispatch: false,
            closed_arguments: Vec::new(),
        }
    }
    pub(in crate::read) fn checkpoint(&self) -> (usize, usize) {
        (self.used.len(), self.qualifications.len())
    }

    pub(in crate::read) fn restore(&mut self, (used_len, qual_len): (usize, usize)) {
        self.used.truncate(used_len);
        self.qualifications.truncate(qual_len);
    }

    pub(in crate::read) fn matches_owner(
        &self,
        typed: &crate::source_state::TypedTrees,
        owner: SymbolHandle,
    ) -> bool {
        // Contracts name their machine, while its body names its entry state.
        self.machine == owner
            || typed
                .machine_by_symbol(self.machine)
                .and_then(|machine| typed.machine_states(machine).first())
                .is_some_and(|entry| entry.symbol == owner)
    }
}

impl Program<'_> {
    /// Read `body` with `machine` marked as being unfolded, refusing a
    /// machine that is already being unfolded: a recursive predicate has no
    /// finite unfolding.
    pub(in crate::read) fn within_unfolding<T>(
        &mut self,
        id: MachineId,
        frame: Unfolding,
        body: impl FnOnce(&mut Self) -> Checked<T>,
    ) -> Checked<(T, Vec<bool>)> {
        self.unfolding_calls.push(frame);
        let outer_premises = self.enclosing_requires.len();
        let read = body(self);
        self.enclosing_requires.truncate(outer_premises);
        let unfolding = self
            .unfolding_calls
            .pop()
            .ok_or_else(|| identity(id, "called machine lost its unfolding scope"))?;
        if read.is_ok() {
            self.admitted_declarations.include(unfolding.machine);
            self.admitted_bodies.include(unfolding.machine);
        }
        read.map(|result| (result, unfolding.used))
    }

    /// Complete operators in an unfolded machine's `ensures` clauses when the
    /// callee is not separately admitted as a closed machine (for example,
    /// during storage-metadata reading or generic unfolding). Preserves the
    /// body's argument-usage flags and outer clause-call queue.
    pub(in crate::read) fn read_unfolded_ensures(
        &mut self,
        id: MachineId,
        callee: &ClauseScope<'_>,
        entry_state: SymbolHandle,
        result: ValueType,
        ensures: &[crate::source_state::expression::ExpressionHandle],
    ) -> Checked<()> {
        if ensures.is_empty() {
            return Ok(());
        }
        let result_term = match result {
            ValueType::Scalar(scalar_type, qualification) => ResultTerm::Named(
                semantic_vocabulary::ValueId::new(1).expect("1 is nonzero"),
                scalar_type,
                qualification,
            ),
            value_type @ ValueType::Record(_, _, _) => ResultTerm::Structural(
                crate::read::contracts::formal_place(id, callee.slots, callee.slots.len())?,
                value_type,
            ),
            ValueType::Rigid(_) => ResultTerm::Unsupported("result of a rigid type"),
        };
        let exit_callee = ClauseScope {
            owner: entry_state,
            result: result_term,
            ..*callee
        };
        let saved_used = self.unfolding_calls.last().map(|frame| frame.used.clone());
        let saved_calls = self.reading_clause_calls.replace(Vec::new());
        let outcome = (|| {
            for &expr in ensures {
                let _ = self.clause(id, &exit_callee, expr)?;
            }
            Ok(())
        })();
        self.reading_clause_calls = saved_calls;
        if let (Some(frame), Some(used)) = (self.unfolding_calls.last_mut(), saved_used) {
            frame.used = used;
        }
        outcome
    }

    pub(in crate::read) fn use_unfolded_argument(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        position: usize,
    ) -> Checked<Qualification> {
        let typed = self.typed;
        if let Some(unfolding) = self
            .unfolding_calls
            .last_mut()
            .filter(|frame| frame.matches_owner(typed, owner))
        {
            let used = unfolding.used.get_mut(position).ok_or_else(|| {
                identity(id, "called machine argument is outside its unfolding scope")
            })?;
            *used = true;
            if let Ok(i) = unfolding
                .qualifications
                .binary_search_by_key(&position, |q| q.0)
            {
                return Ok(unfolding.qualifications[i].1);
            }
        }
        if let Some((_, _, qualification)) = self.clause_bound_qualifications.iter().rev().find(
            |(bound_owner, bound_position, _)| *bound_owner == owner && *bound_position == position,
        ) {
            return Ok(*qualification);
        }
        Ok(Qualification::NONE)
    }

    pub(in crate::read) fn unfold(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        source: source_text::SourceSpan,
        arguments: &[crate::source_state::expression::ExpressionHandle],
        call: &TableCallExpression,
    ) -> Checked<UnfoldedCall> {
        let machine = if call.target_symbol.is_valid() {
            self.selected_clause_machine(id, Some(source), call)?
        } else {
            self.scoped_overload(id, scope, source, arguments, call)?
        };
        self.unfold_machine(id, scope, source, arguments, call, machine)
    }

    /// A generic machine read at one type alternative (`T = f32`) may hold a
    /// call typing could not select because its operand had the type `T`:
    /// `to_bits(result)` in `infinity<T>`. Here that type is closed, so the
    /// call names the one non-generic member of its visible family whose
    /// formals have exactly the operands' types. Only operands whose types
    /// the clause owner's header states are read: its formals and its
    /// reserved `result`. Anything else stays unselected and is refused.
    fn scoped_overload(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        source: source_text::SourceSpan,
        arguments: &[crate::source_state::expression::ExpressionHandle],
        call: &TableCallExpression,
    ) -> Checked<SymbolHandle> {
        let unselected = || {
            refuse_at(
                id,
                Unserved::Contract("call in a clause without a resolved target"),
            )
        };
        if call.receiver.is_valid()
            || call.runtime_call.is_some()
            || !call.machine_arguments.is_empty()
            || !call.evidence_arguments.is_empty()
            || call.target.as_str().contains("::")
        {
            return Err(unselected());
        }
        let typed = self.typed;
        let table = &typed.expression_table;
        let owner_state = typed
            .state_by_symbol(scope.owner)
            .ok_or_else(|| identity(id, "clause owner state has no declaration row"))?
            .clone();
        let formals = typed
            .state_parameters(&owner_state)
            .iter()
            .map(|formal| (formal.symbol, formal.type_reference))
            .collect::<Vec<_>>();
        let mut actuals = Vec::with_capacity(arguments.len());
        for argument in arguments {
            let crate::source_state::expression::ExpressionNode::Name(path) =
                table.expression(*argument)
            else {
                return Err(unselected());
            };
            if table.name_path_members(path.members).len() != 1
                || path.static_application.is_valid()
            {
                return Err(unselected());
            }
            let declared = if path.reserved_result_of.is_valid() {
                owner_state.return_type
            } else {
                formals
                    .iter()
                    .find(|(symbol, _)| *symbol == path.symbol)
                    .map(|(_, declared)| *declared)
                    .ok_or_else(unselected)?
            };
            actuals.push(self.value_type(id, declared)?);
        }
        let owner_machine = typed.symbols.get(scope.owner).parent;
        let kinds = [SymbolKind::Machine];
        let mut candidates = typed.symbols.lexical_declaration_candidates(
            owner_machine,
            call.target.as_str(),
            &kinds,
        );
        if candidates.is_empty() {
            candidates = typed.symbols.top_level_candidates_from_source(
                call.target.as_str(),
                &kinds,
                source,
            );
        }
        let mut selected = None;
        for candidate in candidates {
            let Some(machine) = typed.machine_by_symbol(candidate) else {
                continue;
            };
            if !typed.machine_type_parameters(machine).is_empty()
                || machine.has_data_owner()
                || typed.symbols.get(candidate).declaration_owner.is_valid()
            {
                continue;
            }
            let Some(state) = typed.machine_states(machine).first() else {
                continue;
            };
            let parameters = typed
                .state_parameters(state)
                .iter()
                .map(|formal| formal.type_reference)
                .collect::<Vec<_>>();
            if parameters.len() != actuals.len() {
                continue;
            }
            let mut matches = true;
            for (formal, actual) in parameters.iter().zip(&actuals) {
                matches &= self.value_type(id, *formal)? == *actual;
            }
            if !matches {
                continue;
            }
            if selected.replace(candidate).is_some() {
                return Err(crate::reject(
                    id,
                    crate::SourceOrigin::of(source),
                    "ambiguous overloaded call in a clause",
                ));
            }
        }
        let selected = selected.ok_or_else(unselected)?;
        self.visible_to(id, selected)?;
        Ok(selected)
    }

    /// Unfold `call` as a call of `machine`, which the caller has already
    /// selected, such as the row a closed implementation realizes.
    pub(in crate::read) fn unfold_machine(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        source: source_text::SourceSpan,
        arguments: &[crate::source_state::expression::ExpressionHandle],
        call: &TableCallExpression,
        machine: SymbolHandle,
    ) -> Checked<UnfoldedCall> {
        let unserved = |what| Err(refuse_at(id, Unserved::Contract(what)));
        let StaticClauseBindings {
            mut bound,
            type_scope,
            type_sources,
            count: static_count,
        } = self.bind_static_arguments(id, scope, machine, call)?;
        let typed = self.typed;
        let (declaration, state) = self.declaration(id, machine)?;
        self.served(id, machine)?;
        if self
            .unfolding_calls
            .iter()
            .any(|frame| frame.machine == machine && !frame.reading_dispatch)
        {
            return unserved("recursive call in a clause");
        }
        let has_unguarded_crash_route = typed
            .machine_contracts(declaration)
            .iter()
            .chain(typed.state_contracts(state).iter())
            .any(|contract| {
                matches!(
                    contract.kind,
                    crate::source_state::signature::SignatureContractKind::Crashes { .. }
                ) && (contract.binding.is_some()
                    || typed.proof_facts.span_or_empty(contract.facts).is_empty())
            });
        let has_service_reach = crate::publication::reach::authored_source_ceiling(
            typed,
            id,
            declaration.symbol,
            declaration.service_reach_row,
        )?
        .is_some_and(|services| !services.is_empty());
        if declaration.suspends
            || declaration.blocks
            || has_service_reach
            || has_unguarded_crash_route
        {
            return Err(crate::reject(
                id,
                crate::SourceOrigin::of(source),
                format!(
                    "call `{}` has no observation-free, reach-free, crash-free value denotation",
                    typed.symbols.display_path(machine, "::")
                ),
            ));
        }
        if !declaration.body_is_present {
            return Err(crate::reject(
                id,
                crate::SourceOrigin::of(source),
                "called machine in a clause has no body to unfold",
            ));
        }
        if static_count != declaration.type_parameters.len() {
            return Err(identity(
                id,
                "called machine in a clause has an incomplete static argument binding",
            ));
        }
        let body = state.returned_expression(typed);
        let parameters = typed.state_parameters(state);
        if arguments.len() != parameters.len() {
            return Err(crate::reject(
                id,
                crate::SourceOrigin::of(source),
                format!(
                    "call in a clause expects {} argument(s), got {}",
                    parameters.len(),
                    arguments.len(),
                ),
            ));
        }
        // Read the callee's formal and result types in the callee's own
        // type-substitution and lifetime-elision scope, then restore the
        // caller's scope before reading actual arguments.
        let saved_scope = self.scope.clone();
        self.scope.extend(type_scope.iter().copied());
        let next_source_scope = self.extended_source_scope(type_sources.clone());
        let saved_source_scope = std::mem::replace(&mut self.source_scope, next_source_scope);
        let signature_types =
            self.clause_signature_types(id, machine, parameters.iter(), state.return_type);
        let callee_source_scope = std::mem::replace(&mut self.source_scope, saved_source_scope);
        self.scope = saved_scope;
        let (formals, result) = signature_types?;
        let Some(result) = result else {
            return Err(crate::reject(
                id,
                crate::SourceOrigin::of(source),
                "called machine in a clause returns Unit and has no value",
            ));
        };
        let mut qualifications: Vec<(usize, Qualification)> = Vec::new();
        let mut callee_slots: Vec<crate::read::Slot> = Vec::new();
        let mut actual_places: Vec<(PlaceId, Vec<CanonicalStructuralPathSegment>)> = Vec::new();
        for ((parameter, (value_type, erased, borrowed)), &argument) in
            parameters.iter().zip(formals).zip(arguments)
        {
            // A shared borrowed formal is read through `$formal`, its fields,
            // its length, its elements or byte observations. The caller lends
            // one of its own readable places (a formal, a domain subject `self`,
            // or a whole shared borrow `@x` / `@x[..]`), so each callee read is
            // the caller's read of the same storage at the same point
            // (borrowed_proof_inputs.md).
            if let Some(borrowed) = &borrowed
                && !erased
                && !parameter.is_mutable
                && borrowed.access == language_core::ReferenceAccess::Shared
                && matches!(value_type, ValueType::Scalar(..) | ValueType::Record(..))
            {
                let (slot, actual_place) = self.bind_shared_borrowed_clause_argument(
                    id,
                    scope,
                    parameter.symbol,
                    value_type,
                    argument,
                )?;
                callee_slots.push(slot);
                actual_places.push(actual_place);
                continue;
            }
            if parameter.is_mutable
                || borrowed
                    .as_ref()
                    .is_some_and(|borrow| borrow.access != language_core::ReferenceAccess::Shared)
            {
                return Err(crate::reject(
                    id,
                    self.declared_at(machine),
                    "called machine in a clause cannot take a mutable or write-only parameter",
                ));
            }
            if erased || borrowed.is_some() {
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
                            crate::read::rejections::Destination::Parameter,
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
                ValueType::Record(formal_row, formal_qual, _) => {
                    let Some((actual_root, actual_path, actual_type)) =
                        self.projected(id, scope, argument)?
                    else {
                        return unserved(
                            "record argument in a clause call must name a formal or domain subject",
                        );
                    };
                    let same_record = matches!(
                        actual_type,
                        ValueType::Record(actual_row, actual_qual, _)
                            if actual_row == formal_row && actual_qual == formal_qual
                    );
                    if !same_record {
                        return Err(self.mistyped(
                            id,
                            crate::SourceOrigin::of(typed.expression_table.source_span(argument)),
                            crate::read::rejections::Destination::Parameter,
                            Some(value_type),
                            Some(actual_type),
                            "record argument in a clause call differs from its parameter type",
                        ));
                    }
                    callee_slots.push(crate::read::Slot {
                        symbol: parameter.symbol,
                        value_type: actual_type,
                        assignable: false,
                        homed: false,
                        erased: false,
                        borrowed: None,
                        borrowed_regions: crate::body::Regions::NONE,
                    });
                    actual_places.push((actual_root, actual_path));
                }
                _ => {
                    return unserved("called machine in a clause takes a non-scalar parameter");
                }
            }
        }
        // This is an expansion limit, independent of the ordinary termination
        // proof. Re-enter a dispatch only with a lexicographically smaller
        // tuple of closed natural operands; symbolic cycles stay unserved.
        if let Some(previous) = self
            .unfolding_calls
            .iter()
            .rev()
            .find(|f| f.machine == machine)
        {
            if self.unfolding_calls.len() >= 96 {
                return unserved("recursive predicate exceeds the clause expansion budget");
            }
            let before = &previous.closed_arguments;
            let after = Self::closed_unfolding_arguments(&bound);
            if before.len() != after.len()
                || !before
                    .iter()
                    .zip(after)
                    .find_map(|(a, b)| match (*a, b) {
                        (Some(a), Some(b)) if a != b => Some(b < a),
                        (None, None) | (Some(_), Some(_)) => None,
                        _ => Some(false),
                    })
                    .unwrap_or(false)
            {
                return unserved("recursive clause call without decreasing concrete operands");
            }
        }
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut crash_guards = Vec::new();
        for contract in typed
            .machine_contracts(declaration)
            .iter()
            .chain(typed.state_contracts(state).iter())
        {
            if contract.kind == crate::source_state::signature::SignatureContractKind::Ensures
                && contract.binding.is_none()
            {
                for fact in typed.proof_facts.span_or_empty(contract.facts) {
                    if let Some(&expr) = fact.as_expression() {
                        ensures.push(expr);
                    }
                }
                continue;
            }
            if matches!(
                contract.kind,
                crate::source_state::signature::SignatureContractKind::Crashes { .. }
            ) && contract.binding.is_none()
            {
                for fact in typed.proof_facts.span_or_empty(contract.facts) {
                    let Some(&expr) = fact.as_expression() else {
                        return Err(crate::reject(
                            id,
                            crate::SourceOrigin::of(source),
                            format!(
                                "call `{}` has no observation-free, reach-free, crash-free value denotation",
                                typed.symbols.display_path(machine, "::")
                            ),
                        ));
                    };
                    crash_guards.push(expr);
                }
                continue;
            }
            if contract.binding.is_some() {
                return Err(identity(
                    id,
                    "contract in a clause helper has an unexpected result binding",
                ));
            }
            if contract.kind != crate::source_state::signature::SignatureContractKind::Requires {
                return unserved("called machine in a clause is not a closed, contract-free body");
            }
            for fact in typed.proof_facts.span_or_empty(contract.facts) {
                // The argument already has its formal's exact static type.
                // Only that formal's own retained membership is discharged
                // by type agreement. Instantiate its domain in the same callee
                // scope as the formal. Other predicates still need evidence.
                if let crate::source_state::domain::ProofFact::Membership(member) = fact
                    && member.value.is_valid()
                    && member.semantic_domain != semantic_vocabulary::SemanticDomainId::NULL
                {
                    let formal_qualification = match typed.expression_table.expression(member.value)
                    {
                        crate::source_state::expression::ExpressionNode::Name(path)
                            if typed.expression_table.name_path_members(path.members).len()
                                == 1 =>
                        {
                            qualifications
                                .iter()
                                .find(|(position, _)| bound[*position].0 == path.symbol)
                                .map(|(_, qualification)| *qualification)
                                .or_else(|| {
                                    callee_slots
                                        .iter()
                                        .find(|slot| slot.symbol == path.symbol)
                                        .map(|slot| slot.value_type.qualification())
                                })
                        }
                        crate::source_state::expression::ExpressionNode::Unary(unary)
                            if unary.operator
                                == crate::source_state::expression::UnaryOperator::Dereference
                                && let crate::source_state::expression::ExpressionNode::Name(
                                    path,
                                ) = typed.expression_table.expression(unary.operand)
                                && typed.expression_table.name_path_members(path.members).len()
                                    == 1 =>
                        {
                            callee_slots
                                .iter()
                                .find(|slot| slot.symbol == path.symbol && slot.borrowed.is_some())
                                .map(|slot| slot.value_type.qualification())
                        }
                        _ => None,
                    };
                    if let Some(qualification) = formal_qualification
                        && qualification
                            .domains
                            .contains(self.supplied_domain_instance_in_scope(
                                id,
                                crate::body::DomainInstance {
                                    declaration: member.domain_symbol,
                                    identity: member.semantic_domain,
                                },
                                &callee_source_scope,
                            )?)
                    {
                        continue;
                    }
                }
                requires.push(fact.clone());
            }
        }
        let has_place_param = !callee_slots.is_empty();
        Ok(UnfoldedCall {
            machine,
            entry_state: state.symbol,
            bound,
            type_scope,
            type_sources,
            qualifications,
            callee_slots,
            actual_places,
            formal_fields: has_place_param,
            requires,
            ensures,
            crash_guards,
            body,
            result,
        })
    }

    pub(in crate::read) fn bind_shared_borrowed_clause_argument(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        symbol: symbols::SymbolHandle,
        formal_type: ValueType,
        argument: crate::source_state::expression::ExpressionHandle,
    ) -> Checked<(
        crate::read::Slot,
        (PlaceId, Vec<CanonicalStructuralPathSegment>),
    )> {
        let (slot, (root, projections)) =
            self.shared_borrowed_clause_projection(id, scope, symbol, formal_type, argument)?;
        let path = crate::read::contracts::static_read_path(&projections).ok_or_else(|| {
            refuse_at(
                id,
                Unserved::Contract("dynamic selection used as a static structural subject"),
            )
        })?;
        Ok((slot, (root, path)))
    }

    pub(in crate::read) fn shared_borrowed_clause_projection(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        symbol: symbols::SymbolHandle,
        formal_type: ValueType,
        argument: crate::source_state::expression::ExpressionHandle,
    ) -> Checked<(
        crate::read::Slot,
        (PlaceId, Vec<semantic_vocabulary::ScalarReadProjection>),
    )> {
        use crate::source_state::expression::ExpressionNode;
        let unserved = |what| refuse_at(id, Unserved::Contract(what));
        let typed = self.typed;
        let arg_source = crate::SourceOrigin::of(typed.expression_table.source_span(argument));
        let arg_mismatch = |this: &Self, actual: Option<ValueType>| {
            this.mistyped(
                id,
                arg_source,
                crate::read::rejections::Destination::Parameter,
                Some(formal_type),
                actual,
                "borrowed argument in a clause call differs from its parameter type",
            )
        };
        let formal_shape = match formal_type {
            ValueType::Record(row, _, _) => Some(self.data_type(id, row)?.shape.clone()),
            _ => None,
        };
        let is_shared_byte_view = matches!(
            formal_shape,
            Some(StorageShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView {
                    access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                }
            ))
        );
        let shared_element_view = match formal_shape {
            Some(StorageShape::ElementView {
                element,
                qualification,
                access: Some(terminal_psi::StructuralAccess::SharedBorrow),
            }) => Some((element, qualification)),
            _ => None,
        };
        // Fast path for a borrowed formal forwarded directly by name (including
        // borrowed scalars `@i32`, borrowed records `@R`, and borrowed views).
        if let ExpressionNode::Name(path) = typed.expression_table.expression(argument)
            && let Some(slot_index) = scope
                .slots
                .iter()
                .position(|slot| slot.symbol == path.symbol)
        {
            let slot = &scope.slots[slot_index];
            let stored_shared_ref = matches!(
                slot.value_type,
                ValueType::Record(row, _, _)
                    if matches!(
                        self.data_type(id, row)?.shape,
                        StorageShape::Reference {
                            access: terminal_psi::StructuralAccess::SharedBorrow,
                            ..
                        }
                    )
            );
            if slot.borrowed.is_some() || !stored_shared_ref {
                let same_type = match (slot.value_type, formal_type) {
                    (
                        ValueType::Record(lent, lent_qualification, _),
                        ValueType::Record(formal, formal_qualification, _),
                    ) => {
                        lent_qualification == formal_qualification
                            && (lent == formal
                                || (is_shared_byte_view
                                    && self.is_fixed_u8_array_slot(id, slot.value_type)?)
                                || shared_element_view.is_some_and(|(elem, qual)| {
                                    self.is_fixed_array_of_element(id, lent, elem, qual)
                                        .unwrap_or(false)
                                }))
                    }
                    (lent, formal) => lent == formal,
                };
                if slot.erased {
                    return Err(crate::reject(
                        id,
                        arg_source,
                        "erased binding cannot supply a borrowed argument in a clause call",
                    ));
                }
                if slot.borrowed.is_none() {
                    return Err(crate::reject(
                        id,
                        arg_source,
                        "borrowed argument in a clause call requires a shared borrow `@...`",
                    ));
                }
                if !same_type {
                    return Err(arg_mismatch(self, Some(slot.value_type)));
                }
                let place = crate::read::contracts::formal_place(id, scope.slots, slot_index)?;
                return Ok((
                    crate::read::Slot {
                        symbol,
                        ..slot.clone()
                    },
                    (place, Vec::new()),
                ));
            }
        }
        // Shared byte view `@[u8]` or shared element slice `@[T]` argument:
        // accepts a whole shared slice loan (`@self[..]`, `@arr[..]`, `@view[..]`)
        // or an already-borrowed view (`self`, `view`).
        if is_shared_byte_view || shared_element_view.is_some() {
            let subject = crate::source_state::byte_predicates::whole_byte_observation_subject(
                typed, argument,
            )
            .ok_or_else(|| {
                unserved("borrowed slice argument in a clause call requires a whole shared view")
            })?;
            let Some((actual_root, actual_path, actual_type)) =
                self.read_projection(id, scope, subject, None)?
            else {
                return Err(unserved(
                    "borrowed argument in a clause call must name a formal or domain subject",
                ));
            };
            if actual_type.qualification() != formal_type.qualification() {
                return Err(arg_mismatch(self, Some(actual_type)));
            }
            let ValueType::Record(actual_row, _, _) = actual_type else {
                return Err(arg_mismatch(self, Some(actual_type)));
            };
            let explicit_loan = matches!(
                typed.expression_table.expression(argument),
                ExpressionNode::Borrow(_)
            );
            let explicit_whole_slice = matches!(
                typed.expression_table.expression(argument),
                ExpressionNode::Borrow(borrow)
                    if matches!(
                        typed.expression_table.expression(borrow.target),
                        ExpressionNode::Indexed(_)
                    )
            );
            let valid = if is_shared_byte_view {
                match self.data_type(id, actual_row)?.shape {
                    StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                        },
                    ) => true,
                    StorageShape::ByteSequence(_) if explicit_loan => true,
                    StorageShape::FixedArray { .. } if explicit_whole_slice => {
                        self.is_fixed_u8_array_slot(id, actual_type)?
                    }
                    _ => false,
                }
            } else if let Some((expected_element, expected_qual)) = shared_element_view {
                match self.data_type(id, actual_row)?.shape {
                    StorageShape::ElementView {
                        element,
                        qualification,
                        access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                    } => element == expected_element && qualification == expected_qual,
                    StorageShape::ElementView {
                        element,
                        qualification,
                        ..
                    } if explicit_loan => {
                        element == expected_element && qualification == expected_qual
                    }
                    StorageShape::FixedArray { .. } if explicit_whole_slice => self
                        .is_fixed_array_of_element(
                            id,
                            actual_row,
                            expected_element,
                            expected_qual,
                        )?,
                    _ => false,
                }
            } else {
                false
            };
            if !valid {
                return Err(arg_mismatch(self, Some(actual_type)));
            }
            if explicit_whole_slice {
                self.complete_clause_slice_range(id, scope, argument, actual_type)?;
            }
            return Ok((
                crate::read::Slot {
                    symbol,
                    value_type: actual_type,
                    assignable: false,
                    homed: false,
                    erased: false,
                    borrowed: Some(language_core::ReferenceAccess::Shared),
                    borrowed_regions: crate::body::Regions::NONE,
                },
                (actual_root, actual_path),
            ));
        }
        // A readable projection whose stored type is a shared reference
        // (such as a domain subject `self`, a field `source.value`, or an
        // element `refs[i]` of type `@'value Pair`) lends its referent directly.
        if !matches!(
            typed.expression_table.expression(argument),
            ExpressionNode::Borrow(_)
        ) && let Some((root, mut path, stored)) =
            self.read_projection(id, scope, argument, None)?
        {
            let is_shared_ref = matches!(
                stored,
                ValueType::Record(row, _, _)
                    if matches!(
                        self.data_type(id, row)?.shape,
                        StorageShape::Reference {
                            access: terminal_psi::StructuralAccess::SharedBorrow,
                            ..
                        }
                    )
            );
            if !is_shared_ref {
                return Err(crate::reject(
                    id,
                    arg_source,
                    "borrowed argument in a clause call requires a shared borrow `@...` or a \
                     stored shared reference",
                ));
            }
            let ValueType::Record(_, _, regions) = stored else {
                unreachable!("shared reference checked above");
            };
            let opened = self
                .opened(id, Some(stored), Access::Read)?
                .ok_or_else(|| arg_mismatch(self, Some(stored)))?;
            let (referent, referent_regions) =
                self.through_shared_referent(id, &mut path, opened, regions)?;
            let referent = referent.record();
            let ValueType::Record(formal, formal_qualification, _) = formal_type else {
                return Err(arg_mismatch(
                    self,
                    Some(ValueType::Record(
                        referent,
                        Qualification::NONE,
                        referent_regions,
                    )),
                ));
            };
            if referent != formal || formal_qualification != Qualification::NONE {
                return Err(arg_mismatch(
                    self,
                    Some(ValueType::Record(
                        referent,
                        Qualification::NONE,
                        referent_regions,
                    )),
                ));
            }
            return Ok((
                crate::read::Slot {
                    symbol,
                    value_type: ValueType::Record(referent, Qualification::NONE, referent_regions),
                    assignable: false,
                    homed: false,
                    erased: false,
                    borrowed: Some(language_core::ReferenceAccess::Shared),
                    borrowed_regions: crate::body::Regions::NONE,
                },
                (root, path),
            ));
        }
        let ExpressionNode::Borrow(borrow) = typed.expression_table.expression(argument) else {
            return Err(unserved(
                "borrowed argument in a clause call must name a borrowed formal",
            ));
        };
        if borrow.access != language_core::ReferenceAccess::Shared {
            return Err(crate::reject(
                id,
                arg_source,
                "borrowed argument in a clause call must be a shared borrow: clauses cannot take \
                 `@mutable` or `@write` borrows",
            ));
        }
        let Some((actual_root, actual_path, actual_type)) =
            self.read_projection(id, scope, borrow.target, None)?
        else {
            return Err(unserved(
                "borrowed argument in a clause call must name a formal or domain subject",
            ));
        };
        let same_type = match (actual_type, formal_type) {
            (
                ValueType::Record(lent, lent_qualification, _),
                ValueType::Record(formal, formal_qualification, _),
            ) => lent == formal && lent_qualification == formal_qualification,
            (lent, formal) => lent == formal,
        };
        if !same_type {
            return Err(arg_mismatch(self, Some(actual_type)));
        }
        Ok((
            crate::read::Slot {
                symbol,
                value_type: actual_type,
                assignable: false,
                homed: false,
                erased: false,
                borrowed: Some(language_core::ReferenceAccess::Shared),
                borrowed_regions: crate::body::Regions::NONE,
            },
            (actual_root, actual_path),
        ))
    }

    fn is_fixed_u8_array_slot(&mut self, id: MachineId, value_type: ValueType) -> Checked<bool> {
        let ValueType::Record(row, _, _) = value_type else {
            return Ok(false);
        };
        if !matches!(
            self.data_type(id, row)?.shape,
            StorageShape::FixedArray { .. }
        ) {
            return Ok(false);
        }
        let Some(array) = self.opened(id, Some(value_type), Access::Read)? else {
            return Ok(false);
        };
        let (element, qualification, _) = self.array_element(id, array)?;
        Ok(matches!(
            self.storage_value_type(id, element, qualification)?,
            ValueType::Scalar(semantic_vocabulary::ScalarType::Integer(integer), _)
                if integer.bits() == Some(8)
                    && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                    && !integer.is_address()
        ))
    }

    fn is_fixed_array_of_element(
        &self,
        id: MachineId,
        row: semantic_vocabulary::StructuralTypeId,
        expected_element: semantic_vocabulary::StructuralTypeId,
        expected_qual: Qualification,
    ) -> Checked<bool> {
        Ok(matches!(
            self.data_type(id, row)?.shape,
            StorageShape::FixedArray {
                element,
                qualification,
                ..
            } if element == expected_element && qualification == expected_qual
        ))
    }

    /// Read a call of a synthesized structural comparison as its body. Each
    /// operand lends a record the clause names, either a borrowed formal or
    /// `@x` of a by-value formal, so the body's field reads are the
    /// caller's reads of the same places at the same point.
    pub(in crate::read) fn unfold_synthesized_comparison(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        call: &TableCallExpression,
        machine: SymbolHandle,
    ) -> Checked<semantic_vocabulary::Proposition> {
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
            .ok_or_else(|| identity(id, "synthesized comparison is not one value expression"))?;
        let parameters = typed.state_parameters(state);
        let arguments = typed.expression_table.expression_handles(call.arguments);
        if parameters.len() != 2 || arguments.len() != 2 {
            return Err(identity(id, "synthesized comparison takes two operands"));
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
                return Err(identity(
                    id,
                    "synthesized comparison lost its shared operands",
                ));
            }
            let (slot, actual_place) = self.bind_shared_borrowed_clause_argument(
                id,
                scope,
                parameter.symbol,
                value_type,
                argument,
            )?;
            callee_slots.push(slot);
            actual_places.push(actual_place);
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
        .map_err(|reason| identity(id, reason))
    }

    /// Bind a generic helper's static type and const arguments in the same
    /// scope that forms its enclosing clause.
    fn bind_static_arguments(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        machine: SymbolHandle,
        call: &TableCallExpression,
    ) -> Checked<StaticClauseBindings> {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::static_applications::StaticMachineBindingValue;

        let foreign = |reason| identity(id, reason);
        let unavailable = |reason| refuse_at(id, Unserved::Contract(reason));
        let mut bound = Vec::new();
        let mut type_scope = Vec::new();
        let mut type_sources = Vec::new();
        if call.machine_arguments.is_empty() {
            // A call the template left open was selected by its operands'
            // closed types; that selection is the callee.
            let target = if call.target_symbol.is_valid() {
                call.target_symbol
            } else {
                machine
            };
            self.applies_nothing(id, target, call.authored_machine_application, &[])?;
            return Ok(StaticClauseBindings {
                bound,
                type_scope,
                type_sources,
                count: 0,
            });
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
        let count = applied.parameters.len();
        for parameter in applied.parameters.iter() {
            if parameter.kind == TypeParameterKind::Type {
                if applied.inherited {
                    let value = self
                        .scope
                        .iter()
                        .find_map(|(binder, value)| (*binder == parameter.symbol).then_some(*value))
                        .ok_or_else(|| foreign("a clause helper lost an inherited type binding"))?;
                    type_scope.push((parameter.symbol, value));
                } else {
                    let binding = applied
                        .bindings
                        .get(&parameter.symbol)
                        .ok_or_else(|| foreign("a clause helper lost a static type binding"))?;
                    let StaticMachineBindingValue::Type(reference) = binding.value else {
                        return Err(foreign("a clause helper expected a static type argument"));
                    };
                    let value = self.value_type(id, reference)?;
                    type_scope.push((parameter.symbol, value));
                    type_sources.push((parameter.symbol, reference));
                }
                continue;
            }
            let (is_value_param, type_reference) = match parameter.kind {
                TypeParameterKind::Const { type_reference } => (false, type_reference),
                TypeParameterKind::Value { type_reference } => (true, type_reference),
                _ => {
                    return Err(unavailable(
                        "a clause helper requires a type or scalar static parameter",
                    ));
                }
            };
            let binding = applied
                .bindings
                .get(&parameter.symbol)
                .ok_or_else(|| foreign("a clause helper lost a static binding"))?;
            let scalar = self.scalar_type(id, type_reference)?;
            let supplied = match binding.value {
                StaticMachineBindingValue::Const(reference) => {
                    let operand = typed
                        .static_operand_from_type_reference(reference)
                        .map_err(foreign)?;
                    let static_formal = operand.is_bare_declaration()
                        && typed
                            .declaration_type_parameters(caller)
                            .iter()
                            .any(|formal| {
                                formal.symbol == operand.symbol
                                    && matches!(
                                        formal.kind,
                                        TypeParameterKind::Const { .. }
                                            | TypeParameterKind::Value { .. }
                                    )
                            });
                    if static_formal
                        && let Some((position, (_, value))) = scope
                            .bound
                            .iter()
                            .enumerate()
                            .find(|(_, (symbol, _))| *symbol == operand.symbol)
                    {
                        let qualification =
                            self.use_unfolded_argument(id, scope.owner, position)?;
                        let actual = ValueType::Scalar(value.scalar_type(), qualification);
                        if actual != ValueType::plain(scalar) {
                            return Err(self.mistyped(
                                id,
                                self.declared_at(operand.symbol),
                                crate::read::rejections::Destination::Parameter,
                                Some(ValueType::plain(scalar)),
                                Some(actual),
                                "static argument in a clause call differs from its parameter type",
                            ));
                        }
                        value.clone()
                    } else {
                        self.bound_scalar_value(id, scalar, &operand, static_formal)?
                    }
                }
                StaticMachineBindingValue::RuntimeValue { expression, .. } if is_value_param => {
                    let (actual, supplied) = self
                        .clause_term(id, scope, expression, ClauseUse::Scalar(Some(scalar)))?
                        .scalar(id)?;
                    if supplied != ValueType::plain(scalar) {
                        return Err(self.mistyped(
                            id,
                            crate::SourceOrigin::of(typed.expression_table.source_span(expression)),
                            crate::read::rejections::Destination::Parameter,
                            Some(ValueType::plain(scalar)),
                            Some(supplied),
                            "value argument in a clause call differs from its parameter type",
                        ));
                    }
                    actual
                }
                _ => {
                    return Err(foreign("a clause helper expected a static scalar argument"));
                }
            };
            bound.push((parameter.symbol, supplied));
        }
        Ok(StaticClauseBindings {
            bound,
            type_scope,
            type_sources,
            count,
        })
    }

    pub(in crate::read) fn clause_call_machine(
        &mut self,
        id: MachineId,
        call: &TableCallExpression,
    ) -> Checked<SymbolHandle> {
        let machine = self.selected_clause_machine(id, None, call)?;
        self.applies_nothing(
            id,
            call.target_symbol,
            call.authored_machine_application,
            &call.machine_arguments,
        )?;
        Ok(machine)
    }

    /// Resolve a boundary-requirement call in a contract clause to its unique
    /// Build-selected fused provider machine when the boundary requirement
    /// itself guarantees observation-free, reach-free, crash-free termination.
    pub(in crate::read) fn selected_boundary_provider_call(
        &mut self,
        id: MachineId,
        source: Option<source_text::SourceSpan>,
        call: &TableCallExpression,
    ) -> Checked<Option<SymbolHandle>> {
        if call.runtime_call.is_some()
            || !call.machine_arguments.is_empty()
            || !call.evidence_arguments.is_empty()
            || call.requirement_application.is_valid()
            || call.exact_coercion_target.is_valid()
            || call.build_selection.is_valid()
            || call.static_requirement_dispatch.is_some()
            || call.quotient_operation.is_some()
            || call.private_layout_operation.is_some()
            || call.installed_interrupt_operation.is_some()
            || call.layout_query.is_some()
            || call.native_code_layout.is_some()
            || call.operational_acknowledgement.acknowledges_suspend
            || call.operational_acknowledgement.acknowledges_block
        {
            return Ok(None);
        }
        let target = call.target_symbol;
        if !target.is_valid() || !self.typed.symbols.symbols().nodes().is_valid(target) {
            return Ok(None);
        }
        if call.receiver.is_valid() {
            let Some(receiver) = self
                .typed
                .expression_table
                .name_path_node(call.receiver)
                .map(|name| name.symbol)
            else {
                return Ok(None);
            };
            if !self
                .typed
                .trait_definition_by_symbol(receiver)
                .is_some_and(|trait_def| trait_def.is_boundary)
            {
                return Ok(None);
            }
        }
        let Some(Some(provider_machine)) = self
            .selected_boundary_providers
            .get(&(target.arena_index(), target.generation()))
            .copied()
        else {
            return Ok(None);
        };
        if let Some((owner, signature)) = self.typed.trait_machine_signature(target) {
            if !owner.is_boundary {
                return Ok(None);
            }
            let envelope = self.static_envelope(id, signature, false)?;
            let pure_total = matches!(
                envelope.service_reach,
                crate::callables::static_contracts::SourceServiceCeiling::Closed(ref row)
                    if row.is_empty()
            ) && envelope.invocations.is_empty()
                && !envelope.suspends
                && !envelope.blocks
                && signature.contract_axes.declares_no_crash_route()
                && matches!(
                    envelope.termination,
                    terminal_psi::TerminalCallableTermination::Terminates { ref premises }
                        if premises.is_empty()
                );
            if !pure_total {
                return Err(crate::reject(
                    id,
                    source.map_or_else(|| self.declared_at(target), crate::SourceOrigin::of),
                    format!(
                        "call `{}` has no observation-free, reach-free, crash-free value denotation",
                        self.typed.symbols.display_path(target, "::")
                    ),
                ));
            }
        }
        Ok(Some(provider_machine))
    }

    pub(in crate::read) fn selected_clause_machine(
        &mut self,
        id: MachineId,
        source: Option<source_text::SourceSpan>,
        call: &TableCallExpression,
    ) -> Checked<SymbolHandle> {
        if let Some(provider_machine) = self.selected_boundary_provider_call(id, source, call)? {
            return Ok(provider_machine);
        }
        let origin = source.map_or(
            crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            crate::SourceOrigin::of,
        );
        if call.operational_acknowledgement.acknowledges_suspend
            || call.operational_acknowledgement.acknowledges_block
        {
            return Err(crate::reject(
                id,
                origin,
                "call in a clause cannot acknowledge suspend or block",
            ));
        }
        if call.exact_coercion_target.is_valid() {
            return Err(identity(
                id,
                "clause call carries a retired exact coercion target",
            ));
        }
        if call.build_selection.is_valid()
            || call.private_layout_operation.is_some()
            || call.installed_interrupt_operation.is_some()
            || call.native_code_layout.is_some()
        {
            return Err(crate::reject(
                id,
                origin,
                "this compiler or Build operation has no value denotation in a contract clause",
            ));
        }
        let unserved = |what| Err(refuse_at(id, Unserved::Contract(what)));
        if call.receiver.is_valid()
            || call.runtime_call.is_some()
            || !call.evidence_arguments.is_empty()
            || call.requirement_application.is_valid()
            || call.static_requirement_dispatch.is_some()
            || call.quotient_operation.is_some()
            || call.layout_query.is_some()
        {
            return unserved("call in a clause with a receiver, evidence or another selection");
        }
        let target = call.target_symbol;
        if !target.is_valid() || !self.typed.symbols.symbols().nodes().is_valid(target) {
            return Err(crate::reject(
                id,
                origin,
                "this call in a clause names no resolved target declaration",
            ));
        }
        if let Some(selected) = self
            .sibling_operations
            .iter()
            .find(|(req, _)| *req == target)
            .map(|(_, selected)| *selected)
        {
            let machine = self.call_target_symbol(id, selected)?;
            self.visible_to(id, machine)?;
            return Ok(machine);
        }
        let machine = match self.typed.symbols.get(target).kind {
            SymbolKind::Machine | SymbolKind::State => self.call_target_symbol(id, target)?,
            _ => {
                return Err(crate::reject(
                    id,
                    origin,
                    "this call in a clause targets a declaration that is not a machine",
                ));
            }
        };
        let authored = if call.static_machine_parameter.is_valid() {
            if !self
                .typed
                .symbols
                .symbols()
                .nodes()
                .is_valid(call.static_machine_parameter)
                || self.typed.symbols.get(call.static_machine_parameter).kind
                    != SymbolKind::MachineParameter
            {
                return Err(identity(
                    id,
                    "call in a clause with an invalid static machine parameter",
                ));
            }
            self.visible_to(id, target)?;
            call.static_machine_parameter
        } else {
            target
        };
        self.direct_selection(
            id,
            authored,
            call.authored_call_selection,
            call.authored_call_binding,
        )?;
        Ok(machine)
    }

    pub(in crate::read) fn unfold_definition<R>(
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
            return Err(identity(
                id,
                "call in a clause names another machine than the one it unfolds",
            ));
        }
        if self
            .unfolding_calls
            .iter()
            .any(|frame| frame.machine == machine)
        {
            return unserved("recursive call in a clause");
        }
        let has_crash_route = typed
            .machine_contracts(declaration)
            .iter()
            .chain(typed.state_contracts(state).iter())
            .any(|contract| {
                matches!(
                    contract.kind,
                    crate::source_state::signature::SignatureContractKind::Crashes { .. }
                )
            });
        if declaration.suspends || declaration.blocks || has_crash_route {
            return Err(crate::reject(
                id,
                self.declared_at(machine),
                format!(
                    "call `{}` has no observation-free, reach-free, crash-free value denotation",
                    typed.symbols.display_path(machine, "::")
                ),
            ));
        }
        if !declaration.body_is_present {
            return Err(crate::reject(
                id,
                self.declared_at(machine),
                "called machine in a clause has no body to unfold",
            ));
        }
        if !declaration.type_parameters.is_empty() {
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
            if parameter.is_mutable
                || borrowed
                    .as_ref()
                    .is_some_and(|borrow| borrow.access != language_core::ReferenceAccess::Shared)
            {
                return Err(crate::reject(
                    id,
                    self.declared_at(machine),
                    "called machine in a clause cannot take a mutable or write-only parameter",
                ));
            }
            if erased || borrowed.is_some() {
                return unserved("called machine in a clause takes a non-value parameter");
            }
            let ValueType::Scalar(scalar_type, qualification) = value_type else {
                return unserved("called machine in a clause takes a non-scalar parameter");
            };
            if qualification != Qualification::NONE {
                return unserved("called machine in a clause takes a qualified parameter");
            }
            let formal =
                ValueId::new(position as u64 + 1).expect("clause parameter ordinal + 1 is nonzero");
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
    pub(in crate::read) fn bind_call_arguments(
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
        if arguments.len() != bound.len() {
            return Err(crate::reject(
                id,
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                format!(
                    "call in a clause expects {} argument(s), got {}",
                    bound.len(),
                    arguments.len(),
                ),
            ));
        }
        for ((_, formal), &argument) in bound.iter_mut().zip(arguments) {
            let scalar = formal.scalar_type();
            let (actual, supplied) = self
                .clause_term(id, scope, argument, ClauseUse::Scalar(Some(scalar)))?
                .scalar(id)?;
            if supplied != ValueType::plain(scalar) {
                return Err(self.mistyped(
                    id,
                    crate::SourceOrigin::of(self.typed.expression_table.source_span(argument)),
                    crate::read::rejections::Destination::Parameter,
                    Some(ValueType::plain(scalar)),
                    Some(supplied),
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
pub(in crate::read) fn callee_scope<'b>(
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

impl Program<'_> {
    pub(in crate::read) fn closed_unfolding_arguments(
        bound: &[(SymbolHandle, ScalarTerm)],
    ) -> Vec<Option<u128>> {
        bound
            .iter()
            .map(|(_, term)| match term.integer_value() {
                Some((_, semantic_vocabulary::IntegerValue::Unsigned(n))) => Some(n),
                _ => None,
            })
            .collect()
    }

    /// Interpret a pure predicate body under the clause's actual arguments.
    /// Accepts immutable scalar locals followed by a single expression, an
    /// unconditional transition, an exhaustive two-arm Boolean pattern
    /// dispatch, or an exhaustive guarded/scalar-pattern transition chain.
    /// The executable machine still owes its ordinary body, progress, coverage,
    /// and operation-selection checks.
    pub(in crate::read) fn dispatch_proposition(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        machine: SymbolHandle,
    ) -> Checked<semantic_vocabulary::Proposition> {
        use crate::source_state::statement::TransitionTargetNode;
        use semantic_vocabulary::Proposition;

        let unsupported = |reason| refuse_at(id, Unserved::Contract(reason));
        let typed = self.typed;
        let (decl, state) = self.declaration(id, machine)?;
        if decl
            .termination_plan
            .interface
            .published()
            .is_some_and(|g| !g.promises_termination())
        {
            return Err(crate::reject(
                id,
                self.declared_at(machine),
                "predicate dispatch in a clause has no termination guarantee",
            ));
        }
        let statements = typed.statement_table.statements(state.statement_nodes);
        let (locals, tail) = classify_dispatch_tail(typed, statements).ok_or_else(|| {
            unsupported("predicate body is not an exhaustive Boolean or guarded dispatch")
        })?;
        let saved_frame = self
            .unfolding_calls
            .last()
            .map(|frame| (frame.used.len(), frame.qualifications.len()));
        let saved_enclosing = self.enclosing_requires.len();
        let saved_dispatch_subjects = self.clause_dispatch_subjects.len();
        let saved_bound_qualifications = self.clause_bound_qualifications.len();
        let outcome = (|| -> Checked<Proposition> {
            let mut bindings = scope.bound.to_vec();
            let boolean_subjects =
                self.bind_dispatch_locals(id, scope, machine, locals, &mut bindings)?;
            let local_scope = ClauseScope {
                bound: &bindings,
                ..*scope
            };
            let arms = self.collect_dispatch_arms(
                id,
                &local_scope,
                tail,
                &boolean_subjects,
                false,
                "closed predicate guard exceeded the evaluation budget",
            )?;
            let mut alternatives = Vec::with_capacity(arms.len());
            for (target, premise) in arms {
                let single_unconditional = premise.is_none();
                if let Some(premise) = &premise {
                    self.enclosing_requires.push(premise.clone());
                }
                if let Some(frame) = self.unfolding_calls.last_mut() {
                    frame.reading_dispatch = true;
                }
                let read = match target {
                    DispatchTarget::Expression(expr) => self.clause(id, &local_scope, expr),
                    DispatchTarget::Transition(target_handle) => {
                        match typed.statement_table.transition_target(target_handle) {
                            TransitionTargetNode::Value(expr) => {
                                self.clause(id, &local_scope, *expr)
                            }
                            TransitionTargetNode::Named {
                                path,
                                arguments,
                                static_machine_parameter,
                                operational_acknowledgement,
                                authored_call_selection,
                                source_span,
                                evidence_arguments,
                            } if !path.receiver_symbol.is_valid()
                                && !static_machine_parameter.is_valid()
                                && evidence_arguments.is_empty() =>
                            {
                                let call = TableCallExpression {
                                    target_symbol: path.symbol,
                                    operational_acknowledgement: *operational_acknowledgement,
                                    authored_call_selection: *authored_call_selection,
                                    ..Default::default()
                                };
                                let args = typed.statement_table.expression_handles(*arguments);
                                let unfolded =
                                    self.unfold(id, &local_scope, *source_span, args, &call)?;
                                self.within_clause_call(
                                    id,
                                    *source_span,
                                    unfolded,
                                    true,
                                    |program, callee, body, result, places| {
                                        let value =
                                            program.predicate_body(id, callee, body, result)?;
                                        Self::rebind_clause_proposition(id, &value, places)
                                            .map(|value| (value, false))
                                    },
                                )
                            }
                            TransitionTargetNode::Terminal => Err(crate::reject(
                                id,
                                self.declared_at(machine),
                                "predicate dispatch in a clause cannot terminate without returning a value",
                            )),
                            _ => Err(unsupported(
                                "predicate dispatch target has no value denotation",
                            )),
                        }
                    }
                };
                if let Some(frame) = self.unfolding_calls.last_mut() {
                    frame.reading_dispatch = false;
                }
                if premise.is_some() {
                    self.enclosing_requires.pop();
                }
                let result = read?;
                if single_unconditional {
                    return Ok(result);
                }
                let premise = premise.expect("guarded arm carries its premise");
                match result {
                    Proposition::Truth => alternatives.push(premise),
                    Proposition::Falsehood => (),
                    _ => {
                        alternatives.push(crate::canonical::conjunction(vec![premise, result], id)?)
                    }
                }
            }
            crate::canonical::disjunction(alternatives, id)
        })();
        self.clause_dispatch_subjects
            .truncate(saved_dispatch_subjects);
        self.clause_bound_qualifications
            .truncate(saved_bound_qualifications);
        self.enclosing_requires.truncate(saved_enclosing);
        if let (Some(frame), Some((used_len, qual_len))) =
            (self.unfolding_calls.last_mut(), saved_frame)
        {
            frame.reading_dispatch = false;
            frame.used.truncate(used_len);
            frame.qualifications.truncate(qual_len);
        }
        outcome
    }

    /// Read a value-returning machine whose body is immutable scalar or
    /// projected structural locals followed by a single expression, an
    /// exhaustive two-arm Boolean pattern dispatch, a guarded/scalar-pattern
    /// transition chain, or an exhaustive sum/record structural dispatch.
    /// Invokes `read_arm` on each reachable arm in the local-extended scope
    /// with its branch premise already pushed onto `enclosing_requires`.
    /// With `closed_only`, returns `Ok(None)` if more than one arm remains
    /// reachable under the caller's actual arguments.
    pub(in crate::read) fn with_value_dispatch<R>(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        machine: SymbolHandle,
        closed_only: bool,
        mut read_arm: impl FnMut(
            &mut Self,
            &ClauseScope<'_>,
            crate::source_state::expression::ExpressionHandle,
            Option<semantic_vocabulary::Proposition>,
        ) -> Checked<R>,
    ) -> Checked<Option<Vec<R>>> {
        use crate::source_state::statement::TransitionTargetNode;

        let typed = self.typed;
        let (decl, state) = self.declaration(id, machine)?;
        if decl
            .termination_plan
            .interface
            .published()
            .is_some_and(|g| !g.promises_termination())
        {
            return Ok(None);
        }
        let statements = typed.statement_table.statements(state.statement_nodes);
        let Some((locals, tail)) = classify_dispatch_tail(typed, statements) else {
            return Ok(None);
        };
        let saved_frame = self
            .unfolding_calls
            .last()
            .map(|frame| (frame.used.len(), frame.qualifications.len()));
        let saved_enclosing = self.enclosing_requires.len();
        let saved_dispatch_subjects = self.clause_dispatch_subjects.len();
        let saved_bound_qualifications = self.clause_bound_qualifications.len();
        let outcome = (|| -> Checked<Option<Vec<R>>> {
            let mut bindings = scope.bound.to_vec();
            let boolean_subjects =
                match self.bind_dispatch_locals(id, scope, machine, locals, &mut bindings) {
                    Ok(subjects) => subjects,
                    Err(err)
                        if matches!(
                            err.reason,
                            terminal_check_tables::RefusalReason::Unsupported
                        ) =>
                    {
                        return Ok(None);
                    }
                    Err(err) => return Err(err),
                };
            let local_scope = ClauseScope {
                bound: &bindings,
                ..*scope
            };
            let arms = self.collect_dispatch_arms(
                id,
                &local_scope,
                tail,
                &boolean_subjects,
                closed_only,
                "closed value guard exceeded the evaluation budget",
            )?;
            if closed_only && arms.len() != 1 {
                return Ok(None);
            }
            let mut value_arms = Vec::with_capacity(arms.len());
            for (target, premise) in arms {
                let expr = match target {
                    DispatchTarget::Expression(expr) => expr,
                    DispatchTarget::Transition(target_handle) => {
                        match typed.statement_table.transition_target(target_handle) {
                            TransitionTargetNode::Value(expr) => *expr,
                            _ => return Ok(None),
                        }
                    }
                };
                value_arms.push((expr, premise));
            }
            let mut results = Vec::with_capacity(value_arms.len());
            for (expr, premise) in value_arms {
                let dispatching = premise.is_some();
                if let Some(premise) = &premise {
                    self.enclosing_requires.push(premise.clone());
                    if let Some(frame) = self.unfolding_calls.last_mut() {
                        frame.reading_dispatch = true;
                    }
                }
                let read = read_arm(self, &local_scope, expr, premise);
                if dispatching {
                    if let Some(frame) = self.unfolding_calls.last_mut() {
                        frame.reading_dispatch = false;
                    }
                    self.enclosing_requires.pop();
                }
                results.push(read?);
            }
            Ok(Some(results))
        })();
        self.clause_dispatch_subjects
            .truncate(saved_dispatch_subjects);
        self.clause_bound_qualifications
            .truncate(saved_bound_qualifications);
        self.enclosing_requires.truncate(saved_enclosing);
        if let (Some(frame), Some((used_len, qual_len))) =
            (self.unfolding_calls.last_mut(), saved_frame)
        {
            frame.reading_dispatch = false;
            frame.used.truncate(used_len);
            frame.qualifications.truncate(qual_len);
        }
        outcome
    }

    fn bind_dispatch_locals(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        machine: SymbolHandle,
        locals: &[crate::source_state::statement::StatementNode],
        bindings: &mut Vec<(SymbolHandle, ScalarTerm)>,
    ) -> Checked<
        Vec<(
            SymbolHandle,
            crate::source_state::expression::ExpressionHandle,
        )>,
    > {
        use crate::source_state::statement::StatementNode;

        let unsupported = |reason| refuse_at(id, Unserved::Contract(reason));
        let mut boolean_subjects = Vec::new();
        for statement in locals {
            let StatementNode::LocalData(local) = statement else {
                unreachable!("classify_dispatch_tail returns only LocalData prefix statements");
            };
            if local.is_mutable {
                return Err(crate::reject(
                    id,
                    self.declared_at(machine),
                    "mutable local in a clause predicate dispatch",
                ));
            }
            if !local.role.has_ordinary_initializer() || !local.initial_value.is_valid() {
                return Err(unsupported("non-value binding in predicate dispatch"));
            }
            let expected = self.value_type(id, local.type_reference)?;
            if local.role == language_core::LocalBindingRole::DispatchSubject
                && expected == ValueType::plain(semantic_vocabulary::ScalarType::Boolean)
            {
                boolean_subjects.push((local.symbol, local.initial_value));
                continue;
            }
            self.bind_clause_local(id, scope, local, expected, bindings)?;
        }
        Ok(boolean_subjects)
    }

    pub(in crate::read) fn bind_clause_local(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        local: &crate::source_state::statement::TableLocalData,
        expected: ValueType,
        bindings: &mut Vec<(SymbolHandle, ScalarTerm)>,
    ) -> Checked<()> {
        let unsupported = |reason| refuse_at(id, Unserved::Contract(reason));
        let typed = self.typed;
        if matches!(expected, ValueType::Record(..)) {
            let local_scope = ClauseScope {
                bound: bindings,
                ..*scope
            };
            let Some((root, path, ty)) = self.projected(id, &local_scope, local.initial_value)?
            else {
                return Err(unsupported(
                    "record local in predicate dispatch has no storage path",
                ));
            };
            if ty != expected {
                return Err(crate::reject(
                    id,
                    crate::SourceOrigin::of(
                        typed.expression_table.source_span(local.initial_value),
                    ),
                    "clause local differs from its declared record type",
                ));
            }
            self.clause_dispatch_subjects.push(ClauseDispatchSubject {
                symbol: local.symbol,
                root,
                path,
                value_type: ty,
            });
            return Ok(());
        }
        let local_scope = ClauseScope {
            bound: bindings,
            ..*scope
        };
        let (value, ty) = self
            .clause_term(
                id,
                &local_scope,
                local.initial_value,
                ClauseUse::Scalar(expected.scalar()),
            )?
            .scalar(id)?;
        if ty != expected {
            return Err(crate::reject(
                id,
                crate::SourceOrigin::of(typed.expression_table.source_span(local.initial_value)),
                "clause local differs from its declared scalar type",
            ));
        }
        self.retain_term_formation(id, [value.clone()])?;
        let position = bindings.len();
        if ty.qualification() != Qualification::NONE {
            if let Some(frame) = self.unfolding_calls.last_mut().filter(|frame| {
                frame.matches_owner(typed, scope.owner) && frame.used.len() == position
            }) {
                frame.qualifications.push((position, ty.qualification()));
            } else {
                self.clause_bound_qualifications
                    .push((scope.owner, position, ty.qualification()));
            }
        }
        bindings.push((local.symbol, value));
        if let Some(frame) = self
            .unfolding_calls
            .last_mut()
            .filter(|frame| frame.matches_owner(typed, scope.owner))
        {
            frame.used.push(false);
        }
        Ok(())
    }

    fn collect_dispatch_arms<'a>(
        &mut self,
        id: MachineId,
        local_scope: &ClauseScope<'_>,
        tail: DispatchTail<'a>,
        boolean_subjects: &[(
            SymbolHandle,
            crate::source_state::expression::ExpressionHandle,
        )],
        closed_only: bool,
        budget_reason: &'static str,
    ) -> Checked<Vec<(DispatchTarget, Option<semantic_vocabulary::Proposition>)>> {
        use crate::source_state::expression::ExpressionNode;
        use semantic_vocabulary::Proposition;

        let unsupported = |reason| refuse_at(id, Unserved::Contract(reason));
        let typed = self.typed;
        let negation = crate::read::clauses::contracts::negated;
        match tail {
            DispatchTail::Expression(expr) => Ok(vec![(DispatchTarget::Expression(expr), None)]),
            DispatchTail::SingleTransition(arm) => {
                Ok(vec![(DispatchTarget::Transition(arm.target), None)])
            }
            DispatchTail::BooleanPair {
                first,
                first_value,
                second,
                second_value,
                mut subject,
            } => {
                let boolean = self.operator_operand_reference(ValueType::plain(
                    semantic_vocabulary::ScalarType::Boolean,
                ));
                for arm in [first, second] {
                    let [pattern] = typed.statement_table.transition_patterns(arm.patterns) else {
                        unreachable!("checked by classify_dispatch_tail")
                    };
                    let crate::source_state::statement::TransitionGuardNode::When(guard) =
                        arm.guard
                    else {
                        unreachable!("checked by classify_dispatch_tail")
                    };
                    self.complete_contract_operator(id, local_scope, guard, [boolean; 2])?;
                    self.complete_contract_operator(
                        id,
                        local_scope,
                        pattern.pattern.condition,
                        [boolean; 2],
                    )?;
                }
                if let ExpressionNode::Name(path) = typed.expression_table.expression(subject)
                    && let Some((_, init)) = boolean_subjects
                        .iter()
                        .rev()
                        .find(|(symbol, _)| *symbol == path.symbol)
                {
                    subject = *init;
                }
                let condition = self.clause(id, local_scope, subject)?;
                let decided = proof_admission::closed_guard(&condition, &mut Default::default())
                    .map_err(|_| unsupported(budget_reason))?;
                if closed_only && decided.is_none() {
                    return Ok(Vec::new());
                }
                let mut arms = Vec::with_capacity(2);
                for (arm, selected) in [(first, first_value), (second, second_value)] {
                    if decided.is_some_and(|value| value != selected) {
                        continue;
                    }
                    let premise = if decided.is_some() {
                        None
                    } else if selected {
                        Some(condition.clone())
                    } else {
                        Some(negation(condition.clone()))
                    };
                    arms.push((DispatchTarget::Transition(arm.target), premise));
                }
                Ok(arms)
            }
            DispatchTail::GuardedChain { guarded, fallback } => {
                let mut prior_negations: Vec<Proposition> = Vec::new();
                let mut arms = Vec::with_capacity(guarded.len() + 1);
                let mut definitely_taken = false;
                for (arm, guard_expr, extra_pattern_cond) in guarded {
                    let saved_enclosing = self.enclosing_requires.len();
                    self.enclosing_requires
                        .extend(prior_negations.iter().cloned());
                    let cond_result = (|| -> Checked<Proposition> {
                        if let Some((subject, expected_bool)) = boolean_pattern(typed, arm)
                            && let ExpressionNode::Name(path) =
                                typed.expression_table.expression(subject)
                            && let Some((_, init)) = boolean_subjects
                                .iter()
                                .rev()
                                .find(|(symbol, _)| *symbol == path.symbol)
                        {
                            let boolean = self.operator_operand_reference(ValueType::plain(
                                semantic_vocabulary::ScalarType::Boolean,
                            ));
                            self.complete_contract_operator(
                                id,
                                local_scope,
                                guard_expr,
                                [boolean; 2],
                            )?;
                            if let Some(extra) = extra_pattern_cond {
                                self.complete_contract_operator(
                                    id,
                                    local_scope,
                                    extra,
                                    [boolean; 2],
                                )?;
                            }
                            let inner = self.clause(id, local_scope, *init)?;
                            return Ok(if expected_bool {
                                inner
                            } else {
                                negation(inner)
                            });
                        }
                        let cond = self.clause(id, local_scope, guard_expr)?;
                        if let Some(extra) = extra_pattern_cond {
                            let _ = self.clause(id, local_scope, extra)?;
                        }
                        Ok(cond)
                    })();
                    self.enclosing_requires.truncate(saved_enclosing);
                    let cond = cond_result?;
                    let decided = proof_admission::closed_guard(&cond, &mut Default::default())
                        .map_err(|_| unsupported(budget_reason))?;
                    match decided {
                        Some(false) => continue,
                        Some(true) => {
                            let premise = if prior_negations.is_empty() {
                                None
                            } else {
                                Some(crate::canonical::conjunction(prior_negations.clone(), id)?)
                            };
                            arms.push((DispatchTarget::Transition(arm.target), premise));
                            definitely_taken = true;
                            break;
                        }
                        None => {
                            if closed_only {
                                return Ok(Vec::new());
                            }
                            let mut clauses = prior_negations.clone();
                            clauses.push(cond.clone());
                            let premise = crate::canonical::conjunction(clauses, id)?;
                            arms.push((DispatchTarget::Transition(arm.target), Some(premise)));
                            prior_negations.push(negate_proposition_flat(cond, id)?);
                        }
                    }
                }
                if !definitely_taken {
                    let premise = if prior_negations.is_empty() {
                        None
                    } else {
                        Some(crate::canonical::conjunction(prior_negations, id)?)
                    };
                    arms.push((DispatchTarget::Transition(fallback.target), premise));
                }
                Ok(arms)
            }
            DispatchTail::StructuralChain(transitions) => self.collect_structural_dispatch_arms(
                id,
                local_scope,
                &transitions,
                closed_only,
                budget_reason,
            ),
        }
    }

    fn collect_structural_dispatch_arms(
        &mut self,
        id: MachineId,
        local_scope: &ClauseScope<'_>,
        transitions: &[&crate::source_state::statement::TableTransition],
        closed_only: bool,
        budget_reason: &'static str,
    ) -> Checked<Vec<(DispatchTarget, Option<semantic_vocabulary::Proposition>)>> {
        use crate::source_state::expression::{BinaryOperator, ExpressionNode};
        use crate::source_state::statement::TransitionGuardNode;
        use semantic_vocabulary::{Proposition, StructuralCaseSubject};

        let unsupported = |reason| refuse_at(id, Unserved::Contract(reason));
        let typed = self.typed;
        let subject_expr = transitions
            .iter()
            .find_map(
                |arm| match typed.statement_table.transition_patterns(arm.patterns) {
                    [p] if p.subject.is_valid() => Some(p.subject),
                    _ => None,
                },
            )
            .ok_or_else(|| {
                unsupported("predicate body is not an exhaustive Boolean or guarded dispatch")
            })?;
        for arm in transitions {
            if let [p] = typed.statement_table.transition_patterns(arm.patterns)
                && p.subject.is_valid()
                && !typed
                    .expression_table
                    .expressions_structurally_equal(p.subject, subject_expr)
            {
                return Err(unsupported(
                    "predicate body is not an exhaustive Boolean or guarded dispatch",
                ));
            }
        }
        let Some((root, path, value_type)) = self.projected(id, local_scope, subject_expr)? else {
            return Err(unsupported(
                "predicate body is not an exhaustive Boolean or guarded dispatch",
            ));
        };
        let Some(record) = self.opened(id, Some(value_type), Access::Read)? else {
            return Err(unsupported(
                "predicate body is not an exhaustive Boolean or guarded dispatch",
            ));
        };
        let dispatch_origin = crate::SourceOrigin::of(transitions[0].source_span);
        match self.data_type(id, record.record())?.shape {
            StorageShape::Sum(ref cases) if !cases.is_empty() => {
                let case_count = cases.len();
                let mut covered = vec![false; case_count];
                let mut case_failures: Vec<Vec<Proposition>> = vec![Vec::new(); case_count];
                let mut arms = Vec::with_capacity(transitions.len());

                for arm in transitions {
                    let arm_origin = crate::SourceOrigin::of(arm.source_span);
                    let named_case_from_pattern = |program: &mut Self| -> Checked<Option<usize>> {
                        match typed.statement_table.transition_patterns(arm.patterns) {
                            [p] if p.is_structural
                                || (p.pattern.head.is_valid()
                                    && !program.names_domain(&p.pattern)) =>
                            {
                                program
                                    .case_pattern(id, record, &p.pattern, arm_origin)
                                    .map(Some)
                            }
                            [p] if !p.is_structural && p.pattern.condition.is_valid() => {
                                if let ExpressionNode::Binary(bin) =
                                    typed.expression_table.expression(p.pattern.condition)
                                    && bin.operator == BinaryOperator::Equal
                                    && let Some(case_sym) = program
                                        .named_case(bin.right)
                                        .or_else(|| program.named_case(bin.left))
                                {
                                    let case = program.case_position(id, record, case_sym)?;
                                    if !program.source(id, record.record())?.cases[case]
                                        .1
                                        .is_empty()
                                    {
                                        return Err(crate::reject(
                                            id,
                                            arm_origin,
                                            "case pattern requires its payload fields",
                                        ));
                                    }
                                    return Ok(Some(case));
                                }
                                Ok(None)
                            }
                            _ => Ok(None),
                        }
                    };
                    if let Some(case) = named_case_from_pattern(self)? {
                        if covered[case] {
                            continue;
                        }
                        let membership = Proposition::StructuralCaseMembership {
                            subject: StructuralCaseSubject::new(root, path.clone()),
                            case: self.data_type(id, record.record())?.cases()[case].id,
                        };
                        let TransitionGuardNode::When(guard_expr) = arm.guard else {
                            return Err(unsupported(
                                "predicate body is not an exhaustive Boolean or guarded dispatch",
                            ));
                        };
                        let saved = self.enclosing_requires.len();
                        self.enclosing_requires
                            .extend(case_failures[case].iter().cloned());
                        let full_cond = self.clause(id, local_scope, guard_expr);
                        self.enclosing_requires.truncate(saved);
                        let full_cond = full_cond?;

                        let mut extra_parts = Vec::new();
                        match &full_cond {
                            Proposition::Conjunction(parts) => {
                                for part in parts {
                                    if *part != membership && *part != Proposition::Truth {
                                        extra_parts.push(part.clone());
                                    }
                                }
                            }
                            other if *other != membership && *other != Proposition::Truth => {
                                extra_parts.push(other.clone());
                            }
                            _ => {}
                        }
                        if !extra_parts.is_empty() {
                            let extra_prop =
                                crate::canonical::conjunction(extra_parts.clone(), id)?;
                            let decided =
                                proof_admission::closed_guard(&extra_prop, &mut Default::default())
                                    .map_err(|_| unsupported(budget_reason))?;
                            if decided == Some(false) {
                                continue;
                            }
                            if decided == Some(true) {
                                extra_parts.clear();
                            }
                        }
                        if closed_only {
                            return Ok(Vec::new());
                        }
                        let mut premise_parts = vec![membership];
                        premise_parts.extend(case_failures[case].iter().cloned());
                        premise_parts.extend(extra_parts.iter().cloned());
                        let premise = crate::canonical::conjunction(premise_parts, id)?;
                        arms.push((DispatchTarget::Transition(arm.target), Some(premise)));
                        if extra_parts.is_empty() {
                            covered[case] = true;
                        } else {
                            let extra_prop = crate::canonical::conjunction(extra_parts, id)?;
                            case_failures[case].push(negate_proposition_flat(extra_prop, id)?);
                        }
                    } else if is_ordinary_fallback_arm(typed, arm)
                        || matches!(
                            typed.statement_table.transition_patterns(arm.patterns),
                            [] | [_] if matches!(arm.guard, TransitionGuardNode::When(_))
                        )
                    {
                        for case in 0..case_count {
                            if covered[case] {
                                continue;
                            }
                            let membership = Proposition::StructuralCaseMembership {
                                subject: StructuralCaseSubject::new(root, path.clone()),
                                case: self.data_type(id, record.record())?.cases()[case].id,
                            };
                            let mut premise_parts = vec![membership];
                            premise_parts.extend(case_failures[case].iter().cloned());
                            if let TransitionGuardNode::When(guard_expr) = arm.guard {
                                let saved = self.enclosing_requires.len();
                                self.enclosing_requires
                                    .extend(premise_parts.iter().cloned());
                                let guard = self.clause(id, local_scope, guard_expr);
                                self.enclosing_requires.truncate(saved);
                                let guard = guard?;
                                let decided =
                                    proof_admission::closed_guard(&guard, &mut Default::default())
                                        .map_err(|_| unsupported(budget_reason))?;
                                match decided {
                                    Some(false) => continue,
                                    Some(true) => covered[case] = true,
                                    None => {
                                        if guard != Proposition::Truth {
                                            premise_parts.push(guard.clone());
                                            case_failures[case]
                                                .push(negate_proposition_flat(guard, id)?);
                                        } else {
                                            covered[case] = true;
                                        }
                                    }
                                }
                            } else {
                                covered[case] = true;
                            }
                            if closed_only {
                                return Ok(Vec::new());
                            }
                            let premise = crate::canonical::conjunction(premise_parts, id)?;
                            arms.push((DispatchTarget::Transition(arm.target), Some(premise)));
                        }
                    } else {
                        return Err(unsupported(
                            "predicate body is not an exhaustive Boolean or guarded dispatch",
                        ));
                    }
                }
                if covered.contains(&false) {
                    return Err(crate::reject(
                        id,
                        dispatch_origin,
                        "predicate dispatch must be exhaustive",
                    ));
                }
                Ok(arms)
            }
            StorageShape::Record(_) => {
                let mut prior_negations: Vec<Proposition> = Vec::new();
                let mut arms = Vec::with_capacity(transitions.len());
                let mut exhaustive = false;

                for arm in transitions {
                    let arm_origin = crate::SourceOrigin::of(arm.source_span);
                    let unconditional = match typed
                        .statement_table
                        .transition_patterns(arm.patterns)
                    {
                        [p] if p.is_structural
                            || (p.pattern.head.is_valid() && !self.names_domain(&p.pattern)) =>
                        {
                            self.check_record_pattern(id, record, &p.pattern, arm_origin)?;
                            !arm.has_row_guard && !self.has_pattern_predicate(&p.pattern)
                        }
                        _ if is_ordinary_fallback_arm(typed, arm) => true,
                        [] | [_] if matches!(arm.guard, TransitionGuardNode::When(_)) => false,
                        _ => {
                            return Err(unsupported(
                                "predicate body is not an exhaustive Boolean or guarded dispatch",
                            ));
                        }
                    };
                    if unconditional {
                        let premise = if prior_negations.is_empty() {
                            None
                        } else {
                            Some(crate::canonical::conjunction(prior_negations, id)?)
                        };
                        arms.push((DispatchTarget::Transition(arm.target), premise));
                        exhaustive = true;
                        break;
                    }
                    let TransitionGuardNode::When(guard_expr) = arm.guard else {
                        return Err(unsupported(
                            "predicate body is not an exhaustive Boolean or guarded dispatch",
                        ));
                    };
                    let saved = self.enclosing_requires.len();
                    self.enclosing_requires
                        .extend(prior_negations.iter().cloned());
                    let cond = self.clause(id, local_scope, guard_expr);
                    self.enclosing_requires.truncate(saved);
                    let cond = cond?;
                    let decided = proof_admission::closed_guard(&cond, &mut Default::default())
                        .map_err(|_| unsupported(budget_reason))?;
                    match decided {
                        Some(false) => continue,
                        Some(true) => {
                            let premise = if prior_negations.is_empty() {
                                None
                            } else {
                                Some(crate::canonical::conjunction(prior_negations, id)?)
                            };
                            arms.push((DispatchTarget::Transition(arm.target), premise));
                            exhaustive = true;
                            break;
                        }
                        None => {
                            if closed_only {
                                return Ok(Vec::new());
                            }
                            let mut clauses = prior_negations.clone();
                            clauses.push(cond.clone());
                            let premise = crate::canonical::conjunction(clauses, id)?;
                            arms.push((DispatchTarget::Transition(arm.target), Some(premise)));
                            prior_negations.push(negate_proposition_flat(cond, id)?);
                        }
                    }
                }
                if !exhaustive {
                    return Err(crate::reject(
                        id,
                        dispatch_origin,
                        "predicate dispatch must be exhaustive",
                    ));
                }
                Ok(arms)
            }
            _ => Err(unsupported(
                "predicate body is not an exhaustive Boolean or guarded dispatch",
            )),
        }
    }
}

fn negate_proposition_flat(
    mut prop: semantic_vocabulary::Proposition,
    id: MachineId,
) -> Checked<semantic_vocabulary::Proposition> {
    use semantic_vocabulary::Proposition;
    let negation = crate::read::clauses::contracts::negated;
    let Proposition::Conjunction(parts) = &mut prop else {
        return Ok(negation(prop));
    };
    let parts = std::mem::take(parts);
    let mut flattened = Vec::new();
    for part in parts {
        let mut neg = negation(part);
        if let Proposition::Disjunction(inner) = &mut neg {
            flattened.extend(std::mem::take(inner));
        } else {
            flattened.push(neg);
        }
    }
    crate::canonical::disjunction(flattened, id)
}

enum DispatchTarget {
    Expression(crate::source_state::expression::ExpressionHandle),
    Transition(crate::source_state::statement::TransitionTargetHandle),
}

enum DispatchTail<'a> {
    Expression(crate::source_state::expression::ExpressionHandle),
    SingleTransition(&'a crate::source_state::statement::TableTransition),
    BooleanPair {
        first: &'a crate::source_state::statement::TableTransition,
        first_value: bool,
        second: &'a crate::source_state::statement::TableTransition,
        second_value: bool,
        subject: crate::source_state::expression::ExpressionHandle,
    },
    GuardedChain {
        guarded: Vec<(
            &'a crate::source_state::statement::TableTransition,
            crate::source_state::expression::ExpressionHandle,
            Option<crate::source_state::expression::ExpressionHandle>,
        )>,
        fallback: &'a crate::source_state::statement::TableTransition,
    },
    StructuralChain(Vec<&'a crate::source_state::statement::TableTransition>),
}

fn boolean_pattern(
    typed: &crate::source_state::TypedTrees,
    arm: &crate::source_state::statement::TableTransition,
) -> Option<(crate::source_state::expression::ExpressionHandle, bool)> {
    use crate::source_state::expression::{BinaryOperator, ExpressionNode};
    use crate::source_state::statement::{TransitionExit, TransitionGuardNode};

    let [p] = typed.statement_table.transition_patterns(arm.patterns) else {
        return None;
    };
    if arm.exit != TransitionExit::Ordinary
        || arm.has_row_guard
        || arm.continuation.is_valid()
        || !arm.proof_selectors.is_empty()
        || p.is_structural
        || !p.pattern.fields.is_empty()
        || p.pattern.guard.is_valid()
        || !p.pattern.proof_selectors.is_empty()
        || p.pattern.head.is_valid()
        || !p.pattern.condition.is_valid()
        || p.pattern.application_type.is_valid()
    {
        return None;
    }
    let ExpressionNode::Binary(binary) = typed.expression_table.expression(p.pattern.condition)
    else {
        return None;
    };
    let TransitionGuardNode::When(guard) = arm.guard else {
        return None;
    };
    if binary.operator != BinaryOperator::Equal
        || !typed
            .expression_table
            .expressions_structurally_equal(binary.left, p.subject)
        || !typed
            .expression_table
            .expressions_structurally_equal(guard, p.pattern.condition)
    {
        return None;
    }
    match typed.expression_table.expression(binary.right) {
        ExpressionNode::Boolean(b) => Some((p.subject, *b)),
        _ => None,
    }
}

fn is_ordinary_fallback_arm(
    typed: &crate::source_state::TypedTrees,
    arm: &crate::source_state::statement::TableTransition,
) -> bool {
    use crate::source_state::statement::{TransitionExit, TransitionGuardNode};

    if arm.exit != TransitionExit::Ordinary
        || arm.has_row_guard
        || arm.continuation.is_valid()
        || !arm.proof_selectors.is_empty()
        || arm.guard != TransitionGuardNode::Always
        || !arm.target.is_valid()
    {
        return false;
    }
    match typed.statement_table.transition_patterns(arm.patterns) {
        [] => true,
        [p] => {
            !p.is_structural
                && p.pattern.fields.is_empty()
                && !p.pattern.guard.is_valid()
                && p.pattern.proof_selectors.is_empty()
                && !p.pattern.head.is_valid()
                && !p.pattern.condition.is_valid()
                && !p.pattern.application_type.is_valid()
        }
        _ => false,
    }
}

fn ordinary_when_arm(
    typed: &crate::source_state::TypedTrees,
    arm: &crate::source_state::statement::TableTransition,
) -> Option<(
    crate::source_state::expression::ExpressionHandle,
    Option<crate::source_state::expression::ExpressionHandle>,
)> {
    use crate::source_state::statement::{TransitionExit, TransitionGuardNode};

    if arm.exit != TransitionExit::Ordinary
        || arm.continuation.is_valid()
        || !arm.proof_selectors.is_empty()
        || !arm.target.is_valid()
    {
        return None;
    }
    let TransitionGuardNode::When(guard) = arm.guard else {
        return None;
    };
    match typed.statement_table.transition_patterns(arm.patterns) {
        [] => Some((guard, None)),
        [p] if !p.is_structural
            && p.pattern.fields.is_empty()
            && !p.pattern.guard.is_valid()
            && p.pattern.proof_selectors.is_empty()
            && !p.pattern.head.is_valid()
            && !p.pattern.application_type.is_valid() =>
        {
            if arm.has_row_guard {
                return Some((guard, None));
            }
            if p.pattern.condition.is_valid()
                && typed
                    .expression_table
                    .expressions_structurally_equal(guard, p.pattern.condition)
            {
                let extra = (p.pattern.condition != guard).then_some(p.pattern.condition);
                Some((guard, extra))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn classify_dispatch_tail<'a>(
    typed: &crate::source_state::TypedTrees,
    statements: &'a [crate::source_state::statement::StatementNode],
) -> Option<(
    &'a [crate::source_state::statement::StatementNode],
    DispatchTail<'a>,
)> {
    use crate::source_state::statement::{StatementNode, TransitionExit};

    let split = statements
        .iter()
        .position(|statement| !matches!(statement, StatementNode::LocalData(_)))?;
    let (locals, tail) = statements.split_at(split);
    let kind = match tail {
        [StatementNode::Expression(expr)] => DispatchTail::Expression(*expr),
        [StatementNode::Transition(arm)] if is_ordinary_fallback_arm(typed, arm) => {
            DispatchTail::SingleTransition(arm)
        }
        [
            StatementNode::Transition(first),
            StatementNode::Transition(second),
        ] if boolean_pattern(typed, first)
            .zip(boolean_pattern(typed, second))
            .is_some_and(|((s1, b1), (s2, b2))| {
                b1 != b2
                    && typed
                        .expression_table
                        .expressions_structurally_equal(s1, s2)
            }) =>
        {
            let (subject, first_value) = boolean_pattern(typed, first).expect("checked above");
            let (_, second_value) = boolean_pattern(typed, second).expect("checked above");
            DispatchTail::BooleanPair {
                first,
                first_value,
                second,
                second_value,
                subject,
            }
        }
        [rest @ .., StatementNode::Transition(fallback)]
            if !rest.is_empty()
                && is_ordinary_fallback_arm(typed, fallback)
                && rest.iter().all(|statement| {
                    matches!(statement, StatementNode::Transition(arm) if ordinary_when_arm(typed, arm).is_some())
                }) =>
        {
            let mut guarded = Vec::with_capacity(rest.len());
            for statement in rest {
                let StatementNode::Transition(arm) = statement else {
                    unreachable!("checked above");
                };
                let (guard, extra) = ordinary_when_arm(typed, arm).expect("checked above");
                guarded.push((arm, guard, extra));
            }
            DispatchTail::GuardedChain { guarded, fallback }
        }
        arms if !arms.is_empty()
            && arms.iter().all(|statement| {
                matches!(
                    statement,
                    StatementNode::Transition(arm)
                        if arm.exit == TransitionExit::Ordinary
                            && !arm.continuation.is_valid()
                            && arm.proof_selectors.is_empty()
                            && arm.target.is_valid()
                            && typed.statement_table.transition_patterns(arm.patterns).len() <= 1
                )
            }) =>
        {
            let transitions = arms
                .iter()
                .map(|statement| match statement {
                    StatementNode::Transition(arm) => arm,
                    _ => unreachable!("checked above"),
                })
                .collect();
            DispatchTail::StructuralChain(transitions)
        }
        _ => return None,
    };
    Some((locals, kind))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::machine::Machine;
    use crate::source_state::state::State;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason;

    #[test]
    fn synthesized_comparison_and_nonterminating_dispatch_classify_handoff_and_violation() {
        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("synth_eq")),
                (SymbolKind::State, SymbolNameRef::Static("entry")),
                (SymbolKind::Machine, SymbolNameRef::Static("nonterm")),
                (SymbolKind::State, SymbolNameRef::Static("entry")),
            ],
        );
        let synth_sym = children.handle_at(0);
        let synth_state_sym = children.handle_at(1);
        let nonterm_sym = children.handle_at(2);
        let nonterm_state_sym = children.handle_at(3);

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let synth_states = typed.machine_states.insert_many([State {
            symbol: synth_state_sym,
            ..Default::default()
        }]);
        let nonterm_states = typed.machine_states.insert_many([State {
            symbol: nonterm_state_sym,
            ..Default::default()
        }]);
        let mut nonterm_machine = Machine {
            symbol: nonterm_sym,
            states: nonterm_states,
            ..Default::default()
        };
        nonterm_machine.termination_plan.interface =
            source_declarations::TerminationInterface::Published(
                source_declarations::TerminationGuarantee::NoGuarantee,
            );
        typed.push_machine(Machine {
            symbol: synth_sym,
            states: synth_states,
            body_is_present: false,
            ..Default::default()
        });
        typed.push_machine(nonterm_machine);

        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("1 is nonzero");
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: SymbolHandle::invalid(),
            result: ResultTerm::Absent("no result"),
            subject: None,
            formal_fields: false,
            logical: None,
        };
        let call = TableCallExpression::default();

        // Bodyless synthesized comparison -> ForeignIdentity.
        let synth_err = program
            .unfold_synthesized_comparison(id, &scope, &call, synth_sym)
            .expect_err("bodyless synthesized comparison must refuse as ForeignIdentity");
        assert_eq!(synth_err.reason, RefusalReason::ForeignIdentity);

        // Non-terminating predicate dispatch -> Violation.
        let nonterm_err = program
            .dispatch_proposition(id, &scope, nonterm_sym)
            .expect_err("non-terminating predicate dispatch must reject as Violation");
        assert_eq!(nonterm_err.reason, RefusalReason::Violation);

        // Missing clause owner state in scoped_overload -> ForeignIdentity.
        let owner_err = program
            .scoped_overload(id, &scope, source_text::SourceSpan::default(), &[], &call)
            .expect_err("missing owner state must refuse as ForeignIdentity");
        assert_eq!(owner_err.reason, RefusalReason::ForeignIdentity);

        // Operational acknowledgement on a clause call -> Violation.
        let mut ack_call = TableCallExpression::default();
        ack_call.operational_acknowledgement.acknowledges_suspend = true;
        let ack_err = program
            .selected_clause_machine(id, None, &ack_call)
            .expect_err("clause call acknowledging suspend must reject as Violation");
        assert_eq!(ack_err.reason, RefusalReason::Violation);

        // Bodyless machine in unfold_machine and unfold_definition -> Violation.
        let unfold_err = program
            .unfold_machine(
                id,
                &scope,
                source_text::SourceSpan::default(),
                &[],
                &call,
                synth_sym,
            )
            .err()
            .expect("bodyless machine in unfold_machine must reject as Violation");
        assert_eq!(unfold_err.reason, RefusalReason::Violation);
        assert!(unfold_err.detail.contains("no body to unfold"));

        let def_err = program
            .unfold_definition(id, synth_sym, synth_sym, |_, _, _| Ok(()))
            .err()
            .expect("bodyless machine in unfold_definition must reject as Violation");
        assert_eq!(def_err.reason, RefusalReason::Violation);
        assert!(def_err.detail.contains("no body to unfold"));
    }

    #[test]
    fn clause_calls_classify_retired_coercion_compiler_ops_and_terminal_dispatch() {
        use crate::source_state::statement::{
            StatementNode, TableTransition, TransitionExit, TransitionGuardNode,
            TransitionTargetNode,
        };
        use crate::source_state::types::TypeReferenceHandle;

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            [
                (
                    SymbolKind::Machine,
                    SymbolNameRef::Static("terminating_pred"),
                ),
                (SymbolKind::State, SymbolNameRef::Static("entry")),
            ],
        );
        let pred_sym = children.handle_at(0);
        let pred_state_sym = children.handle_at(1);

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let terminal_target = typed
            .statement_table
            .insert_transition_target(TransitionTargetNode::Terminal);
        let stmts = typed
            .statement_table
            .insert_statements([StatementNode::Transition(TableTransition {
                exit: TransitionExit::Ordinary,
                guard: TransitionGuardNode::Always,
                target: terminal_target,
                ..Default::default()
            })]);
        let states = typed.machine_states.insert_many([State {
            symbol: pred_state_sym,
            statement_nodes: stmts,
            ..Default::default()
        }]);
        typed.push_machine(Machine {
            symbol: pred_sym,
            states,
            body_is_present: true,
            ..Default::default()
        });

        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("1 is nonzero");
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &[],
            owner: SymbolHandle::invalid(),
            result: ResultTerm::Absent("no result"),
            subject: None,
            formal_fields: false,
            logical: None,
        };

        // Retired exact_coercion_target in a clause call -> ForeignIdentity.
        let coercion_call = TableCallExpression {
            exact_coercion_target: TypeReferenceHandle::from_parts(1, 1),
            ..Default::default()
        };
        let coercion_err = program
            .selected_clause_machine(id, None, &coercion_call)
            .expect_err("retired exact_coercion_target must refuse as ForeignIdentity");
        assert_eq!(coercion_err.reason, RefusalReason::ForeignIdentity);

        // Build selection in a clause call -> Violation.
        let build_call = TableCallExpression {
            build_selection: arena::Handle::from_parts(1, 1),
            ..Default::default()
        };
        let build_err = program
            .selected_clause_machine(id, None, &build_call)
            .expect_err("Build operation in a clause must reject as Violation");
        assert_eq!(build_err.reason, RefusalReason::Violation);

        // Terminal transition target in predicate dispatch -> Violation.
        let term_err = program
            .dispatch_proposition(id, &scope, pred_sym)
            .expect_err(
                "terminal transition target in predicate dispatch must reject as Violation",
            );
        assert_eq!(term_err.reason, RefusalReason::Violation);
        assert!(
            term_err
                .detail
                .contains("cannot terminate without returning a value"),
            "{term_err:?}"
        );
    }

    #[test]
    fn qualified_local_in_predicate_dispatch_preserves_and_restores_unfolding_qualification() {
        use crate::source_state::expression::{
            BinaryOperator, ExpressionNode, NamePath, TableBinaryExpression,
        };
        use crate::source_state::name::Identifier;
        use crate::source_state::statement::{StatementNode, TableLocalData};
        use crate::source_state::types::{TypeConstraintNode, TypeReferenceNode};
        use crate::source_symbols::builtin_type_symbols;
        use numerics::arithmetic::ArithmeticDomain;
        use numerics::integer_carrier::FixedInteger;
        use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
        use symbols::BuiltinTypeAtom;

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Machine, SymbolNameRef::Static("check_wrap")),
                (SymbolKind::State, SymbolNameRef::Static("entry")),
                (SymbolKind::Parameter, SymbolNameRef::Static("x")),
                (SymbolKind::Local, SymbolNameRef::Static("y")),
                (SymbolKind::Machine, SymbolNameRef::Static("bad_wrap")),
                (SymbolKind::State, SymbolNameRef::Static("entry")),
                (SymbolKind::Local, SymbolNameRef::Static("z")),
            ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let base = symbols::BUILTIN_TYPE_COUNT;
        let check_sym = handles[base];
        let check_state = handles[base + 1];
        let param_x = handles[base + 2];
        let local_y = handles[base + 3];
        let bad_sym = handles[base + 4];
        let bad_state = handles[base + 5];
        let local_z = handles[base + 6];

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let u32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
            .unwrap();
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let mut wrap_constraints = arena::HandleSpan::empty();
        typed.type_reference_table.push_constraint(
            &mut wrap_constraints,
            TypeConstraintNode::ArithmeticDomain(ArithmeticDomain::Wrapping),
        );
        let wrap_u32_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: u32_ref,
                constraints: wrap_constraints,
            });

        let name_expr = |typed: &mut TypedTrees, symbol, text: &str| {
            let path = NamePath::resolved(vec![Identifier::generated(text)], symbol, symbol);
            typed.expression_table.insert_name_path(&path)
        };
        let x_init = name_expr(&mut typed, param_x, "x");
        let y_read = name_expr(&mut typed, local_y, "y");
        let x_read = name_expr(&mut typed, param_x, "x");
        let eq_expr =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::Equal,
                    left: y_read,
                    right: x_read,
                    policy: ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));
        let check_stmts = typed.statement_table.insert_statements([
            StatementNode::LocalData(TableLocalData {
                role: language_core::LocalBindingRole::Value,
                symbol: local_y,
                name: Identifier::generated("y"),
                type_reference: wrap_u32_ref,
                initial_value: x_init,
                is_mutable: false,
                ..Default::default()
            }),
            StatementNode::Expression(eq_expr),
        ]);
        let check_states = typed.machine_states.insert_many([State {
            symbol: check_state,
            statement_nodes: check_stmts,
            ..Default::default()
        }]);
        typed.push_machine(Machine {
            symbol: check_sym,
            states: check_states,
            body_is_present: true,
            ..Default::default()
        });

        // Negative twin: declares plain `u32` local initialized from `u32 wrapping` formal.
        let bad_x_init = name_expr(&mut typed, param_x, "x");
        let z_read = name_expr(&mut typed, local_z, "z");
        let bad_x_read = name_expr(&mut typed, param_x, "x");
        let bad_eq = typed
            .expression_table
            .insert(ExpressionNode::Binary(TableBinaryExpression {
                operator: BinaryOperator::Equal,
                left: z_read,
                right: bad_x_read,
                policy: ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
            }));
        let bad_stmts = typed.statement_table.insert_statements([
            StatementNode::LocalData(TableLocalData {
                role: language_core::LocalBindingRole::Value,
                symbol: local_z,
                name: Identifier::generated("z"),
                type_reference: u32_ref,
                initial_value: bad_x_init,
                is_mutable: false,
                ..Default::default()
            }),
            StatementNode::Expression(bad_eq),
        ]);
        let bad_states = typed.machine_states.insert_many([State {
            symbol: bad_state,
            statement_nodes: bad_stmts,
            ..Default::default()
        }]);
        typed.push_machine(Machine {
            symbol: bad_sym,
            states: bad_states,
            body_is_present: true,
            ..Default::default()
        });

        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let wrap_qual = Qualification {
            policy: Some(crate::body::Policy::Wrapping),
            ..Qualification::NONE
        };
        let bound = [(
            param_x,
            ScalarTerm::value(ValueId::new(1).unwrap(), u32_scalar),
        )];
        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);

        // Positive twin: qualified local unfolds cleanly inside an active unfolding frame and
        // truncates its temporary entry from `frame.qualifications` on exit.
        let scope = ClauseScope {
            slots: &[],
            values: &[],
            bound: &bound,
            owner: check_sym,
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: false,
            logical: None,
        };
        let (prop, used) = program
            .within_unfolding(
                id,
                Unfolding::new(check_sym, 1, vec![(0, wrap_qual)]),
                |p| p.dispatch_proposition(id, &scope, check_sym),
            )
            .expect("qualified local in predicate dispatch must unfold cleanly");
        assert_eq!(used, vec![true]);
        assert!(matches!(
            prop,
            semantic_vocabulary::Proposition::Equal(_, _)
        ));

        // Negative twin: mismatching local qualification rejects with Violation.
        let bad_scope = ClauseScope {
            owner: bad_sym,
            ..scope
        };
        let err = program
            .within_unfolding(id, Unfolding::new(bad_sym, 1, vec![(0, wrap_qual)]), |p| {
                p.dispatch_proposition(id, &bad_scope, bad_sym)
            })
            .expect_err("mistyped qualified local in predicate dispatch must reject");
        assert_eq!(err.reason, RefusalReason::Violation);
    }

    #[test]
    fn synthesized_comparison_and_shared_reference_projection_accept_nested_fields() {
        use crate::source_state::data::{DataDefinition, DataField, DataMember};
        use crate::source_state::expression::{
            BinaryOperator, ExpressionNode, MemberSelection, NamePath, TableBinaryExpression,
            TableBorrowExpression, TableMemberExpression,
        };
        use crate::source_state::name::Identifier;
        use crate::source_state::signature::StateParameter;
        use crate::source_state::statement::StatementNode;
        use crate::source_state::types::TypeReferenceNode;
        use crate::source_symbols::builtin_type_symbols;
        use numerics::integer_carrier::FixedInteger;
        use symbols::BuiltinTypeAtom;

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Data, SymbolNameRef::Static("Pair")),
                (SymbolKind::Field, SymbolNameRef::Static("x")),
                (SymbolKind::Data, SymbolNameRef::Static("Outer")),
                (SymbolKind::Field, SymbolNameRef::Static("left")),
                (SymbolKind::Field, SymbolNameRef::Static("right")),
                (SymbolKind::Parameter, SymbolNameRef::Static("outer")),
                (SymbolKind::Machine, SymbolNameRef::Static("pair_eq")),
                (SymbolKind::State, SymbolNameRef::Static("entry")),
                (SymbolKind::Parameter, SymbolNameRef::Static("a")),
                (SymbolKind::Parameter, SymbolNameRef::Static("b")),
                (SymbolKind::Parameter, SymbolNameRef::Static("self_ref")),
            ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let base = symbols::BUILTIN_TYPE_COUNT;
        let pair_sym = handles[base];
        let pair_x = handles[base + 1];
        let outer_sym = handles[base + 2];
        let outer_left = handles[base + 3];
        let outer_right = handles[base + 4];
        let param_outer = handles[base + 5];
        let eq_sym = handles[base + 6];
        let eq_state = handles[base + 7];
        let param_a = handles[base + 8];
        let param_b = handles[base + 9];
        let self_ref_sym = handles[base + 10];

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let u32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
            .unwrap();
        let bool_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Bool)
            .unwrap();
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let bool_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: bool_symbol,
            name: Identifier::generated("bool"),
        });
        let pair_members = typed
            .data_members
            .insert_many([DataMember::Field(DataField {
                symbol: pair_x,
                name: Identifier::generated("x"),
                type_reference: u32_ref,
                relevance: language_core::BindingRelevance::Relevant,
                ..Default::default()
            })]);
        typed.push_data_definition(DataDefinition {
            symbol: pair_sym,
            name: Identifier::generated("Pair"),
            members: pair_members,
            ..Default::default()
        });
        let pair_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: pair_sym,
            name: Identifier::generated("Pair"),
        });
        let outer_members = typed.data_members.insert_many([
            DataMember::Field(DataField {
                symbol: outer_left,
                name: Identifier::generated("left"),
                type_reference: pair_ref,
                relevance: language_core::BindingRelevance::Relevant,
                ..Default::default()
            }),
            DataMember::Field(DataField {
                symbol: outer_right,
                name: Identifier::generated("right"),
                type_reference: pair_ref,
                relevance: language_core::BindingRelevance::Relevant,
                ..Default::default()
            }),
        ]);
        typed.push_data_definition(DataDefinition {
            symbol: outer_sym,
            name: Identifier::generated("Outer"),
            members: outer_members,
            ..Default::default()
        });
        let outer_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: outer_sym,
            name: Identifier::generated("Outer"),
        });
        let shared_pair_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: pair_ref,
                access: language_core::ReferenceAccess::Shared,
                lifetime: None,
            });

        let name_expr = |typed: &mut TypedTrees, symbol, text: &str| {
            let path = NamePath::resolved(vec![Identifier::generated(text)], symbol, symbol);
            typed.expression_table.insert_name_path(&path)
        };
        let member_expr = |typed: &mut TypedTrees, receiver, field_sym, text: &str| {
            typed
                .expression_table
                .insert(ExpressionNode::Member(TableMemberExpression {
                    receiver,
                    selection: MemberSelection::Field(field_sym),
                    member: Identifier::generated(text),
                    case_variant: None,
                }))
        };
        // Synthesized comparison body: `a.x == b.x`
        let a_name = name_expr(&mut typed, param_a, "a");
        let b_name = name_expr(&mut typed, param_b, "b");
        let a_x = member_expr(&mut typed, a_name, pair_x, "x");
        let b_x = member_expr(&mut typed, b_name, pair_x, "x");
        let body_eq =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::Equal,
                    left: a_x,
                    right: b_x,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));
        let eq_params = typed.state_parameters.insert_many([
            StateParameter {
                symbol: param_a,
                name: Identifier::generated("a"),
                type_reference: shared_pair_ref,
                is_const: false,
                is_mutable: false,
                relevance: language_core::BindingRelevance::Relevant,
            },
            StateParameter {
                symbol: param_b,
                name: Identifier::generated("b"),
                type_reference: shared_pair_ref,
                is_const: false,
                is_mutable: false,
                relevance: language_core::BindingRelevance::Relevant,
            },
        ]);
        let eq_stmts = typed
            .statement_table
            .insert_statements([StatementNode::Expression(body_eq)]);
        let eq_states = typed.machine_states.insert_many([State {
            symbol: eq_state,
            parameters: eq_params,
            return_type: bool_ref,
            statement_nodes: eq_stmts,
            ..Default::default()
        }]);
        typed.push_machine(Machine {
            symbol: eq_sym,
            states: eq_states,
            body_is_present: true,
            ..Default::default()
        });

        let outer_name1 = name_expr(&mut typed, param_outer, "outer");
        let outer_name2 = name_expr(&mut typed, param_outer, "outer");
        let left_field = member_expr(&mut typed, outer_name1, outer_left, "left");
        let right_field = member_expr(&mut typed, outer_name2, outer_right, "right");
        let borrow_left =
            typed
                .expression_table
                .insert(ExpressionNode::Borrow(TableBorrowExpression {
                    target: left_field,
                    access: language_core::ReferenceAccess::Shared,
                }));
        let borrow_right =
            typed
                .expression_table
                .insert(ExpressionNode::Borrow(TableBorrowExpression {
                    target: right_field,
                    access: language_core::ReferenceAccess::Shared,
                }));
        let pos_args = typed
            .expression_table
            .insert_expression_handles([borrow_left, borrow_right]);
        let neg_args = typed
            .expression_table
            .insert_expression_handles([left_field, right_field]);
        let self_expr = name_expr(&mut typed, self_ref_sym, "self");

        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        let outer_ty = program.value_type(id, outer_ref).unwrap();
        let pair_ty = program.value_type(id, pair_ref).unwrap();
        let stored_shared_pair = program.value_type(id, shared_pair_ref).unwrap();
        let slots = [crate::read::Slot {
            symbol: param_outer,
            value_type: outer_ty,
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        }];
        let scope = ClauseScope {
            slots: &slots,
            values: &[],
            bound: &[],
            owner: root,
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: true,
            logical: None,
        };

        // Positive twin: `@outer.left == @outer.right` unfolds with nested field paths.
        let pos_call = TableCallExpression {
            target_symbol: eq_sym,
            arguments: pos_args,
            ..Default::default()
        };
        let prop = program
            .unfold_synthesized_comparison(id, &scope, &pos_call, eq_sym)
            .expect("synthesized comparison on nested record fields must unfold cleanly");
        assert!(matches!(
            prop,
            semantic_vocabulary::Proposition::Equal(_, _)
        ));

        // Negative twin: passing by-value `outer.left` without `@` rejects as Violation.
        let neg_call = TableCallExpression {
            target_symbol: eq_sym,
            arguments: neg_args,
            ..Default::default()
        };
        let neg_err = program
            .unfold_synthesized_comparison(id, &scope, &neg_call, eq_sym)
            .expect_err("by-value field passed to shared synthesized comparison must reject");
        assert_eq!(neg_err.reason, RefusalReason::Violation);

        // Domain subject `self` storing `@Pair` lends its referent directly through
        // `shared_borrowed_clause_projection`, while a plain `Pair` subject rejects as Violation.
        let ref_subject_scope = ClauseScope {
            slots: &[],
            subject: Some(crate::read::clauses::contracts::DataSubject {
                value_type: stored_shared_pair,
                symbol: self_ref_sym,
                root: PlaceId::new(1).unwrap(),
                path: &[],
                bare_fields: false,
            }),
            ..scope
        };
        let (_, (root_place, path)) = program
            .shared_borrowed_clause_projection(id, &ref_subject_scope, param_a, pair_ty, self_expr)
            .expect("domain subject storing a shared reference must lend its referent");
        assert_eq!(root_place, PlaceId::new(1).unwrap());
        assert_eq!(path.len(), 1);

        let plain_subject_scope = ClauseScope {
            slots: &[],
            subject: Some(crate::read::clauses::contracts::DataSubject {
                value_type: pair_ty,
                symbol: self_ref_sym,
                root: PlaceId::new(1).unwrap(),
                path: &[],
                bare_fields: false,
            }),
            ..scope
        };
        let Err(plain_err) = program.shared_borrowed_clause_projection(
            id,
            &plain_subject_scope,
            param_a,
            pair_ty,
            self_expr,
        ) else {
            panic!("plain non-reference domain subject without `@` must reject as Violation");
        };
        assert_eq!(plain_err.reason, RefusalReason::Violation);
    }

    #[test]
    fn value_static_parameter_and_lifetime_record_unfold_in_clause_calls() {
        use crate::source_state::data::{
            DataDefinition, DataField, DataMember, TypeParameter, TypeParameterKind,
        };
        use crate::source_state::expression::{
            BinaryOperator, ExpressionNode, NamePath, TableBinaryExpression,
        };
        use crate::source_state::name::Identifier;
        use crate::source_state::signature::StateParameter;
        use crate::source_state::statement::StatementNode;
        use crate::source_state::static_applications::{
            StaticMachineBinding, StaticMachineBindingValue,
        };
        use crate::source_state::types::TypeReferenceNode;
        use crate::source_symbols::builtin_type_symbols;
        use numerics::integer_carrier::FixedInteger;
        use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
        use symbols::BuiltinTypeAtom;

        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Data, SymbolNameRef::Static("View")),
                (SymbolKind::Field, SymbolNameRef::Static("ptr")),
                (SymbolKind::Data, SymbolNameRef::Static("Other")),
                (SymbolKind::Field, SymbolNameRef::Static("val")),
                (SymbolKind::Machine, SymbolNameRef::Static("check_view")),
                (SymbolKind::State, SymbolNameRef::Static("entry")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("limit")),
                (SymbolKind::Parameter, SymbolNameRef::Static("v")),
                (SymbolKind::Parameter, SymbolNameRef::Static("caller_v")),
                (SymbolKind::Parameter, SymbolNameRef::Static("caller_other")),
                (SymbolKind::Parameter, SymbolNameRef::Static("caller_n")),
                (SymbolKind::Parameter, SymbolNameRef::Static("caller_bad")),
                (SymbolKind::Machine, SymbolNameRef::Static("caller_machine")),
            ]),
        );
        let handles: Vec<_> = children.handles().collect();
        let base = symbols::BUILTIN_TYPE_COUNT;
        let view_sym = handles[base];
        let view_ptr = handles[base + 1];
        let other_sym = handles[base + 2];
        let other_val = handles[base + 3];
        let helper_sym = handles[base + 4];
        let helper_state = handles[base + 5];
        let limit_param = handles[base + 6];
        let param_v = handles[base + 7];
        let caller_v = handles[base + 8];
        let caller_other = handles[base + 9];
        let caller_n = handles[base + 10];
        let caller_bad = handles[base + 11];
        let caller_sym = handles[base + 12];

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let u32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::unsigned(32)))
            .unwrap();
        let i32_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Integer(FixedInteger::signed(32)))
            .unwrap();
        let bool_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Bool)
            .unwrap();
        let u32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: u32_symbol,
            name: Identifier::generated("u32"),
        });
        let i32_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: i32_symbol,
            name: Identifier::generated("i32"),
        });
        let bool_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: bool_symbol,
            name: Identifier::generated("bool"),
        });

        let shared_u32_a = typed
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: u32_ref,
                access: language_core::ReferenceAccess::Shared,
                lifetime: Some(Identifier::generated("a")),
            });
        let view_lifetimes = vec![Identifier::generated("a")];
        let view_members = typed
            .data_members
            .insert_many([DataMember::Field(DataField {
                symbol: view_ptr,
                name: Identifier::generated("ptr"),
                type_reference: shared_u32_a,
                relevance: language_core::BindingRelevance::Relevant,
                ..Default::default()
            })]);
        typed.push_data_definition(DataDefinition {
            symbol: view_sym,
            name: Identifier::generated("View"),
            lifetime_parameters: view_lifetimes,
            members: view_members,
            ..Default::default()
        });
        let other_members = typed
            .data_members
            .insert_many([DataMember::Field(DataField {
                symbol: other_val,
                name: Identifier::generated("val"),
                type_reference: u32_ref,
                relevance: language_core::BindingRelevance::Relevant,
                ..Default::default()
            })]);
        typed.push_data_definition(DataDefinition {
            symbol: other_sym,
            name: Identifier::generated("Other"),
            members: other_members,
            ..Default::default()
        });

        let callee_view_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: view_sym,
                base_name: Identifier::generated("View"),
                lifetime_arguments: vec![Identifier::generated("a")],
                arguments: arena::HandleSpan::empty(),
            });
        let caller_view_ref = typed
            .type_reference_table
            .insert(TypeReferenceNode::Generic {
                base_symbol: view_sym,
                base_name: Identifier::generated("View"),
                lifetime_arguments: vec![Identifier::generated("caller")],
                arguments: arena::HandleSpan::empty(),
            });
        let other_ref = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: other_sym,
            name: Identifier::generated("Other"),
        });

        let name_expr = |typed: &mut TypedTrees, symbol, text: &str| {
            let path = NamePath::resolved(vec![Identifier::generated(text)], symbol, symbol);
            typed.expression_table.insert_name_path(&path)
        };
        let limit_read1 = name_expr(&mut typed, limit_param, "limit");
        let limit_read2 = name_expr(&mut typed, limit_param, "limit");
        let helper_body =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    operator: BinaryOperator::Equal,
                    left: limit_read1,
                    right: limit_read2,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));
        let helper_tparams = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: limit_param,
            name: Identifier::generated("limit"),
            kind: TypeParameterKind::Value {
                type_reference: u32_ref,
            },
            ..Default::default()
        }]);
        let helper_params = typed.state_parameters.insert_many([StateParameter {
            symbol: param_v,
            name: Identifier::generated("v"),
            type_reference: callee_view_ref,
            is_const: false,
            is_mutable: false,
            relevance: language_core::BindingRelevance::Relevant,
        }]);
        let helper_stmts = typed
            .statement_table
            .insert_statements([StatementNode::Expression(helper_body)]);
        let helper_states = typed.machine_states.insert_many([State {
            symbol: helper_state,
            parameters: helper_params,
            return_type: bool_ref,
            statement_nodes: helper_stmts,
            ..Default::default()
        }]);
        typed.push_machine(Machine {
            symbol: helper_sym,
            lifetime_parameters: vec![Identifier::generated("a")],
            type_parameters: helper_tparams,
            states: helper_states,
            body_is_present: true,
            ..Default::default()
        });
        typed.push_machine(Machine {
            symbol: caller_sym,
            lifetime_parameters: vec![Identifier::generated("caller")],
            ..Default::default()
        });

        let caller_v_expr = name_expr(&mut typed, caller_v, "caller_v");
        let caller_other_expr = name_expr(&mut typed, caller_other, "caller_other");
        let caller_n_expr = name_expr(&mut typed, caller_n, "caller_n");
        let caller_bad_expr = name_expr(&mut typed, caller_bad, "caller_bad");
        let pos_args = typed
            .expression_table
            .insert_expression_handles([caller_v_expr]);
        let bad_rec_args = typed
            .expression_table
            .insert_expression_handles([caller_other_expr]);

        let good_arg = crate::source_state::expression::StaticMachineArgument {
            symbol: caller_n,
            ..Default::default()
        };
        let bad_arg = crate::source_state::expression::StaticMachineArgument {
            symbol: caller_bad,
            ..Default::default()
        };
        let good_app = typed.expression_table.retain_static_machine_application(
            helper_sym,
            Identifier::generated("check_view"),
            std::slice::from_ref(&good_arg),
        );
        {
            let app = typed
                .expression_table
                .static_machine_application_mut(good_app);
            app.lexical_owner = caller_sym;
            app.binding_declaration = helper_sym;
        }
        typed
            .expression_table
            .set_static_machine_application_bindings(
                good_app,
                &[StaticMachineBinding {
                    parameter: limit_param,
                    value: StaticMachineBindingValue::RuntimeValue {
                        type_reference: u32_ref,
                        subject: caller_n,
                        expression: caller_n_expr,
                    },
                }],
            );
        let bad_val_app = typed.expression_table.retain_static_machine_application(
            helper_sym,
            Identifier::generated("check_view"),
            std::slice::from_ref(&bad_arg),
        );
        {
            let app = typed
                .expression_table
                .static_machine_application_mut(bad_val_app);
            app.lexical_owner = caller_sym;
            app.binding_declaration = helper_sym;
        }
        typed
            .expression_table
            .set_static_machine_application_bindings(
                bad_val_app,
                &[StaticMachineBinding {
                    parameter: limit_param,
                    value: StaticMachineBindingValue::RuntimeValue {
                        type_reference: i32_ref,
                        subject: caller_bad,
                        expression: caller_bad_expr,
                    },
                }],
            );

        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        program.lifetime_owner = caller_sym;
        let caller_view_ty = program.value_type(id, caller_view_ref).unwrap();
        let other_ty = program.value_type(id, other_ref).unwrap();
        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let i32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
        let slots = [
            crate::read::Slot {
                symbol: caller_v,
                value_type: caller_view_ty,
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
            crate::read::Slot {
                symbol: caller_other,
                value_type: other_ty,
                assignable: false,
                homed: false,
                erased: false,
                borrowed: None,
                borrowed_regions: crate::body::Regions::NONE,
            },
        ];
        let bound = [
            (
                caller_n,
                ScalarTerm::value(ValueId::new(1).unwrap(), u32_scalar),
            ),
            (
                caller_bad,
                ScalarTerm::value(ValueId::new(2).unwrap(), i32_scalar),
            ),
        ];
        let scope = ClauseScope {
            slots: &slots,
            values: &[],
            bound: &bound,
            owner: caller_sym,
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: true,
            logical: None,
        };

        // Positive twin: `TypeParameterKind::Value` runtime value + lifetime-bearing `View<'caller>`
        // record unfold cleanly and keep the caller's region on `callee_slots`.
        let pos_call = TableCallExpression {
            target_symbol: helper_sym,
            arguments: pos_args,
            machine_arguments: Box::new([good_arg.clone()]),
            authored_machine_application: good_app,
            ..Default::default()
        };
        let unfolded = match program.unfold_machine(
            id,
            &scope,
            source_text::SourceSpan::default(),
            &[caller_v_expr],
            &pos_call,
            helper_sym,
        ) {
            Ok(unfolded) => unfolded,
            Err(err) => panic!(
                "value static parameter and lifetime-bearing record must unfold cleanly: {err:?}"
            ),
        };
        assert_eq!(unfolded.callee_slots.len(), 1);
        assert_eq!(unfolded.callee_slots[0].value_type, caller_view_ty);
        assert_eq!(unfolded.bound.len(), 1);
        assert_eq!(unfolded.bound[0].0, limit_param);

        // Negative twin 1: mistyped runtime value for `TypeParameterKind::Value` rejects as Violation.
        let bad_val_call = TableCallExpression {
            target_symbol: helper_sym,
            arguments: pos_args,
            machine_arguments: Box::new([bad_arg]),
            authored_machine_application: bad_val_app,
            ..Default::default()
        };
        let bad_val_err = program
            .unfold_machine(
                id,
                &scope,
                source_text::SourceSpan::default(),
                &[caller_v_expr],
                &bad_val_call,
                helper_sym,
            )
            .err()
            .expect("mistyped value static argument must reject");
        assert_eq!(bad_val_err.reason, RefusalReason::Violation);

        // Negative twin 2: different record type passed for `View<'a>` rejects.
        let bad_rec_call = TableCallExpression {
            target_symbol: helper_sym,
            arguments: bad_rec_args,
            machine_arguments: Box::new([good_arg]),
            authored_machine_application: good_app,
            ..Default::default()
        };
        assert!(
            program
                .unfold_machine(
                    id,
                    &scope,
                    source_text::SourceSpan::default(),
                    &[caller_other_expr],
                    &bad_rec_call,
                    helper_sym,
                )
                .is_err()
        );
    }

    #[test]
    fn bind_clause_local_classifies_type_mismatches_as_violation_and_unprojected_record_as_unsupported()
     {
        use crate::source_state::TypedTrees;
        use crate::source_state::expression::{ExpressionNode, TableNamePath};
        use crate::source_state::statement::TableLocalData;
        use crate::source_symbols::SymbolTableBuilder;
        use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralTypeId};
        use symbols::{SymbolKind, SymbolNameRef};
        use terminal_check_tables::RefusalReason::{Unsupported, Violation};

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let mut children = symbols
            .insert_children(
                root,
                [
                    (SymbolKind::State, SymbolNameRef::Static("owner")),
                    (SymbolKind::Parameter, SymbolNameRef::Static("p")),
                    (SymbolKind::Local, SymbolNameRef::Static("loc")),
                ],
            )
            .handles();
        let owner = children.next().unwrap();
        let param_p = children.next().unwrap();
        let local_sym = children.next().unwrap();

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let int_five = typed.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(5),
        ));
        let bool_true = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let mut p_members = arena::HandleSpan::empty();
        typed.expression_table.push_name_path_member(
            &mut p_members,
            crate::source_state::name::Identifier::generated("p"),
        );
        let p_name = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members: p_members,
                symbol: param_p,
                ..Default::default()
            }));

        let u32_ty = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        ));
        let pair_ty = ValueType::record(StructuralTypeId::new(1).unwrap());
        let other_ty = ValueType::record(StructuralTypeId::new(2).unwrap());

        let slots = [crate::read::Slot {
            symbol: param_p,
            value_type: pair_ty,
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        }];
        let scope = ClauseScope {
            slots: &slots,
            values: &[None],
            bound: &[],
            owner,
            result: ResultTerm::Absent("unused"),
            subject: None,
            formal_fields: true,
            logical: None,
        };
        let id = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        let mut bindings = Vec::new();

        // Positive twin 1: matching scalar local binds cleanly.
        let ok_scalar = TableLocalData {
            symbol: local_sym,
            initial_value: int_five,
            ..Default::default()
        };
        program
            .bind_clause_local(id, &scope, &ok_scalar, u32_ty, &mut bindings)
            .expect("matching scalar local must bind");
        assert_eq!(bindings.len(), 1);

        // Negative twin 1: scalar local with wrong initializer type rejects as Violation.
        let bad_scalar = TableLocalData {
            symbol: local_sym,
            initial_value: bool_true,
            ..Default::default()
        };
        let scalar_err = program
            .bind_clause_local(id, &scope, &bad_scalar, u32_ty, &mut bindings)
            .expect_err("mistyped scalar local must reject");
        assert_eq!(scalar_err.reason, Violation);

        // Positive twin 2: matching projected record local binds cleanly.
        let ok_record = TableLocalData {
            symbol: local_sym,
            initial_value: p_name,
            ..Default::default()
        };
        program
            .bind_clause_local(id, &scope, &ok_record, pair_ty, &mut bindings)
            .expect("matching projected record local must bind");

        // Negative twin 2: projected record local with wrong record type rejects as Violation.
        let rec_err = program
            .bind_clause_local(id, &scope, &ok_record, other_ty, &mut bindings)
            .expect_err("mistyped record local must reject");
        assert_eq!(rec_err.reason, Violation);

        // Unprojected record local initializer stays Unsupported.
        let unproj_record = TableLocalData {
            symbol: local_sym,
            initial_value: int_five,
            ..Default::default()
        };
        let unproj_err = program
            .bind_clause_local(id, &scope, &unproj_record, pair_ty, &mut bindings)
            .expect_err("unprojected record local must stay Unsupported");
        assert_eq!(unproj_err.reason, Unsupported);
    }
}
