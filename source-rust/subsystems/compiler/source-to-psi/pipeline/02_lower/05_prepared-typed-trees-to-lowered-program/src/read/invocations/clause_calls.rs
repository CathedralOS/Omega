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
    pub(in crate::read) requires: Vec<crate::source_state::expression::ExpressionHandle>,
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
            ValueType::Rigid(_) => ResultTerm::Absent("result of a rigid type"),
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
        if let Some(unfolding) = self.unfolding_calls.last_mut().filter(|frame| {
            // Contracts name their machine, while its body names its entry state.
            frame.machine == owner
                || self
                    .typed
                    .machine_by_symbol(frame.machine)
                    .and_then(|machine| self.typed.machine_states(machine).first())
                    .is_some_and(|entry| entry.symbol == owner)
        }) {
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
                && matches!(
                    value_type,
                    ValueType::Scalar(_, Qualification::NONE)
                        | ValueType::Record(_, Qualification::NONE, _)
                )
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
                ValueType::Record(_, qualification, regions)
                    if qualification == Qualification::NONE
                        && regions == crate::body::Regions::NONE =>
                {
                    let Some((actual_root, actual_path, actual_type)) =
                        self.projected(id, scope, argument)?
                    else {
                        return unserved(
                            "record argument in a clause call must name a formal or domain subject",
                        );
                    };
                    if actual_type != value_type {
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
                    && let crate::source_state::expression::ExpressionNode::Name(path) =
                        typed.expression_table.expression(member.value)
                    && typed.expression_table.name_path_members(path.members).len() == 1
                    && let Some((_, qualification)) = qualifications
                        .iter()
                        .find(|(position, _)| bound[*position].0 == path.symbol)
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
            if slot.borrowed.is_none() || slot.erased || !same_type {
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
        // Explicit shared borrow `@target` of a structural subject (`@self`,
        // `@formal`, `@self.field`) matching a shared borrowed parameter.
        // A field that stores a shared reference (`source.value` of type
        // `@'value Pair`) lends its referent, as the reference itself does.
        if let ExpressionNode::Member(_) = typed.expression_table.expression(argument)
            && let Some((root, mut path, stored)) =
                self.read_projection(id, scope, argument, None)?
            && let ValueType::Record(row, _, regions) = stored
            && matches!(
                self.data_type(id, row)?.shape,
                StorageShape::Reference {
                    access: terminal_psi::StructuralAccess::SharedBorrow,
                    ..
                }
            )
        {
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
                return Err(crate::reject(
                    id,
                    crate::SourceOrigin::of(typed.expression_table.source_span(argument)),
                    "operand of a synthesized comparison differs from its parameter type",
                ));
            }
            callee_slots.push(crate::read::Slot {
                symbol: parameter.symbol,
                ..slot.clone()
            });
            actual_places.push((
                crate::read::contracts::formal_place(id, scope.slots, slot_index)?,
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
            let TypeParameterKind::Const { type_reference } = parameter.kind else {
                return Err(unavailable(
                    "a clause helper requires a type or scalar static parameter",
                ));
            };
            let binding = applied
                .bindings
                .get(&parameter.symbol)
                .ok_or_else(|| foreign("a clause helper lost a static binding"))?;
            let StaticMachineBindingValue::Const(reference) = binding.value else {
                return Err(foreign("a clause helper expected a static scalar argument"));
            };
            let scalar = self.scalar_type(id, type_reference)?;
            let operand = typed
                .static_operand_from_type_reference(reference)
                .map_err(foreign)?;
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
                        crate::read::rejections::Destination::Parameter,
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
        let unserved = |what| Err(refuse_at(id, Unserved::Contract(what)));
        if call.receiver.is_valid()
            || call.runtime_call.is_some()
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
            if supplied.scalar() != Some(scalar) {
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

    /// Interpret a total Boolean dispatch under the clause's actual arguments.
    /// The executable machine still owes its ordinary body, progress, coverage,
    /// and operation-selection checks. Only immutable scalar bindings are read.
    pub(in crate::read) fn dispatch_proposition(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        machine: SymbolHandle,
    ) -> Checked<semantic_vocabulary::Proposition> {
        use crate::source_state::expression::ExpressionNode;
        use crate::source_state::statement::{StatementNode, TransitionExit, TransitionTargetNode};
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
        let [
            locals @ ..,
            StatementNode::Transition(first),
            StatementNode::Transition(second),
        ] = statements
        else {
            return Err(unsupported(
                "predicate body is not an exhaustive Boolean dispatch",
            ));
        };
        let pattern = |arm: &crate::source_state::statement::TableTransition| {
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
            {
                return None;
            }
            if p.pattern.head.is_valid()
                || !p.pattern.condition.is_valid()
                || p.pattern.application_type.is_valid()
            {
                return None;
            }
            let ExpressionNode::Binary(binary) =
                typed.expression_table.expression(p.pattern.condition)
            else {
                return None;
            };
            let crate::source_state::statement::TransitionGuardNode::When(guard) = arm.guard else {
                return None;
            };
            if binary.operator != crate::source_state::expression::BinaryOperator::Equal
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
        };
        let (subject, positive) =
            pattern(first).ok_or_else(|| unsupported("non-Boolean predicate dispatch arm"))?;
        let (other, negative) =
            pattern(second).ok_or_else(|| unsupported("non-Boolean predicate dispatch arm"))?;
        if positive == negative
            || !typed
                .expression_table
                .expressions_structurally_equal(subject, other)
        {
            return Err(unsupported(
                "predicate dispatch arms do not cover one Boolean subject",
            ));
        }
        let boolean = self
            .operator_operand_reference(ValueType::plain(semantic_vocabulary::ScalarType::Boolean));
        for arm in [first, second] {
            let [pattern] = typed.statement_table.transition_patterns(arm.patterns) else {
                unreachable!("checked above")
            };
            let crate::source_state::statement::TransitionGuardNode::When(guard) = arm.guard else {
                unreachable!("checked above")
            };
            self.complete_contract_operator(id, scope, guard, [boolean; 2])?;
            self.complete_contract_operator(id, scope, pattern.pattern.condition, [boolean; 2])?;
        }
        let mut bindings = scope.bound.to_vec();
        let mut subject = subject;
        for statement in locals {
            let StatementNode::LocalData(local) = statement else {
                return Err(unsupported("effect in predicate dispatch"));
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
            if local.role == language_core::LocalBindingRole::DispatchSubject
                && matches!(typed.expression_table.expression(subject), ExpressionNode::Name(path) if path.symbol == local.symbol)
            {
                subject = local.initial_value;
                continue;
            }
            let expected = self.value_type(id, local.type_reference)?;
            let local_scope = ClauseScope {
                bound: &bindings,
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
                    crate::SourceOrigin::of(
                        typed.expression_table.source_span(local.initial_value),
                    ),
                    "predicate local differs from its declared scalar type",
                ));
            }
            if ty.qualification() != Qualification::NONE {
                return Err(unsupported(
                    "predicate local carries a domain or arithmetic policy",
                ));
            }
            self.retain_term_formation(id, [value.clone()])?;
            bindings.push((local.symbol, value));
            self.unfolding_calls
                .last_mut()
                .expect("dispatch unfolds its owner")
                .used
                .push(false);
        }
        let local_scope = ClauseScope {
            bound: &bindings,
            ..*scope
        };
        let condition = self.clause(id, &local_scope, subject)?;
        let decided = proof_admission::closed_guard(&condition, &mut Default::default())
            .map_err(|_| unsupported("closed predicate guard exceeded the evaluation budget"))?;
        let negation = |condition: Proposition| Proposition::Implication {
            premise: Box::new(condition),
            conclusion: Box::new(Proposition::Falsehood),
        };
        let mut alternatives = Vec::new();
        for (arm, selected) in [(first, positive), (second, negative)] {
            if decided.is_some_and(|value| value != selected) {
                continue;
            }
            let premise = if selected {
                condition.clone()
            } else {
                negation(condition.clone())
            };
            self.enclosing_requires.push(premise.clone());
            self.unfolding_calls
                .last_mut()
                .expect("dispatch unfolds its owner")
                .reading_dispatch = true;
            let result = match typed.statement_table.transition_target(arm.target) {
                TransitionTargetNode::Value(expr) => self.clause(id, &local_scope, *expr)?,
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
                    let unfolded = self.unfold(id, &local_scope, *source_span, args, &call)?;
                    self.within_clause_call(
                        id,
                        *source_span,
                        unfolded,
                        true,
                        |program, callee, body, result, places| {
                            let value = program.predicate_body(id, callee, body, result)?;
                            Self::rebind_clause_proposition(id, &value, places)
                                .map(|value| (value, false))
                        },
                    )?
                }
                _ => {
                    return Err(unsupported(
                        "predicate dispatch target has no value denotation",
                    ));
                }
            };
            self.unfolding_calls
                .last_mut()
                .expect("dispatch unfolds its owner")
                .reading_dispatch = false;
            self.enclosing_requires.pop();
            if decided.is_some() {
                return Ok(result);
            }
            match result {
                Proposition::Truth => alternatives.push(premise),
                Proposition::Falsehood => (),
                _ => alternatives.push(crate::canonical::conjunction(vec![premise, result], id)?),
            }
        }
        crate::canonical::disjunction(alternatives, id)
    }

    /// Inspect a value-returning machine whose body is an exhaustive two-arm
    /// Boolean transition. When the branch condition decides to a closed
    /// Boolean under the caller's actual arguments, return the taken arm's
    /// value expression and its branch premise.
    pub(in crate::read) fn closed_value_dispatch(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        machine: SymbolHandle,
    ) -> Checked<
        Option<(
            crate::source_state::expression::ExpressionHandle,
            semantic_vocabulary::Proposition,
        )>,
    > {
        Ok(match self.value_dispatch_arms(id, scope, machine, true)? {
            Some(mut arms) if arms.len() == 1 => arms.pop(),
            _ => None,
        })
    }

    /// The arms of a value-returning machine whose body is an exhaustive
    /// two-arm Boolean transition: each arm's value expression with its
    /// branch premise. An arm the caller's actual arguments decide against
    /// is left out. With `closed_only`, an undecided condition has no arms.
    pub(in crate::read) fn value_dispatch_arms(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        machine: SymbolHandle,
        closed_only: bool,
    ) -> Checked<
        Option<
            Vec<(
                crate::source_state::expression::ExpressionHandle,
                semantic_vocabulary::Proposition,
            )>,
        >,
    > {
        use crate::source_state::expression::ExpressionNode;
        use crate::source_state::statement::{StatementNode, TransitionExit, TransitionTargetNode};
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
            return Ok(None);
        }
        let statements = typed.statement_table.statements(state.statement_nodes);
        let [
            locals @ ..,
            StatementNode::Transition(first),
            StatementNode::Transition(second),
        ] = statements
        else {
            return Ok(None);
        };
        let pattern = |arm: &crate::source_state::statement::TableTransition| {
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
            let ExpressionNode::Binary(binary) =
                typed.expression_table.expression(p.pattern.condition)
            else {
                return None;
            };
            let crate::source_state::statement::TransitionGuardNode::When(guard) = arm.guard else {
                return None;
            };
            if binary.operator != crate::source_state::expression::BinaryOperator::Equal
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
        };
        let (Some((subject, positive)), Some((other, negative))) =
            (pattern(first), pattern(second))
        else {
            return Ok(None);
        };
        if positive == negative
            || !typed
                .expression_table
                .expressions_structurally_equal(subject, other)
        {
            return Ok(None);
        }
        let boolean = self
            .operator_operand_reference(ValueType::plain(semantic_vocabulary::ScalarType::Boolean));
        for arm in [first, second] {
            let [pattern] = typed.statement_table.transition_patterns(arm.patterns) else {
                unreachable!("checked above")
            };
            let crate::source_state::statement::TransitionGuardNode::When(guard) = arm.guard else {
                unreachable!("checked above")
            };
            self.complete_contract_operator(id, scope, guard, [boolean; 2])?;
            self.complete_contract_operator(id, scope, pattern.pattern.condition, [boolean; 2])?;
        }
        let mut subject = subject;
        for statement in locals {
            let StatementNode::LocalData(local) = statement else {
                return Ok(None);
            };
            if local.is_mutable
                || !local.role.has_ordinary_initializer()
                || !local.initial_value.is_valid()
            {
                return Ok(None);
            }
            let expected_local = self.value_type(id, local.type_reference)?;
            if matches!(
                typed.expression_table.expression(subject),
                ExpressionNode::Name(name) if name.symbol == local.symbol
            ) && expected_local == ValueType::plain(semantic_vocabulary::ScalarType::Boolean)
            {
                subject = local.initial_value;
                continue;
            }
            return Ok(None);
        }
        let condition = self.clause(id, scope, subject)?;
        let decided = proof_admission::closed_guard(&condition, &mut Default::default())
            .map_err(|_| unsupported("closed value guard exceeded the evaluation budget"))?;
        if closed_only && decided.is_none() {
            return Ok(None);
        }
        let mut arms = Vec::with_capacity(2);
        for (arm, selected) in [(first, positive), (second, negative)] {
            if decided.is_some_and(|taken| taken != selected) {
                continue;
            }
            let premise = if selected {
                condition.clone()
            } else {
                Proposition::Implication {
                    premise: Box::new(condition.clone()),
                    conclusion: Box::new(Proposition::Falsehood),
                }
            };
            let TransitionTargetNode::Value(expr) =
                typed.statement_table.transition_target(arm.target)
            else {
                return Ok(None);
            };
            arms.push((*expr, premise));
        }
        Ok(Some(arms))
    }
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
}
