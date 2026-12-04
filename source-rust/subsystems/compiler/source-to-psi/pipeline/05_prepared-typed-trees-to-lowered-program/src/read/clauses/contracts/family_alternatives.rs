use super::*;

/// Inspect only evaluated source bodies. Signature and type metadata may
/// describe other callable families without invoking their classifiers.
#[derive(Default)]
struct PartitionCalls {
    calls: Vec<(
        SymbolHandle,
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    )>,
}

impl Extend<SymbolHandle> for PartitionCalls {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, _: T) {}
}

impl crate::source_state::references::TypedReferences for PartitionCalls {
    fn derived_declaration_references(&self) -> bool {
        false
    }
    fn callable_signature_contents(
        &mut self,
        _: &crate::source_state::signature::StateSignature,
    ) -> bool {
        false
    }
    fn type_reference(&mut self, _: TypeReferenceHandle) -> bool {
        false
    }
    fn proof_fact(&mut self, _: arena::Handle<ProofFact>) -> bool {
        false
    }
    fn call_arguments(
        &mut self,
        _: &crate::source_state::TypedTrees,
        call: crate::source_state::references::StaticArgumentCall<'_>,
    ) -> bool {
        let direct = match call {
            crate::source_state::references::StaticArgumentCall::Expression(_, call) => {
                call.runtime_call.is_none()
                    && !call.static_machine_parameter.is_valid()
                    && call.static_requirement_dispatch.is_none()
            }
            crate::source_state::references::StaticArgumentCall::Statement(call) => {
                call.runtime_call.is_none()
                    && !call.static_machine_parameter.is_valid()
                    && call.static_requirement_dispatch.is_none()
            }
        };
        if direct {
            let target = match call {
                crate::source_state::references::StaticArgumentCall::Expression(_, call) => {
                    call.target_symbol
                }
                crate::source_state::references::StaticArgumentCall::Statement(call) => {
                    call.target_symbol
                }
            };
            if call.application().is_valid() {
                self.calls.push((target, call.application()));
            }
        }
        false
    }
}

impl Program<'_> {
    /// Complete alternatives for one type binder. A finite family names
    /// them in a requirement such as `requires T == u32 || T == u64`.
    /// generics.md, "Static type equality": "Checking
    /// the body once per listed alternative, each with `T` fixed to that
    /// type, satisfies this rule for a finite family; the list is closed".
    /// Other binders remain opaque under their own bounds. An open binder
    /// instead checks every closed type named by its static guards and one
    /// opaque remainder that excludes those types; this remains a linear
    /// partition rather than a Cartesian product of independent families.
    pub fn family_alternatives(
        &self,
        id: MachineId,
        symbol: SymbolHandle,
    ) -> Checked<Vec<crate::read::TypeAlternative>> {
        let unserved = |what| Err(refuse_at(id, Unserved::Machine(what)));
        let (machine, _) = self.declaration(id, symbol)?;
        let parameters = self.typed.machine_type_parameters(machine);
        if parameters.is_empty()
            || parameters.iter().any(|parameter| {
                !parameter.symbol.is_valid()
                    || !matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Type
                            | crate::source_state::data::TypeParameterKind::Const { .. }
                            | crate::source_state::data::TypeParameterKind::Value { .. }
                            | crate::source_state::data::TypeParameterKind::Machine { .. }
                    )
            })
        {
            return unserved("finite family needs an exact type-parameter roster");
        }
        let table = &self.typed.expression_table;
        let types = &self.typed.type_reference_table;
        let operand =
            |handle: ExpressionHandle| match handle.is_valid().then(|| table.expression(handle)) {
                Some(ExpressionNode::TypeExpression(reference))
                    if types.contains_type_reference(*reference) =>
                {
                    Some(*reference)
                }
                _ => None,
            };
        let alternative = |parameter: &crate::source_state::data::TypeParameter,
                           disjunct: ExpressionHandle| {
            self.listed_alternative(id, parameter.symbol, disjunct)
        };
        let mut found: Option<Vec<Vec<Option<TypeReferenceHandle>>>> = None;
        let contracts = crate::read::span(
            |span| self.typed.signature_contracts.span(span),
            machine.contracts,
            id,
            "contract span",
        )?;
        for contract in contracts {
            if contract.kind != crate::source_state::signature::SignatureContractKind::Requires {
                continue;
            }
            for fact in crate::read::span(
                |span| self.typed.proof_facts.span(span),
                contract.facts,
                id,
                "fact span",
            )? {
                let expression = self.fact(id, fact)?;
                let mut conjuncts = Vec::new();
                self.connective_parts(expression, BinaryOperator::And, &mut conjuncts);
                // A finite family remains complete when another input
                // requirement shares its clause. Every alternative still
                // reads that whole clause, including its runtime conditions.
                for expression in conjuncts {
                    let mut disjuncts = Vec::new();
                    self.connective_parts(expression, BinaryOperator::Or, &mut disjuncts);
                    let listed = parameters
                        .iter()
                        .enumerate()
                        .filter(|(_, parameter)| {
                            parameter.kind == crate::source_state::data::TypeParameterKind::Type
                        })
                        .find_map(|(position, parameter)| {
                            disjuncts
                                .iter()
                                .map(|disjunct| {
                                    disjunct
                                        .is_valid()
                                        .then(|| alternative(parameter, *disjunct))?
                                })
                                .collect::<Option<Vec<_>>>()
                                .map(|listed| (position, listed))
                        });
                    let Some((position, listed)) = listed else {
                        continue;
                    };
                    if found.is_some() {
                        return unserved("finite family listed by two clauses");
                    }
                    let mut alternatives: Vec<Vec<Option<TypeReferenceHandle>>> = Vec::new();
                    for reference in listed {
                        let identity = self.typed.normalized_type_identity(reference);
                        if !alternatives.iter().any(|known| {
                            known[position].is_some_and(|reference| {
                                self.typed.normalized_type_identity(reference) == identity
                            })
                        }) {
                            let mut arguments = vec![None; parameters.len()];
                            arguments[position] = Some(reference);
                            alternatives.push(arguments);
                        }
                    }
                    found = Some(alternatives);
                }
            }
        }
        match found {
            Some(alternatives) => Ok(alternatives
                .into_iter()
                .map(|arguments| crate::read::TypeAlternative {
                    arguments: arguments
                        .into_iter()
                        .map(|argument| match argument {
                            Some(reference) => crate::read::AlternativeArgument::Closed(reference),
                            None => crate::read::AlternativeArgument::Rigid,
                        })
                        .collect(),
                    remainder: None,
                })
                .collect()),
            None => {
                // Follow exact plain type forwarding as well as local guards.
                // The mapping names root binders, not spelling or the callee's
                // declaration ordinal. A closed argument has no root binder.
                let mut instances = vec![(
                    symbol,
                    (0..parameters.len()).map(Some).collect::<Vec<_>>(),
                    None::<usize>,
                )];
                let mut visited = arena::HandleKeyMap::<SymbolHandle, Vec<usize>>::default();
                visited.insert(symbol, vec![0]);
                let mut active = arena::HandleKeyMap::<SymbolHandle, usize>::default();
                let mut pending_instances = vec![(0, true)];
                let mut selected = None;
                let mut listed = Vec::new();
                while let Some((instance, entering)) = pending_instances.pop() {
                    let (owner, mapping, parent) = &instances[instance];
                    let owner = *owner;
                    if !entering {
                        active.remove(&owner);
                        continue;
                    }
                    if parent.is_some_and(|parent| {
                        parent >= instance || active.get(&instances[parent].0) != Some(&parent)
                    }) {
                        return unserved("static partition has an invalid introducing caller");
                    }
                    let mapping = mapping.clone();
                    active.insert(owner, instance);
                    pending_instances.push((instance, false));
                    let (current, state) = self.declaration(id, owner)?;
                    let current_parameters = self.typed.machine_type_parameters(current);
                    if current_parameters.len() != mapping.len() {
                        return unserved("static partition lost its forwarded binder roster");
                    }
                    let statements = self.typed.statement_table.statements(state.statement_nodes);
                    let mut pending = statements
                        .iter()
                        .filter_map(|statement| {
                            let crate::source_state::statement::StatementNode::Transition(
                                transition,
                            ) = statement
                            else {
                                return None;
                            };
                            match transition.guard {
                                crate::source_state::statement::TransitionGuardNode::When(
                                    guard,
                                ) => Some(guard),
                                _ => None,
                            }
                        })
                        .collect::<Vec<_>>();
                    while let Some(expression) = pending.pop() {
                        match table.expression(expression) {
                            ExpressionNode::Unary(unary)
                                if unary.operator == UnaryOperator::LogicalNot =>
                            {
                                pending.push(unary.operand)
                            }
                            ExpressionNode::Binary(binary)
                                if matches!(
                                    binary.operator,
                                    BinaryOperator::And | BinaryOperator::Or
                                ) =>
                            {
                                pending.push(binary.left);
                                pending.push(binary.right);
                            }
                            ExpressionNode::Binary(binary)
                                if binary.operator == BinaryOperator::Equal
                                    && operand(binary.left).is_some()
                                    && operand(binary.right).is_some() =>
                            {
                                let Some((position, reference)) = current_parameters
                                    .iter()
                                    .enumerate()
                                    .find_map(|(position, parameter)| {
                                        alternative(parameter, expression)
                                            .map(|reference| (position, reference))
                                    })
                                else {
                                    return unserved(
                                        "static partition needs a binder and a closed type",
                                    );
                                };
                                let Some(position) = mapping[position] else {
                                    continue;
                                };
                                if selected.is_some_and(|selected| selected != position) {
                                    return unserved(
                                        "static partition over independent type binders",
                                    );
                                }
                                selected = Some(position);
                                let identity = self.typed.normalized_type_identity(reference);
                                if !listed.iter().any(|known| {
                                    self.typed.normalized_type_identity(*known) == identity
                                }) {
                                    listed.push(reference);
                                }
                            }
                            _ => {}
                        }
                    }
                    // A formal's default domain is a guard too: matching a
                    // case of `Value<T>` recovers the equation its `requires`
                    // pairs with that case, so the closed types those
                    // equations name partition `T` as a `transition T == X`
                    // guard does (generics.md, "Static type equality": "a
                    // case match combines its established predicates with
                    // the selected case to recover the equation").
                    for (position, reference) in
                        self.default_domain_guards(id, state, current_parameters)?
                    {
                        let Some(position) = mapping[position] else {
                            continue;
                        };
                        if selected.is_some_and(|selected| selected != position) {
                            return unserved("static partition over independent type binders");
                        }
                        selected = Some(position);
                        let identity = self.typed.normalized_type_identity(reference);
                        if !listed
                            .iter()
                            .any(|known| self.typed.normalized_type_identity(*known) == identity)
                        {
                            listed.push(reference);
                        }
                    }
                    let mut calls = PartitionCalls::default();
                    crate::source_state::references::visit_machine(self.typed, &mut calls, current);
                    for (target, application) in calls.calls {
                        let Some(callee) = self.entered_machine(target) else {
                            continue;
                        };
                        if !application.is_valid() {
                            continue;
                        }
                        let (declaration, _) = self.declaration(id, callee)?;
                        let parameters = self.typed.machine_type_parameters(declaration);
                        if parameters.is_empty()
                            || parameters.iter().any(|parameter| {
                                parameter.kind != crate::source_state::data::TypeParameterKind::Type
                            })
                        {
                            continue;
                        }
                        let prepared =
                            self.application_bindings(id, owner, callee, application, &[])?;
                        if prepared.inherited {
                            continue;
                        }
                        let arguments = prepared.parameters.iter().map(|parameter| {
                            let binding = prepared.bindings.get(&parameter.symbol).ok_or_else(|| {
                                refuse_at(id, Unserved::Call("static partition lost a declared binder"))
                            })?;
                            let crate::source_state::static_applications::StaticMachineBindingValue::Type(reference) = binding.value else {
                                return Err(refuse_at(id, Unserved::Call("static partition type has another argument kind")));
                            };
                            if !types.contains_type_reference(reference) {
                                return Err(refuse_at(id, Unserved::Call("static partition has a stale type argument")));
                            }
                            Ok(reference)
                        }).collect::<Checked<Vec<_>>>()?;
                        let mut forwarded = Vec::with_capacity(arguments.len());
                        for argument in arguments {
                            if let crate::source_state::types::TypeReferenceNode::Named {
                                symbol,
                                ..
                            } = types.type_reference(argument)
                                && let Some(position) = current_parameters
                                    .iter()
                                    .position(|parameter| parameter.symbol == *symbol)
                            {
                                forwarded.push(mapping[position]);
                                continue;
                            }
                            let inputs = crate::source_state::references::type_reference_inputs(
                                self.typed, argument,
                            );
                            if inputs.symbols.iter().any(|symbol| {
                                current_parameters
                                    .iter()
                                    .any(|parameter| parameter.symbol == *symbol)
                            }) {
                                return unserved(
                                    "static partition cannot invert a constructed type argument",
                                );
                            }
                            // Use the same closed-carrier admission as guard
                            // alternatives; no physical layout stands for a type.
                            if self.scalar_type(id, argument).is_err() {
                                let Some(data) = self.typed.closed_data_definition(argument) else {
                                    return unserved(
                                        "static partition forwards neither a binder nor a closed type",
                                    );
                                };
                                crate::read::source_records::source_application(
                                    self.typed, data, argument, id,
                                )?;
                            }
                            forwarded.push(None);
                        }
                        if forwarded.iter().all(Option::is_none) {
                            continue;
                        }
                        if visited.get(&callee).is_some_and(|known| {
                            known
                                .iter()
                                .any(|instance| instances[*instance].1 == forwarded)
                        }) {
                            continue;
                        }
                        // Keep the body's existing expansion boundary: exact
                        // recurrence reuses its tuple; a new mapping cannot
                        // re-enter a template on its introducing ancestry.
                        // The scoped index makes this check independent of
                        // the number of unrelated declarations already seen.
                        if active.contains_key(&callee) {
                            return unserved(
                                "recursive static partition forwarding changes its arguments",
                            );
                        }
                        let next = instances.len();
                        instances.push((callee, forwarded, Some(instance)));
                        visited.entry(callee).or_default().push(next);
                        pending_instances.push((next, true));
                    }
                }
                let Some(position) = selected else {
                    if let Some(carrier_alternatives) =
                        self.carrier_family_alternatives(id, machine, parameters)?
                    {
                        return Ok(carrier_alternatives);
                    }
                    return unserved("type parameter that has no complete static partition");
                };
                let mut alternatives = listed
                    .iter()
                    .map(|reference| {
                        let mut arguments =
                            vec![crate::read::AlternativeArgument::Rigid; parameters.len()];
                        arguments[position] = crate::read::AlternativeArgument::Closed(*reference);
                        crate::read::TypeAlternative {
                            arguments,
                            remainder: None,
                        }
                    })
                    .collect::<Vec<_>>();
                alternatives.push(crate::read::TypeAlternative {
                    arguments: vec![crate::read::AlternativeArgument::Rigid; parameters.len()],
                    remainder: Some((position, listed)),
                });
                Ok(alternatives)
            }
        }
    }

    /// One alternative per disjunct `T == X`, either way round, with `T`
    /// the binder `binder` and `X` a closed scalar or record type. Keep its
    /// source reference here; a record identity belongs to the reader that
    /// materializes it.
    fn listed_alternative(
        &self,
        id: MachineId,
        binder: SymbolHandle,
        disjunct: ExpressionHandle,
    ) -> Option<TypeReferenceHandle> {
        let table = &self.typed.expression_table;
        let types = &self.typed.type_reference_table;
        let operand =
            |handle: ExpressionHandle| match handle.is_valid().then(|| table.expression(handle)) {
                Some(ExpressionNode::TypeExpression(reference))
                    if types.contains_type_reference(*reference) =>
                {
                    Some(*reference)
                }
                _ => None,
            };
        let ExpressionNode::Binary(binary) = table.expression(disjunct) else {
            return None;
        };
        if binary.operator != BinaryOperator::Equal {
            return None;
        }
        let (left, right) = (operand(binary.left)?, operand(binary.right)?);
        let names_binder = |reference| matches!(types.type_reference(reference), crate::source_state::types::TypeReferenceNode::Named {symbol, ..} if *symbol == binder);
        let other = match (names_binder(left), names_binder(right)) {
            (true, false) => right,
            (false, true) => left,
            _ => return None,
        };
        if self.scalar_type(id, other).is_ok() {
            return Some(other);
        }
        let data = self.typed.closed_data_definition(other)?;
        crate::read::source_records::source_application(self.typed, data, other, id).ok()?;
        Some(other)
    }

    /// The closed types that the default domains of `state`'s formals equate
    /// with one of `parameters`: for `v: Value<T>` with
    /// `data Value<U> requires (self in Integer && U == i32) || ...`, the
    /// pair (position of `T`, `i32`). Only a formal whose type argument is
    /// the bare binder contributes; a constructed argument names no binder
    /// to partition.
    fn default_domain_guards(
        &self,
        id: MachineId,
        state: &crate::source_state::state::State,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    ) -> Checked<Vec<(usize, TypeReferenceHandle)>> {
        use crate::source_state::types::{TypeConstraintNode, TypeReferenceNode};
        let types = &self.typed.type_reference_table;
        let table = &self.typed.expression_table;
        let mut guards = Vec::new();
        let formals = crate::read::span(
            |span| self.typed.state_parameters.span(span),
            state.parameters,
            id,
            "entry parameter span",
        )?;
        let mut pending = formals
            .iter()
            .map(|formal| formal.type_reference)
            .collect::<Vec<_>>();
        while let Some(reference) = pending.pop() {
            if !types.contains_type_reference(reference) {
                continue;
            }
            // Each applied declaration: its binders, the arguments this
            // formal applies them at, and the facts of its predicate.
            let mut applied = Vec::new();
            match types.type_reference(reference) {
                TypeReferenceNode::Reference { referee, .. } => pending.push(*referee),
                TypeReferenceNode::Generic {
                    base_symbol,
                    arguments,
                    ..
                } => {
                    if let Some(data) = self.typed.unique_data_definition_by_symbol(*base_symbol) {
                        applied.push((
                            self.typed.data_type_parameters(data),
                            types.type_reference_handles(*arguments).to_vec(),
                            data.requires_facts,
                        ));
                    }
                }
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    pending.push(*base_type);
                    for constraint in types.constraints(*constraints) {
                        let TypeConstraintNode::Domain(constraint) = constraint else {
                            continue;
                        };
                        let Some(domain) = self.typed.domain_definition(constraint.symbol) else {
                            continue;
                        };
                        applied.push((
                            self.typed.domain_type_parameters(domain),
                            constraint.arguments.clone(),
                            domain.facts,
                        ));
                    }
                }
                _ => {}
            }
            for (binders, arguments, facts) in applied {
                for (binder, argument) in binders.iter().zip(arguments) {
                    if binder.kind != crate::source_state::data::TypeParameterKind::Type
                        || !types.contains_type_reference(argument)
                    {
                        continue;
                    }
                    let TypeReferenceNode::Named { symbol, .. } = types.type_reference(argument)
                    else {
                        continue;
                    };
                    let Some(position) = parameters
                        .iter()
                        .position(|parameter| parameter.symbol == *symbol)
                    else {
                        continue;
                    };
                    let mut expressions = Vec::new();
                    for fact in crate::read::span(
                        |span| self.typed.proof_facts.span(span),
                        facts,
                        id,
                        "fact span",
                    )? {
                        if let ProofFact::Expression(expression) = fact {
                            expressions.push(*expression);
                        }
                    }
                    while let Some(expression) = expressions.pop() {
                        match table.expression(expression) {
                            ExpressionNode::Unary(unary)
                                if unary.operator == UnaryOperator::LogicalNot =>
                            {
                                expressions.push(unary.operand)
                            }
                            ExpressionNode::Binary(binary)
                                if matches!(
                                    binary.operator,
                                    BinaryOperator::And | BinaryOperator::Or
                                ) =>
                            {
                                expressions.push(binary.left);
                                expressions.push(binary.right);
                            }
                            _ => {
                                if let Some(closed) =
                                    self.listed_alternative(id, binder.symbol, expression)
                                {
                                    guards.push((position, closed));
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(guards)
    }

    /// Partition a generic machine across the five disjoint integer carrier
    /// families (`i<N>`, `u<N>`, `i`, `u`, non-integer) when its contract or
    /// body classifies a type parameter through `integer::carrier::<T>()`.
    pub(super) fn carrier_family_alternatives(
        &self,
        id: MachineId,
        machine: &crate::source_state::machine::Machine,
        parameters: arena::RootRows<'_, crate::source_state::data::TypeParameter>,
    ) -> Checked<Option<Vec<crate::read::TypeAlternative>>> {
        let mut requires_exprs = Vec::new();
        let mut all_exprs = Vec::new();
        let contracts = crate::read::span(
            |span| self.typed.signature_contracts.span(span),
            machine.contracts,
            id,
            "contract span",
        )?;
        for contract in contracts {
            for fact in crate::read::span(
                |span| self.typed.proof_facts.span(span),
                contract.facts,
                id,
                "fact span",
            )? {
                if let ProofFact::Expression(expression) = fact {
                    all_exprs.push(*expression);
                    if contract.kind
                        == crate::source_state::signature::SignatureContractKind::Requires
                    {
                        requires_exprs.push(*expression);
                    }
                }
            }
        }
        for state in self.typed.machine_states(machine) {
            for statement in self.typed.statement_table.statements(state.statement_nodes) {
                self.collect_statement_expressions(statement, &mut all_exprs);
            }
        }
        const MAX_CARRIER_ALTERNATIVES: usize = 64;
        let classified: Vec<(usize, SymbolHandle)> = parameters
            .iter()
            .enumerate()
            .filter_map(|(position, parameter)| {
                (parameter.kind == crate::source_state::data::TypeParameterKind::Type
                    && self.expressions_read_carrier(parameter.symbol, &all_exprs))
                .then_some((position, parameter.symbol))
            })
            .collect();
        if classified.is_empty() {
            return Ok(None);
        }
        let mut combinations: Vec<
            Vec<(usize, SymbolHandle, crate::read::carriers::CarrierFamily)>,
        > = vec![Vec::new()];
        for (position, symbol) in classified {
            let admitted = self.admitted_carrier_families(symbol, &requires_exprs);
            if admitted.is_empty() {
                return Err(refuse_at(
                    id,
                    Unserved::Contract("integer carrier premises that contradict each other"),
                ));
            }
            let mut next = Vec::with_capacity(
                combinations
                    .len()
                    .saturating_mul(admitted.len())
                    .min(MAX_CARRIER_ALTERNATIVES),
            );
            for existing in &combinations {
                for &family in &admitted {
                    if next.len() >= MAX_CARRIER_ALTERNATIVES {
                        return Err(refuse_at(
                            id,
                            Unserved::Contract(
                                "integer carrier partition exceeds the static alternative limit",
                            ),
                        ));
                    }
                    let mut entry = existing.clone();
                    entry.push((position, symbol, family));
                    next.push(entry);
                }
            }
            combinations = next;
        }
        if combinations.first().is_some_and(|combo| combo.len() > 1) {
            use crate::read::carriers::{Bound, Scope};
            use crate::read::types::{Reading, TypeTruth};
            combinations.retain(|combo| {
                let bindings: Vec<_> = combo
                    .iter()
                    .map(|&(_, symbol, family)| (symbol, Bound::Facts(family.facts())))
                    .collect();
                let scope = Scope::Callee(&bindings);
                !requires_exprs.iter().any(|&clause| {
                    self.type_truth(scope, clause, Reading::Clause) == Some(TypeTruth::Known(false))
                })
            });
            if combinations.is_empty() {
                return Err(refuse_at(
                    id,
                    Unserved::Contract("integer carrier premises that contradict each other"),
                ));
            }
        }
        Ok(Some(
            combinations
                .into_iter()
                .map(|combo| {
                    let mut arguments =
                        vec![crate::read::AlternativeArgument::Rigid; parameters.len()];
                    for (position, _, family) in combo {
                        arguments[position] =
                            crate::read::AlternativeArgument::CarrierFamily(family);
                    }
                    crate::read::TypeAlternative {
                        arguments,
                        remainder: None,
                    }
                })
                .collect(),
        ))
    }
}
