#![deny(clippy::wildcard_enum_match_arm)]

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
        if parameters
            .iter()
            .any(|parameter| !parameter.symbol.is_valid())
        {
            return Err(foreign_identity(
                id,
                "finite family type parameter lost its symbol",
            ));
        }
        if parameters.is_empty()
            || parameters.iter().any(|parameter| {
                !matches!(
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
        let operand = |handle: ExpressionHandle| {
            if handle.is_valid()
                && let ExpressionNode::TypeExpression(reference) = table.expression(handle)
                && types.contains_type_reference(*reference)
            {
                Some(*reference)
            } else {
                None
            }
        };
        // One alternative per disjunct containing `T == X` (either alone or as
        // a conjunct of a case-constrained branch such as `(self in C) && T == X`),
        // with `X` a closed scalar or record type. Keep its source reference
        // here; a record identity belongs to the reader that materializes it.
        let alternative_for_symbol = |binder_symbol: SymbolHandle,
                                      equation: ExpressionHandle|
         -> Option<TypeReferenceHandle> {
            let ExpressionNode::Binary(binary) = table.expression(equation) else {
                return None;
            };
            if binary.operator != BinaryOperator::Equal {
                return None;
            }
            let (left, right) = (operand(binary.left)?, operand(binary.right)?);
            let binder = |reference| {
                matches!(
                    types.type_reference(reference),
                    crate::source_state::types::TypeReferenceNode::Named { symbol, .. }
                        if *symbol == binder_symbol
                )
            };
            let other = match (binder(left), binder(right)) {
                (true, false) => right,
                (false, true) => left,
                (true, true) | (false, false) => return None,
            };
            if self.scalar_type(id, other).is_ok() {
                return Some(other);
            }
            // A constructor can depend on another binder, as in T == u<W>.
            // Its arguments are formed in the selected alternative's own scope.
            if let crate::source_state::types::TypeReferenceNode::Generic { base_symbol, .. } =
                types.type_reference(other)
                && (self.typed.symbols.integer_family(*base_symbol).is_some()
                    || self.typed.data_application_definition(other).is_some())
            {
                return Some(other);
            }
            let data = self.typed.closed_data_definition(other)?;
            crate::read::source_records::source_application(self.typed, data, other, id).ok()?;
            Some(other)
        };
        let alternative = |parameter: &crate::source_state::data::TypeParameter,
                           equation: ExpressionHandle|
         -> Option<TypeReferenceHandle> {
            alternative_for_symbol(parameter.symbol, equation)
        };
        let declared_equation_binders: Vec<SymbolHandle> = self
            .typed
            .declared_type_equations
            .span_or_empty(machine.declared_type_equations)
            .iter()
            .filter_map(|equation| {
                self.typed
                    .contains_type_reference(equation.parameter)
                    .then(|| types.type_reference(equation.parameter).as_named_symbol())
                    .flatten()
            })
            .collect();
        enum DisjunctTuple {
            Unconstrained,
            Contradictory,
            Tuple(Vec<Option<TypeReferenceHandle>>),
        }
        let disjunct_tuple = |disjunct: ExpressionHandle,
                              binders: &[(SymbolHandle, usize)],
                              skip_declared_equations: bool,
                              guarded_types: &mut Vec<(usize, TypeReferenceHandle)>|
         -> DisjunctTuple {
            if !disjunct.is_valid() {
                return DisjunctTuple::Unconstrained;
            }
            let mut conjuncts = Vec::new();
            self.connective_parts(disjunct, BinaryOperator::And, &mut conjuncts);
            let mut row = vec![None; parameters.len()];
            let mut fixed_any = false;
            for conjunct in conjuncts {
                for &(binder_symbol, position) in binders {
                    // A structural definition in `declared_type_equations` (such
                    // as `Kind == FixedVec<Element, N>`) is already bound in
                    // every check form by `assume_type_equations`; do not let it
                    // compete with another binder's finite family partition.
                    if skip_declared_equations
                        && declared_equation_binders.contains(&parameters[position].symbol)
                    {
                        continue;
                    }
                    let Some(reference) = alternative_for_symbol(binder_symbol, conjunct) else {
                        continue;
                    };
                    guarded_types.push((position, reference));
                    let identity = self.typed.normalized_type_identity(reference);
                    if let Some(existing) = row[position] {
                        if self.typed.normalized_type_identity(existing) != identity {
                            return DisjunctTuple::Contradictory;
                        }
                    } else {
                        row[position] = Some(reference);
                        fixed_any = true;
                    }
                    break;
                }
            }
            if fixed_any {
                DisjunctTuple::Tuple(row)
            } else {
                DisjunctTuple::Unconstrained
            }
        };
        let same_row =
            |left: &[Option<TypeReferenceHandle>], right: &[Option<TypeReferenceHandle>]| -> bool {
                left.iter().zip(right.iter()).all(|(a, b)| match (a, b) {
                    (Some(a), Some(b)) => {
                        self.typed.normalized_type_identity(*a)
                            == self.typed.normalized_type_identity(*b)
                    }
                    (None, None) => true,
                    (Some(_), None) | (None, Some(_)) => false,
                })
            };
        let merge_rows = |left: &[Option<TypeReferenceHandle>],
                          right: &[Option<TypeReferenceHandle>]|
         -> Option<Vec<Option<TypeReferenceHandle>>> {
            let mut combined = Vec::with_capacity(left.len());
            for (a, b) in left.iter().zip(right.iter()) {
                match (*a, *b) {
                    (Some(a), Some(b)) => {
                        if self.typed.normalized_type_identity(a)
                            != self.typed.normalized_type_identity(b)
                        {
                            return None;
                        }
                        combined.push(Some(a));
                    }
                    (Some(a), None) => combined.push(Some(a)),
                    (None, Some(b)) => combined.push(Some(b)),
                    (None, None) => combined.push(None),
                }
            }
            Some(combined)
        };
        type FoundPartition = Option<Vec<Vec<Option<TypeReferenceHandle>>>>;
        let mut found: FoundPartition = None;
        let record_partition = |found: &mut FoundPartition,
                                listed: Vec<Vec<Option<TypeReferenceHandle>>>|
         -> Checked<()> {
            let duplicate_family = || {
                Err(refuse_at(
                    id,
                    Unserved::Machine("finite family listed by two clauses"),
                ))
            };
            let mut unique: Vec<Vec<Option<TypeReferenceHandle>>> = Vec::new();
            for row in listed {
                if !unique.iter().any(|known| same_row(known, &row)) {
                    unique.push(row);
                }
            }
            if unique.is_empty() {
                return duplicate_family();
            }
            if let Some(existing) = found {
                // Allow joining a singleton equality (`len == 1`) with any
                // family, or intersecting two multi-way clauses that constrain
                // overlapping binders without expanding into a Cartesian product.
                let multi_way_join = existing.len() > 1 && unique.len() > 1;
                if multi_way_join {
                    let shares_binder = (0..parameters.len()).any(|pos| {
                        existing.iter().any(|row| row[pos].is_some())
                            && unique.iter().any(|row| row[pos].is_some())
                    });
                    if !shares_binder {
                        return duplicate_family();
                    }
                }
                let max_allowed = existing.len().max(unique.len());
                let mut merged: Vec<Vec<Option<TypeReferenceHandle>>> = Vec::new();
                for left in existing.iter() {
                    for right in &unique {
                        let Some(combined) = merge_rows(left, right) else {
                            continue;
                        };
                        if !merged.iter().any(|known| same_row(known, &combined)) {
                            if multi_way_join && merged.len() >= max_allowed {
                                return duplicate_family();
                            }
                            merged.push(combined);
                        }
                    }
                }
                if merged.is_empty() {
                    return duplicate_family();
                }
                *existing = merged;
                return Ok(());
            }
            *found = Some(unique);
            Ok(())
        };
        let mut guarded_types = Vec::new();
        let mut scan_clause_expression = |found: &mut FoundPartition,
                                          expression: ExpressionHandle,
                                          binders: &[(SymbolHandle, usize)]|
         -> Checked<()> {
            let mut conjuncts = Vec::new();
            self.connective_parts(expression, BinaryOperator::And, &mut conjuncts);
            // A finite family remains complete when another input
            // requirement shares its clause. Every alternative still
            // reads that whole clause, including its runtime conditions.
            for expression in conjuncts {
                let mut disjuncts = Vec::new();
                self.connective_parts(expression, BinaryOperator::Or, &mut disjuncts);
                let skip_declared = disjuncts.len() == 1;
                let mut rows = Vec::new();
                let mut saw_unconstrained = false;
                for &disjunct in &disjuncts {
                    match disjunct_tuple(disjunct, binders, skip_declared, &mut guarded_types) {
                        DisjunctTuple::Tuple(row) => rows.push(row),
                        DisjunctTuple::Contradictory => {}
                        DisjunctTuple::Unconstrained => saw_unconstrained = true,
                    }
                }
                if !saw_unconstrained && !rows.is_empty() {
                    record_partition(found, rows)?;
                }
            }
            Ok(())
        };
        let own_binders: Vec<(SymbolHandle, usize)> = parameters
            .iter()
            .enumerate()
            .filter(|(_, parameter)| {
                parameter.kind == crate::source_state::data::TypeParameterKind::Type
            })
            .map(|(position, parameter)| (parameter.symbol, position))
            .collect();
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
                scan_clause_expression(&mut found, expression, &own_binders)?;
            }
        }
        // Entry-established parameters (`owned`, `@`, `@mutable`; never
        // `@write`) also supply their carrier default domain (`Value<T>`) and
        // attached named domains (`NamedValue in Typed<T>`). A case-constrained
        // disjunction whose every alternative fixes `T` to a closed type bounds
        // every inhabited call's `T` to that finite set.
        if found.is_none() {
            let (_, state) = self.declaration(id, symbol)?;
            for formal in crate::read::span(
                |span| self.typed.state_parameters.span(span),
                state.parameters,
                id,
                "parameter span",
            )? {
                let mut current = formal.type_reference;
                if !current.is_valid() || !types.contains_type_reference(current) {
                    continue;
                }
                if let crate::source_state::types::TypeReferenceNode::Reference {
                    referee,
                    access,
                    ..
                } = *types.type_reference(current)
                {
                    if access == language_core::ReferenceAccess::WriteOnly {
                        continue;
                    }
                    current = referee;
                }
                while current.is_valid() && types.contains_type_reference(current) {
                    let crate::source_state::types::TypeReferenceNode::Constrained {
                        base_type,
                        constraints,
                    } = *types.type_reference(current)
                    else {
                        break;
                    };
                    for constraint in types.constraints(constraints) {
                        let crate::source_state::types::TypeConstraintNode::Domain(domain) =
                            constraint
                        else {
                            continue;
                        };
                        if domain.subject
                            != crate::source_state::types::DomainConstraintSubject::Declared
                        {
                            continue;
                        }
                        let Some(definition) = self
                            .typed
                            .domain_definition_for_instance(domain.symbol, domain.semantic_id)
                        else {
                            continue;
                        };
                        for fact in self.typed.proof_facts.span_or_empty(definition.facts) {
                            if let ProofFact::Expression(expression) = fact {
                                scan_clause_expression(&mut found, *expression, &own_binders)?;
                            }
                        }
                    }
                    current = base_type;
                }
                if current.is_valid()
                    && types.contains_type_reference(current)
                    && let crate::source_state::types::TypeReferenceNode::Generic {
                        base_symbol,
                        arguments,
                        ..
                    } = *types.type_reference(current)
                    && let Some(data) = self.typed.unique_data_definition_by_symbol(base_symbol)
                {
                    let data_params = self.typed.data_type_parameters(data);
                    let arg_refs = types.type_reference_handles(arguments);
                    let data_binders: Vec<(SymbolHandle, usize)> = data_params
                        .iter()
                        .zip(arg_refs)
                        .filter_map(|(data_param, &arg_ref)| {
                            if data_param.kind != crate::source_state::data::TypeParameterKind::Type
                                || !arg_ref.is_valid()
                                || !types.contains_type_reference(arg_ref)
                            {
                                return None;
                            }
                            let crate::source_state::types::TypeReferenceNode::Named {
                                symbol: arg_symbol,
                                ..
                            } = *types.type_reference(arg_ref)
                            else {
                                return None;
                            };
                            let position = own_binders
                                .iter()
                                .find(|&&(own, _)| own == arg_symbol)
                                .map(|&(_, position)| position)?;
                            Some((data_param.symbol, position))
                        })
                        .collect();
                    if !data_binders.is_empty() {
                        for fact in self.typed.proof_facts.span_or_empty(data.requires_facts) {
                            if let ProofFact::Expression(expression) = fact {
                                scan_clause_expression(&mut found, *expression, &data_binders)?;
                            }
                        }
                    }
                }
            }
        }
        if let Some(alternatives) = found {
            return Ok(alternatives
                .into_iter()
                .map(|arguments| crate::read::TypeAlternative {
                    arguments: arguments
                        .into_iter()
                        .map(|argument| match argument {
                            Some(reference) => crate::read::AlternativeArgument::Written(reference),
                            None => crate::read::AlternativeArgument::Rigid,
                        })
                        .collect(),
                    remainder: None,
                })
                .collect());
        }
        {
            // Follow exact plain type forwarding as well as local guards.
            // The mapping names root binders, not spelling or the callee's
            // declaration ordinal. A closed argument has no root binder.
            let mut instances = vec![(
                symbol,
                (0..parameters.len()).map(Some).collect::<Vec<_>>(),
                None::<usize>,
            )];
            let symbol_key = |handle: SymbolHandle| (handle.arena_index(), handle.generation());
            let mut visit_table = ForwardVisitTable::with_root(symbol_key(symbol));
            let mut pending_instances = vec![(0, true)];
            let mut selected = None;
            while let Some((instance, entering)) = pending_instances.pop() {
                let (owner, mapping, parent) = &instances[instance];
                let owner = *owner;
                let owner_key = symbol_key(owner);
                if !entering {
                    visit_table.leave_active(owner_key);
                    continue;
                }
                debug_assert!(
                    parent.is_none_or(|parent| {
                        let parent_key = symbol_key(instances[parent].0);
                        parent < instance && visit_table.active_instance(parent_key) == Some(parent)
                    }),
                    "LIFO DFS stack keeps each introducing caller active below its child"
                );
                let mapping = mapping.clone();
                visit_table.enter_active(owner_key, instance);
                pending_instances.push((instance, false));
                let (current, state) = self.declaration(id, owner)?;
                let current_parameters = self.typed.machine_type_parameters(current);
                if current_parameters.len() != mapping.len() {
                    return Err(foreign_identity(
                        id,
                        "static partition lost its forwarded binder roster",
                    ));
                }
                let statements = self.typed.statement_table.statements(state.statement_nodes);
                let mut pending = statements
                    .iter()
                    .filter_map(|statement| {
                        let crate::source_state::statement::StatementNode::Transition(transition) =
                            statement
                        else {
                            return None;
                        };
                        if let crate::source_state::statement::TransitionGuardNode::When(guard) =
                            transition.guard
                        {
                            Some(guard)
                        } else {
                            None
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
                                return unserved("static partition over independent type binders");
                            }
                            selected = Some(position);
                            guarded_types.push((position, reference));
                        }
                        ExpressionNode::Unary(_)
                        | ExpressionNode::Binary(_)
                        | ExpressionNode::Name(_)
                        | ExpressionNode::Member(_)
                        | ExpressionNode::Indexed(_)
                        | ExpressionNode::Call(_)
                        | ExpressionNode::Cast(_)
                        | ExpressionNode::Borrow(_)
                        | ExpressionNode::Range(_)
                        | ExpressionNode::Boolean(_)
                        | ExpressionNode::Integer(_)
                        | ExpressionNode::Float(_)
                        | ExpressionNode::UndeterminedNaN(_)
                        | ExpressionNode::String(_)
                        | ExpressionNode::ArrayLiteral(_)
                        | ExpressionNode::StructLiteral(_)
                        | ExpressionNode::ZeroValue(_)
                        | ExpressionNode::MachineValue(_)
                        | ExpressionNode::TypeExpression(_)
                        | ExpressionNode::Match(_)
                        | ExpressionNode::Block(_)
                        | ExpressionNode::Atomic(_)
                        | ExpressionNode::SavedSubject(_) => {}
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
                                foreign_identity(id, "static partition lost a declared binder")
                            })?;
                            let crate::source_state::static_applications::StaticMachineBindingValue::Type(reference) = binding.value else {
                                return Err(foreign_identity(id, "static partition type has another argument kind"));
                            };
                            if !types.contains_type_reference(reference) {
                                return Err(foreign_identity(id, "static partition has a stale type argument"));
                            }
                            Ok(reference)
                        }).collect::<Checked<Vec<_>>>()?;
                    let mut forwarded = Vec::with_capacity(arguments.len());
                    for argument in arguments {
                        if let crate::source_state::types::TypeReferenceNode::Named {
                            symbol, ..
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
                    let callee_key = symbol_key(callee);
                    // Keep the body's existing expansion boundary: exact
                    // recurrence reuses its tuple; a new mapping cannot
                    // re-enter a template on its introducing ancestry.
                    // The unified open table checks both visited instances and
                    // active ancestry in a single O(1) probe.
                    let next = instances.len();
                    match visit_table
                        .admit_forwarded(callee_key, next, |known| instances[known].1 == forwarded)
                    {
                        ForwardAdmit::AlreadyVisited => continue,
                        ForwardAdmit::ActiveCycle => {
                            return unserved(
                                "recursive static partition forwarding changes its arguments",
                            );
                        }
                        ForwardAdmit::Admitted => {
                            instances.push((callee, forwarded, Some(instance)));
                            pending_instances.push((next, true));
                        }
                    }
                }
            }
            // Keep any partition the body already requires. Otherwise the
            // entry clauses can supply a useful type to distinguish.
            let position = match selected {
                Some(position) => position,
                None => {
                    if let Some(alternatives) =
                        self.carrier_family_alternatives(id, machine, parameters)?
                    {
                        return Ok(alternatives);
                    }
                    let Some(&(position, _)) = guarded_types.first() else {
                        return unserved("type parameter that has no complete static partition");
                    };
                    position
                }
            };
            let mut listed = Vec::new();
            for (binder, reference) in guarded_types {
                if binder != position {
                    continue;
                }
                let identity = self.typed.normalized_type_identity(reference);
                if !listed
                    .iter()
                    .any(|&known| self.typed.normalized_type_identity(known) == identity)
                {
                    listed.push(reference);
                }
            }
            let mut alternatives = listed
                .iter()
                .map(|reference| {
                    let mut arguments =
                        vec![crate::read::AlternativeArgument::Rigid; parameters.len()];
                    arguments[position] = crate::read::AlternativeArgument::Written(*reference);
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
        let no_span = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        for (position, symbol) in classified {
            let admitted = self.admitted_carrier_families(symbol, &requires_exprs);
            if admitted.is_empty() {
                return Err(crate::reject(
                    id,
                    no_span,
                    "integer carrier premises that contradict each other",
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
                return Err(crate::reject(
                    id,
                    no_span,
                    "integer carrier premises that contradict each other",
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ForwardAdmit {
    AlreadyVisited,
    ActiveCycle,
    Admitted,
}

struct ForwardVisitRow {
    key: (u32, u32),
    instances: Vec<usize>,
    active_instance: Option<usize>,
}

#[derive(Default)]
struct ForwardVisitTable {
    rows: Vec<ForwardVisitRow>,
    slots: Vec<Option<usize>>,
}

impl ForwardVisitTable {
    const INLINE_LIMIT: usize = 16;

    fn with_root(root_key: (u32, u32)) -> Self {
        Self {
            rows: vec![ForwardVisitRow {
                key: root_key,
                instances: vec![0],
                active_instance: None,
            }],
            slots: Vec::new(),
        }
    }

    fn key_hash(key: (u32, u32)) -> usize {
        let arena_bits = u64::from(key.0);
        let generation_bits = u64::from(key.1);
        let mut mixed = arena_bits ^ (generation_bits << 17) ^ (generation_bits >> 11);
        mixed ^= mixed >> 30;
        mixed ^= (mixed & 0xFFFF_FFFF) << 27;
        mixed ^= mixed >> 31;
        mixed as usize
    }

    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut next_slots = vec![None; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (row_index, row) in self.rows.iter().enumerate() {
            let mut slot_index = Self::key_hash(row.key) & slot_mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & slot_mask;
            }
            next_slots[slot_index] = Some(row_index);
        }
        self.slots = next_slots;
    }

    fn find_row_index(&self, key: (u32, u32)) -> Option<usize> {
        if self.slots.is_empty() {
            return self.rows.iter().position(|row| row.key == key);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(key) & slot_mask;
        loop {
            let row_index = self.slots[slot_index]?;
            if self.rows[row_index].key == key {
                return Some(row_index);
            }
            slot_index = (slot_index + 1) & slot_mask;
        }
    }

    fn active_instance(&self, key: (u32, u32)) -> Option<usize> {
        self.find_row_index(key)
            .and_then(|row_index| self.rows[row_index].active_instance)
    }

    fn enter_active(&mut self, key: (u32, u32), instance: usize) {
        if let Some(row_index) = self.find_row_index(key) {
            self.rows[row_index].active_instance = Some(instance);
        }
    }

    fn leave_active(&mut self, key: (u32, u32)) {
        if let Some(row_index) = self.find_row_index(key) {
            self.rows[row_index].active_instance = None;
        }
    }

    fn admit_forwarded<F>(
        &mut self,
        callee_key: (u32, u32),
        next_instance: usize,
        mut matches_existing: F,
    ) -> ForwardAdmit
    where
        F: FnMut(usize) -> bool,
    {
        if let Some(row_index) = self.find_row_index(callee_key) {
            let row = &mut self.rows[row_index];
            if row.instances.iter().any(|&known| matches_existing(known)) {
                return ForwardAdmit::AlreadyVisited;
            }
            if row.active_instance.is_some() {
                return ForwardAdmit::ActiveCycle;
            }
            row.instances.push(next_instance);
            return ForwardAdmit::Admitted;
        }
        let row_index = self.rows.len();
        self.rows.push(ForwardVisitRow {
            key: callee_key,
            instances: vec![next_instance],
            active_instance: None,
        });
        if self.slots.is_empty() {
            if self.rows.len() > Self::INLINE_LIMIT {
                self.rebuild_slots(64);
            }
            return ForwardAdmit::Admitted;
        }
        if self.rows.len() * 10 >= self.slots.len() * 7 {
            self.rebuild_slots(self.slots.len() * 2);
            return ForwardAdmit::Admitted;
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(callee_key) & slot_mask;
        while self.slots[slot_index].is_some() {
            slot_index = (slot_index + 1) & slot_mask;
        }
        self.slots[slot_index] = Some(row_index);
        ForwardAdmit::Admitted
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_state::machine::Machine;
    use crate::source_state::state::State;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported};

    fn machine_with_type_params(params: Vec<TypeParameter>) -> (TypedTrees, SymbolHandle) {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let machine_sym = symbols
            .insert_children(root, [(SymbolKind::Machine, SymbolNameRef::Static("m"))])
            .handles()
            .next()
            .unwrap();
        let state_sym = symbols
            .insert_children(
                machine_sym,
                [(SymbolKind::State, SymbolNameRef::Static("m"))],
            )
            .handles()
            .next()
            .unwrap();

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let param_span = typed.data_type_parameters.insert_many(params);
        let state_span = typed.machine_states.insert_many([State {
            symbol: state_sym,
            ..Default::default()
        }]);
        typed.push_machine(Machine {
            symbol: machine_sym,
            type_parameters: param_span,
            states: state_span,
            ..Default::default()
        });
        (typed, machine_sym)
    }

    #[test]
    fn family_alternatives_reports_invalid_type_parameter_symbol_as_foreign_identity() {
        let id = MachineId::new(1).unwrap();
        let (typed_invalid, sym_invalid) = machine_with_type_params(vec![TypeParameter {
            symbol: SymbolHandle::invalid(),
            kind: TypeParameterKind::Type,
            ..Default::default()
        }]);
        let invalid_err = Program::new(&typed_invalid, false)
            .family_alternatives(id, sym_invalid)
            .err()
            .unwrap();
        assert_eq!(invalid_err.reason, ForeignIdentity);

        let (typed_empty, sym_empty) = machine_with_type_params(Vec::new());
        let empty_err = Program::new(&typed_empty, false)
            .family_alternatives(id, sym_empty)
            .err()
            .unwrap();
        assert_eq!(empty_err.reason, Unsupported);
    }

    #[test]
    fn forward_visit_table_unifies_visited_and_active_across_open_spill() {
        let mut table = ForwardVisitTable::with_root((1, 1));
        table.enter_active((1, 1), 0);
        assert_eq!(table.active_instance((1, 1)), Some(0));
        // Exact recurrence on active root is skipped as AlreadyVisited.
        assert_eq!(
            table.admit_forwarded((1, 1), 1, |known| known == 0),
            ForwardAdmit::AlreadyVisited
        );
        // Different mapping on active root triggers ActiveCycle.
        assert_eq!(
            table.admit_forwarded((1, 1), 1, |_| false),
            ForwardAdmit::ActiveCycle
        );
        assert!(table.slots.is_empty());

        // Spill past 16 symbols into open-addressed slots.
        for arena_index in (10u32..=80u32).rev() {
            let instance = arena_index as usize;
            assert_eq!(
                table.admit_forwarded((arena_index, 1), instance, |_| false),
                ForwardAdmit::Admitted
            );
        }
        assert!(!table.slots.is_empty());

        // Enter symbol (42, 1) active: matching instance skips, new mapping refuses as cycle.
        table.enter_active((42, 1), 42);
        assert_eq!(table.active_instance((42, 1)), Some(42));
        assert_eq!(
            table.admit_forwarded((42, 1), 200, |known| known == 42),
            ForwardAdmit::AlreadyVisited
        );
        assert_eq!(
            table.admit_forwarded((42, 1), 200, |_| false),
            ForwardAdmit::ActiveCycle
        );
        // Once (42, 1) leaves the active stack, a new mapping is admitted cleanly.
        table.leave_active((42, 1));
        assert_eq!(table.active_instance((42, 1)), None);
        assert_eq!(
            table.admit_forwarded((42, 1), 200, |_| false),
            ForwardAdmit::Admitted
        );
        assert_eq!(
            table.admit_forwarded((42, 1), 201, |known| known == 200),
            ForwardAdmit::AlreadyVisited
        );
    }
}
