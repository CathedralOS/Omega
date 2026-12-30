use super::*;

// A closed disjunction of constant equalities enumerates the ABI rows of
// a finite callable family. Other predicates remain ordinary obligations.
pub(super) fn finite_arguments<'scratch>(
    syntax: &SyntaxTrees,
    parameters: &[TypeParameter],
    contracts: &[syntax_trees::item::CapabilityContract],
    work: &mut Vec<ExpressionHandle>,
    values: &'scratch mut Vec<u64>,
) -> Option<&'scratch [u64]> {
    let [parameter] = parameters else { return None };
    if !matches!(parameter.kind, TypeParameterKind::Const { .. }) {
        return None;
    }
    let name = parameter.name.as_str(syntax);
    let mut facts = contracts
        .iter()
        .filter(|contract| contract.kind == syntax_trees::item::CapabilityContractKind::Requires)
        .flat_map(|contract| syntax.items.proof_facts(contract.facts));
    let ProofFact::Expression(root) = facts.next()? else {
        return None;
    };
    if facts.next().is_some() {
        return None;
    }
    work.clear();
    work.push(*root);
    values.clear();
    while let Some(handle) = work.pop() {
        let ExpressionNode::Binary(binary) = syntax.expressions.expression(handle) else {
            return None;
        };
        match binary.operator {
            BinaryOperator::Or => {
                work.push(binary.right);
                work.push(binary.left);
            }
            BinaryOperator::Equal => {
                let (members, literal) = match (
                    syntax.expressions.expression(binary.left),
                    syntax.expressions.expression(binary.right),
                ) {
                    (ExpressionNode::Name { members, .. }, ExpressionNode::Integer(literal))
                    | (ExpressionNode::Integer(literal), ExpressionNode::Name { members, .. }) => {
                        (members, literal)
                    }
                    _ => return None,
                };
                let [formal] = syntax.expressions.identifier_path_members(*members) else {
                    return None;
                };
                if formal.as_str(syntax) != name {
                    return None;
                }
                values.push(literal.value_u64()?);
            }
            BinaryOperator::Add
            | BinaryOperator::And
            | BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOr
            | BinaryOperator::BitwiseXor
            | BinaryOperator::Divide
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Modulo
            | BinaryOperator::Multiply
            | BinaryOperator::NotEqual
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
            | BinaryOperator::Subtract => return None,
        }
    }
    values.sort_unstable();
    values.dedup();
    Some(values)
}

// =============================================================================
// Pass 1: Provider bindings
// =============================================================================

pub(super) fn record_provider_bindings(
    index: &DeclarationIndex,
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    explicit_bindings: &[ExplicitProviderBinding],
    prepared: &mut PreparedSideTable,
) {
    let mut next_binding_slot: u32 = 0;

    // Build/Product explicit provider bindings take highest priority.
    for binding in explicit_bindings {
        if prepared.record_provider_binding(ProviderBindingEntry {
            requirement_symbol_id: binding.requirement_symbol_id,
            specialization: None,
            provider_symbol_id: binding.provider_symbol_id,
            kind: binding.kind,
            binding_slot: next_binding_slot,
        }) {
            next_binding_slot = next_binding_slot.saturating_add(1);
        }
        // When a boundary trait is bound to a conformance, also bind each boundary trait
        // member symbol to the matching conformance member symbol so generic provider calls
        // close their provider specialization on the worklist.
        let trait_item = index
            .roots_for_symbol(syntax, binding.requirement_symbol_id)
            .next();
        let conf_item = index
            .roots_for_symbol(syntax, binding.provider_symbol_id)
            .next();
        if let (Some(trait_handle), Some(conf_handle)) = (trait_item, conf_item)
            && let Item::Trait(trait_def) = syntax.items.item(trait_handle)
            && let Item::Conformance(conformance) = syntax.items.item(conf_handle)
        {
            let conf_members = syntax.items.conformance_members(conformance.members);
            for &sig_handle in syntax.items.state_signatures(trait_def.machines) {
                let Some(req_member_sym) = resolved.boundary_member(sig_handle) else {
                    continue;
                };
                let method_name = syntax.items.state_signature(sig_handle).name.as_str(syntax);
                let Some(member_index) = conf_members.iter().position(|member| match member {
                    ConformanceMember::Machine(machine)
                    | ConformanceMember::TraitDefault { machine, .. }
                    | ConformanceMember::Synthesized(machine) => {
                        machine.name.as_str(syntax) == method_name
                    }
                    ConformanceMember::Selection { .. } => false,
                }) else {
                    continue;
                };
                let provider_member_sym = resolved
                    .conformance_member_symbol(binding.provider_symbol_id, member_index)
                    .map_or_else(
                        || {
                            synthesized_conformance_method_symbol(
                                binding.provider_symbol_id,
                                member_index,
                            )
                        },
                        |member| member.raw(),
                    );
                if prepared.record_provider_binding(ProviderBindingEntry {
                    requirement_symbol_id: req_member_sym.raw(),
                    specialization: None,
                    provider_symbol_id: provider_member_sym,
                    kind: binding.kind,
                    binding_slot: next_binding_slot,
                }) {
                    next_binding_slot = next_binding_slot.saturating_add(1);
                }
            }
        }
    }

    for (_, &(item_handle, symbol)) in index.provider_roots.iter() {
        let Some(item_symbol) = symbol else {
            continue;
        };
        let symbol_id = item_symbol.raw();
        match syntax.items.item(item_handle) {
            Item::Capability(_) => {
                if prepared.provider_binding(symbol_id, None).is_none()
                    && prepared.record_provider_binding(ProviderBindingEntry {
                        requirement_symbol_id: symbol_id,
                        specialization: None,
                        provider_symbol_id: symbol_id,
                        kind: ProviderBindingKind::Capability,
                        binding_slot: next_binding_slot,
                    })
                {
                    next_binding_slot = next_binding_slot.saturating_add(1);
                }
            }
            Item::Trait(trait_def) if trait_def.is_boundary => {
                if prepared.provider_binding(symbol_id, None).is_none()
                    && prepared.record_provider_binding(ProviderBindingEntry {
                        requirement_symbol_id: symbol_id,
                        specialization: None,
                        provider_symbol_id: symbol_id,
                        kind: ProviderBindingKind::BoundaryRequirement,
                        binding_slot: next_binding_slot,
                    })
                {
                    next_binding_slot = next_binding_slot.saturating_add(1);
                }
            }
            Item::Machine(machine) if machine.bodyless || machine.boundary => {
                let kind = if machine.boundary {
                    ProviderBindingKind::BoundaryRequirement
                } else {
                    ProviderBindingKind::ExternMachine
                };
                if prepared.provider_binding(symbol_id, None).is_none()
                    && prepared.record_provider_binding(ProviderBindingEntry {
                        requirement_symbol_id: symbol_id,
                        specialization: None,
                        provider_symbol_id: symbol_id,
                        kind,
                        binding_slot: next_binding_slot,
                    })
                {
                    next_binding_slot = next_binding_slot.saturating_add(1);
                }
            }
            Item::Conformance(conformance) => {
                // Bind each trait argument's resolved symbol (when present) to this conformance
                // provider if no explicit Build override already bound it.
                for &trait_arg in syntax
                    .type_references
                    .type_reference_handles(conformance.trait_arguments)
                {
                    if let Some(requirement_sym) = resolved.type_symbol(dense_index, trait_arg) {
                        let req_id = requirement_sym.raw();
                        if prepared.provider_binding(req_id, None).is_none()
                            && prepared.record_provider_binding(ProviderBindingEntry {
                                requirement_symbol_id: req_id,
                                specialization: None,
                                provider_symbol_id: symbol_id,
                                kind: ProviderBindingKind::Capability,
                                binding_slot: next_binding_slot,
                            })
                        {
                            next_binding_slot = next_binding_slot.saturating_add(1);
                        }
                    }
                }
                for member in syntax.items.conformance_members(conformance.members) {
                    let kind = match member {
                        ConformanceMember::Machine(_)
                        | ConformanceMember::TraitDefault { .. }
                        | ConformanceMember::Synthesized(_)
                        | ConformanceMember::Selection { .. } => ProviderBindingKind::Capability,
                    };
                    if prepared.provider_binding(symbol_id, None).is_none()
                        && prepared.record_provider_binding(ProviderBindingEntry {
                            requirement_symbol_id: symbol_id,
                            specialization: None,
                            provider_symbol_id: symbol_id,
                            kind,
                            binding_slot: next_binding_slot,
                        })
                    {
                        next_binding_slot = next_binding_slot.saturating_add(1);
                    }
                    prepared.metrics.conformance_checks_count =
                        prepared.metrics.conformance_checks_count.saturating_add(1);
                }
            }
            Item::Domain(_) => {
                prepared.metrics.domain_checks_count =
                    prepared.metrics.domain_checks_count.saturating_add(1);
            }
            Item::Const(_)
            | Item::Data(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => {}
        }
    }
}

// =============================================================================
// Pass 1.5: Conformance implementation binder & nominal callback contract checks
// =============================================================================

pub(super) fn validate_conformance_implementation_binders(
    traits: ResolvedTraits<'_>,
    prepared: &mut PreparedSideTable,
) {
    let syntax = traits.syntax;
    for (_, &(item, symbol)) in traits.declarations.conformances.iter() {
        let Item::Conformance(implementation) = syntax.items.item(item) else {
            continue;
        };
        let Some(symbol) = symbol else {
            continue;
        };
        let Some(definition) = traits
            .resolved
            .conformance_trait(symbol)
            .and_then(|owner| traits.definition(owner.raw()))
        else {
            continue;
        };
        let supplied = syntax
            .type_references
            .type_reference_handles(implementation.trait_arguments);
        for (parameter, &argument) in syntax
            .items
            .type_parameters(definition.type_parameters)
            .iter()
            .zip(supplied)
        {
            if let Some(selected) = traits.resolved.type_symbol(traits.dense_index, argument)
                && let Some(implemented) = traits.resolved.conformance_trait(selected)
                && !traits.accepts(parameter, implemented)
            {
                let span = implementation.trait_name.source_span().span;
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::ConformanceMismatch,
                    span_start: span.start as u64,
                    span_end: span.end as u64,
                    related_symbol_id: symbol.raw(),
                    specialization: None,
                });
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct ResolvedTraits<'a> {
    pub(super) syntax: &'a SyntaxTrees,
    pub(super) dense_index: &'a DenseSyntaxIndex,
    pub(super) resolved: &'a ResolvedSideTable,
    pub(super) declarations: &'a DeclarationIndex,
}

impl<'input> ResolvedTraits<'input> {
    pub(super) fn accepts(&self, parameter: &TypeParameter, implementation: SymbolId) -> bool {
        if let Some(owner) = self.bound(parameter)
            && !self.satisfies(implementation.raw(), owner)
        {
            return false;
        }
        let Some(symbol) = self.resolved.parameter_symbol(parameter.name.source_span()) else {
            return false;
        };
        self.resolved
            .parameter_bounds
            .iter()
            .filter(|(candidate, _)| *candidate == symbol)
            .all(|(_, required)| self.satisfies(implementation.raw(), required.raw()))
    }

    pub(super) fn requirement(&self, parameter: &TypeParameter) -> Option<(u32, &'input str)> {
        let member = match parameter.kind {
            TypeParameterKind::Machine {
                contract: Some(MachineParameterContract::Nominal { .. }),
            } => {
                let symbol = self
                    .resolved
                    .parameter_symbol(parameter.name.source_span())?;
                self.resolved
                    .nominal_contracts
                    .iter()
                    .find(|(candidate, _)| *candidate == symbol)?
                    .1
            }
            TypeParameterKind::Const { type_reference } if type_reference.is_valid() => {
                let symbol = self
                    .resolved
                    .type_symbol(self.dense_index, type_reference)?;
                if let TypeReferenceNode::StaticSelection(selection) =
                    self.syntax.type_references.type_reference(type_reference)
                    && self.declarations.trait_by_symbol(symbol.raw()).is_some()
                    && selection
                        .application
                        .as_ref()
                        .is_some_and(|application| application.member.is_valid())
                {
                    return Some((
                        symbol.raw(),
                        selection
                            .selected_members(self.syntax)
                            .last()?
                            .as_str(self.syntax),
                    ));
                }
                symbol
            }
            TypeParameterKind::Type
            | TypeParameterKind::Implementation
            | TypeParameterKind::Const { .. }
            | TypeParameterKind::Value { .. }
            | TypeParameterKind::Proof { .. }
            | TypeParameterKind::Machine { .. }
            | TypeParameterKind::Proposition { .. }
            | TypeParameterKind::SomeType => return None,
        };
        let (owner, ordinal) = self.resolved.trait_method(member)?;
        let definition = self.definition(owner.raw())?;
        let signature = *self
            .syntax
            .items
            .state_signatures(definition.machines)
            .get(ordinal as usize)?;
        Some((
            owner.raw(),
            self.syntax
                .items
                .state_signature(signature)
                .name
                .as_str(self.syntax),
        ))
    }

    pub(super) fn subject_data(
        &self,
        typed: &TypedSideTable,
        argument: &StaticMachineArgument,
    ) -> Option<&'input syntax_trees::item::DataDefinition> {
        let symbol = self
            .resolved
            .static_argument_symbol(self.dense_index, argument)?;
        // A transparent alias has its own symbol, but its type is already
        // the closed target. Read the declaration selected during typing.
        let subject_symbol = typed
            .symbol_type(symbol.zero_based_index() as u32)
            .and_then(|subject| typed.type_pool.row(subject))
            .filter(|row| row.kind == TypeKind::Data)
            .map_or(symbol.raw(), |row| row.data_first);
        self.data_definition(subject_symbol)
    }

    fn data_definition(
        &self,
        subject_symbol: u32,
    ) -> Option<&'input syntax_trees::item::DataDefinition> {
        let [(_, item)] = self.declarations.data_items_for_symbol(subject_symbol) else {
            return None;
        };
        let Item::Data(data) = self.syntax.items.item(*item) else {
            return None;
        };
        Some(data)
    }

    pub(super) fn definition(
        &self,
        symbol: u32,
    ) -> Option<&'input syntax_trees::item::TraitDefinition> {
        let item = self.declarations.trait_by_symbol(symbol)?;
        let Item::Trait(definition) = self.syntax.items.item(item) else {
            return None;
        };
        Some(definition)
    }

    pub(super) fn symbol(&self, reference: TypeReferenceHandle) -> Option<u32> {
        Some(
            self.resolved
                .type_symbol(self.dense_index, reference)?
                .raw(),
        )
    }

    pub(super) fn bound(&self, parameter: &TypeParameter) -> Option<u32> {
        let TypeParameterKind::Const { type_reference } = parameter.kind else {
            return None;
        };
        let symbol = self.symbol(type_reference)?;
        self.declarations.trait_by_symbol(symbol)?;
        Some(symbol)
    }

    // Follow declared parent and transparent refinement links by identity.
    // A second file may declare a distinct trait with the same name.
    pub(super) fn satisfies(&self, supplied: u32, required: u32) -> bool {
        if supplied == required {
            return true;
        }
        let mut pending = vec![(supplied, required)];
        let mut cursor = 0;
        while let Some(&(implementation, requirement)) = pending.get(cursor) {
            cursor += 1;
            if implementation == requirement {
                return true;
            }
            if let Some(definition) = self.definition(implementation) {
                let parents = self
                    .syntax
                    .type_references
                    .type_reference_handles(definition.parents);
                for parent in parents.iter().copied().chain(definition.refines) {
                    if let Some(symbol) = self.symbol(parent)
                        && !pending.contains(&(symbol, requirement))
                    {
                        pending.push((symbol, requirement));
                    }
                }
            }
            if let Some(base) = self
                .definition(requirement)
                .and_then(|definition| definition.refines)
                && let Some(symbol) = self.symbol(base)
                && !pending.contains(&(implementation, symbol))
            {
                pending.push((implementation, symbol));
            }
        }
        false
    }
}

pub(super) fn validate_call_static_binder_contracts(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &PreparedSideTable,
    caller_type_parameters: &[TypeParameter],
    active_spec_arguments: &[u32],
    callee_machine: &Machine,
    callee_symbol: u32,
    static_arguments: &[StaticMachineArgument],
) -> Option<PrepareRefusalKind> {
    let traits = ResolvedTraits {
        syntax: inputs.syntax,
        dense_index: inputs.dense_index,
        resolved: inputs.resolved,
        declarations: inputs.index,
    };
    let syntax = traits.syntax;
    let parameters = syntax.items.type_parameters(callee_machine.type_parameters);
    let binding_satisfies = |binding_expr: syntax_trees::expression::ExpressionHandle,
                             owner: u32,
                             member: &str|
     -> bool {
        let ExpressionNode::RequirementBinding(binding) =
            syntax.expressions.expression(binding_expr)
        else {
            return false;
        };
        if binding.requirement.as_str(syntax) != member {
            return false;
        }
        traits
            .resolved
            .expression_symbol(traits.dense_index, binding_expr)
            .is_some_and(|trait_sym| traits.satisfies(trait_sym.raw(), owner))
    };
    let encoded_binding_satisfies = |raw_arg: u32, owner: u32, member: &str| -> bool {
        let Some(prepared_source::side_table::StaticSyntaxArgument::RequirementBinding {
            trait_symbol,
            requirement_ordinal,
            ..
        }) = prepared.decode_syntax_argument(raw_arg)
        else {
            return false;
        };
        traits.satisfies(trait_symbol, owner)
            && traits
                .definition(trait_symbol)
                .and_then(|definition| {
                    syntax
                        .items
                        .state_signatures(definition.machines)
                        .get(requirement_ordinal as usize)
                })
                .is_some_and(|&signature| {
                    syntax.items.state_signature(signature).name.as_str(syntax) == member
                })
    };
    for (parameter, argument) in parameters.iter().zip(static_arguments) {
        if let Some((owner, member)) = traits.requirement(parameter)
            && argument.type_reference.is_valid()
            && let TypeReferenceNode::ConstExpression(expr) = syntax
                .type_references
                .type_reference(argument.type_reference)
            && matches!(
                syntax.expressions.expression(*expr),
                ExpressionNode::RequirementBinding(_)
            )
        {
            if !binding_satisfies(*expr, owner, member) {
                return Some(PrepareRefusalKind::BinderContract);
            }
            continue;
        }
        let Some(selected) = traits
            .resolved
            .static_argument_symbol(traits.dense_index, argument)
        else {
            if traits.requirement(parameter).is_some() {
                return Some(PrepareRefusalKind::BinderContract);
            }
            continue;
        };
        let forwarded_pos = caller_type_parameters.iter().position(|candidate| {
            traits
                .resolved
                .parameter_symbol(candidate.name.source_span())
                == Some(selected)
        });
        let forwarded =
            forwarded_pos.and_then(|param_position| caller_type_parameters.get(param_position));
        if let Some((owner, member)) = traits.requirement(parameter) {
            let valid = if let Some(binder) = forwarded {
                traits
                    .requirement(binder)
                    .is_some_and(|(contract, method)| {
                        method == member && traits.satisfies(contract, owner)
                    })
                    || forwarded_pos
                        .and_then(|param_position| {
                            active_spec_arguments.get(param_position).copied()
                        })
                        .is_some_and(|raw| encoded_binding_satisfies(raw, owner, member))
            } else if let Some(const_binding_expr) =
                traits.declarations.requirement_binding(syntax, selected)
            {
                binding_satisfies(const_binding_expr, owner, member)
            } else if let Some(implementation) = traits.resolved.conformance_member_owner(selected)
            {
                traits
                    .resolved
                    .conformance_trait(implementation)
                    .is_some_and(|contract| traits.satisfies(contract.raw(), owner))
                    && argument
                        .selected_members(syntax)
                        .last()
                        .is_some_and(|method| method.as_str(syntax) == member)
            } else if let Some(template) = traits.declarations.machine_by_symbol(selected.raw())
                && let Some(machine) = traits.declarations.machine_syntax(syntax, template)
            {
                syntax
                    .items
                    .satisfies_clauses(machine.satisfies)
                    .iter()
                    .any(|clause| {
                        traits
                            .resolved
                            .satisfied_traits
                            .iter()
                            .any(|&(span, contract)| {
                                span == clause.trait_name.source_span()
                                    && traits.satisfies(contract.raw(), owner)
                            })
                            && clause
                                .requirement
                                .as_ref()
                                .unwrap_or(&machine.name)
                                .as_str(syntax)
                                == member
                    })
            } else {
                traits
                    .resolved
                    .trait_method(selected)
                    .is_some_and(|(contract, ordinal)| {
                        traits.satisfies(contract.raw(), owner)
                            && traits
                                .definition(contract.raw())
                                .and_then(|definition| {
                                    syntax
                                        .items
                                        .state_signatures(definition.machines)
                                        .get(ordinal as usize)
                                })
                                .is_some_and(|&signature| {
                                    syntax.items.state_signature(signature).name.as_str(syntax)
                                        == member
                                })
                    })
            };
            if !valid {
                return Some(PrepareRefusalKind::BinderContract);
            }
            continue;
        }
        if let Some(implemented) = traits.resolved.conformance_trait(selected).or_else(|| {
            forwarded
                .and_then(|binder| traits.bound(binder))
                .and_then(SymbolId::new)
        }) && !traits.accepts(parameter, implemented)
        {
            return Some(PrepareRefusalKind::ConformanceMismatch);
        }
    }
    validate_reflection_visitor_field_contracts(
        traits,
        inputs.typed,
        callee_symbol,
        static_arguments,
    )
}

/// Registers `Visitor::<FieldType>` specializations for reflection field-visitation
/// primitives, including each applied sum payload type,
/// so Stage 05 can expand each call directly into typed visitor calls in declaration order.
pub(super) fn seed_reflection_visitor_specializations(
    inputs: IndexedPreparationInputs<'_>,
    callee_symbol: u32,
    expression_slot: u32,
    subject_type: Option<u32>,
    explicit_static_arguments: &[StaticMachineArgument],
    prepared: &mut CallTable<'_>,
    visitors: &mut Vec<SpecId>,
) -> bool {
    let IndexedPreparationInputs {
        syntax,
        dense_index,
        resolved,
        typed,
        index,
    } = inputs;
    use symbol_resolved_trees::side_table::IntrinsicDeclaration as Intrinsic;
    let (include_erased, active_case) = match resolved.intrinsic(callee_symbol) {
        Some(Intrinsic::InspectRecordFields) => (true, false),
        Some(Intrinsic::VisitRuntimeFields | Intrinsic::VisitRuntimeFieldsMut) => (false, false),
        Some(Intrinsic::VisitActiveFields | Intrinsic::VisitActiveFieldsMut) => (false, true),
        _ => return false,
    };
    let traits = ResolvedTraits {
        syntax,
        dense_index,
        resolved,
        declarations: index,
    };
    // A forwarded subject names the helper's type parameter in syntax.
    // Its applied call argument supplies both the declaration and the
    // concrete payload substitutions for this specialization.
    let subject_row = subject_type
        .and_then(TypeId::new)
        .and_then(|subject| typed.type_pool.row(subject));
    let declaration = match subject_row {
        Some(row) if matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) => {
            traits.data_definition(row.data_first)
        }
        _ => explicit_static_arguments
            .first()
            .and_then(|argument| traits.subject_data(typed, argument)),
    };
    let Some(subject_data) = declaration else {
        return false;
    };
    let members = syntax.items.data_members(subject_data.members);
    if members
        .iter()
        .any(|member| matches!(member, DataMember::Variant(_)))
        != active_case
    {
        return false;
    }
    let subject_arguments = subject_row
        .filter(|row| row.kind == TypeKind::GenericInstance)
        .map_or(&[][..], |row| {
            typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
        });
    let Some(visitor_template) = typed
        .visitors(expression_slot)
        .and_then(|binding| index.machine_by_symbol(binding.field_symbol))
    else {
        return false;
    };
    if visitor_template.is_bodyless {
        return false;
    }
    // Avoid closing impossible specializations. The full case proof is
    // checked against the applied record in Stage 05 before omitting an arm.
    let explicitly_empty = |field: &syntax_trees::item::DataField| {
        let Some(raw) = dense_index
            .type_reference_slot(field.type_reference)
            .and_then(|slot| typed.type_reference_type(slot))
        else {
            return false;
        };
        let Some(concrete) = TypeId::new(substitute_type_id(raw, typed, subject_arguments)) else {
            return false;
        };
        if concrete == TypeId::NEVER {
            return true;
        }
        let Some(row) = typed.type_pool.row(concrete) else {
            return false;
        };
        matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) &&
            index.data_items_for_symbol(row.data_first).iter().any(|&(_, handle)| {
                let Item::Data(data) = syntax.items.item(handle) else {return false;};
                syntax.items.proof_facts(data.requires_facts).iter().any(|fact|
                    matches!(fact, ProofFact::Expression(expression) if matches!(syntax.expressions.expression(*expression), ExpressionNode::Boolean(false))))
            })
    };
    let fields = members.iter().flat_map(|member| match member {
        DataMember::Field(field) => std::slice::from_ref(field),
        DataMember::Variant(variant) => {
            let payload = syntax.items.data_payload_fields(variant.payload);
            if payload.iter().any(explicitly_empty) {
                &[][..]
            } else {
                payload
            }
        }
        _ => &[],
    });
    for field in fields {
        if !include_erased && field.relevance == language_core::BindingRelevance::Erased {
            continue;
        }
        let Some(field_slot) = dense_index.type_reference_slot(field.type_reference) else {
            return false;
        };
        let Some(field_ty) = typed.type_reference_type(field_slot) else {
            return false;
        };
        let visitor_arguments = match visitor_template.generic_param_count {
            0 => None,
            1 => Some(substitute_type_id(field_ty, typed, subject_arguments)),
            _ => return false,
        };
        if let Some(visitor_spec_id) =
            prepared.specialize(visitor_template, None, visitor_arguments.as_slice(), &[])
        {
            if !active_case {
                visitors.push(visitor_spec_id);
            }
        } else {
            return false;
        }
    }
    true
}

/// Validates that a reflection field-visitation primitive's visitor callback accepts every
/// visited field type of the subject record (`inspect_record_fields` visits all fields
/// including erased; `visit_runtime_fields` / `visit_runtime_fields_mut` visit non-erased
/// fields). Fails closed with `PrepareRefusalKind::BinderContract` if any visited field
/// violates a type-equality `requires` clause on the visitor's first type parameter `Kind`.
pub(super) fn validate_reflection_visitor_field_contracts(
    traits: ResolvedTraits<'_>,
    typed: &TypedSideTable,
    callee_symbol: u32,
    static_arguments: &[StaticMachineArgument],
) -> Option<PrepareRefusalKind> {
    let syntax = traits.syntax;
    use symbol_resolved_trees::side_table::IntrinsicDeclaration as Intrinsic;
    let include_erased = match traits.resolved.intrinsic(callee_symbol) {
        Some(Intrinsic::InspectRecordFields) => true,
        Some(Intrinsic::VisitRuntimeFields | Intrinsic::VisitRuntimeFieldsMut) => false,
        _ => return None,
    };
    let subject_data = traits.subject_data(typed, static_arguments.first()?)?;
    let selected = traits
        .resolved
        .static_argument_symbol(traits.dense_index, static_arguments.get(1)?)?;
    let machine = traits
        .resolved
        .selected_machine(selected)
        .unwrap_or(selected);
    let template = traits.declarations.machine_by_symbol(machine.raw())?;
    let visitor_machine = traits.declarations.machine_syntax(syntax, template)?;
    let kind_name = syntax
        .items
        .type_parameters(visitor_machine.type_parameters)
        .first()?
        .name
        .as_str(syntax);
    let contracts = syntax.items.capability_contracts(visitor_machine.contracts);
    if contracts.is_empty() {
        return None;
    }

    for member in syntax.items.data_members(subject_data.members) {
        let DataMember::Field(field) = member else {
            continue;
        };
        if !include_erased && field.relevance == language_core::BindingRelevance::Erased {
            continue;
        }
        let Some(field_type_name) = written_type_head_name(syntax, field.type_reference) else {
            continue;
        };
        for contract in contracts {
            if contract.kind != syntax_trees::item::CapabilityContractKind::Requires {
                continue;
            }
            for fact in syntax.items.proof_facts(contract.facts) {
                let ProofFact::Expression(expr) = fact else {
                    continue;
                };
                if eval_type_param_requires_expr(syntax, *expr, kind_name, field_type_name, 0)
                    == Some(false)
                {
                    return Some(PrepareRefusalKind::BinderContract);
                }
            }
        }
    }
    None
}

pub(super) fn written_type_head_name(
    syntax: &SyntaxTrees,
    type_reference: TypeReferenceHandle,
) -> Option<&str> {
    if !type_reference.is_valid() {
        return None;
    }
    match syntax.type_references.type_reference(type_reference) {
        TypeReferenceNode::Named(ident) => Some(ident.as_str(syntax)),
        TypeReferenceNode::Generic { base_name, .. } => Some(base_name.as_str(syntax)),
        TypeReferenceNode::StaticSelection(selection)
        | TypeReferenceNode::ConstructorCarrier(selection) => {
            selection.path.last().map(|ident| ident.as_str(syntax))
        }
        TypeReferenceNode::Constrained { base_type, .. } => {
            written_type_head_name(syntax, *base_type)
        }
        TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => None,
    }
}

pub(super) fn eval_type_param_requires_expr(
    syntax: &SyntaxTrees,
    expression: ExpressionHandle,
    parameter_name: &str,
    actual_type_name: &str,
    depth: usize,
) -> Option<bool> {
    if depth > 32 || !expression.is_valid() {
        return None;
    }
    match syntax.expressions.expression(expression) {
        ExpressionNode::Binary(binary) => match binary.operator {
            BinaryOperator::Or => {
                let left = eval_type_param_requires_expr(
                    syntax,
                    binary.left,
                    parameter_name,
                    actual_type_name,
                    depth + 1,
                );
                let right = eval_type_param_requires_expr(
                    syntax,
                    binary.right,
                    parameter_name,
                    actual_type_name,
                    depth + 1,
                );
                match (left, right) {
                    (Some(true), _) | (_, Some(true)) => Some(true),
                    (Some(false), Some(false)) => Some(false),
                    _ => None,
                }
            }
            BinaryOperator::And => {
                let left = eval_type_param_requires_expr(
                    syntax,
                    binary.left,
                    parameter_name,
                    actual_type_name,
                    depth + 1,
                );
                let right = eval_type_param_requires_expr(
                    syntax,
                    binary.right,
                    parameter_name,
                    actual_type_name,
                    depth + 1,
                );
                match (left, right) {
                    (Some(false), _) | (_, Some(false)) => Some(false),
                    (Some(true), Some(true)) => Some(true),
                    _ => None,
                }
            }
            BinaryOperator::Equal | BinaryOperator::NotEqual => {
                let left_operand = simple_expr_name(syntax, binary.left)?;
                let right_operand = simple_expr_name(syntax, binary.right)?;
                let eq = if left_operand == parameter_name {
                    actual_type_name == right_operand
                } else if right_operand == parameter_name {
                    actual_type_name == left_operand
                } else {
                    return None;
                };
                Some(if binary.operator == BinaryOperator::Equal {
                    eq
                } else {
                    !eq
                })
            }
            BinaryOperator::Add
            | BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOr
            | BinaryOperator::BitwiseXor
            | BinaryOperator::Divide
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Modulo
            | BinaryOperator::Multiply
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
            | BinaryOperator::Subtract => None,
        },
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
            eval_type_param_requires_expr(
                syntax,
                unary.operand,
                parameter_name,
                actual_type_name,
                depth + 1,
            )
            .map(|value| !value)
        }
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Cast(_)
        | ExpressionNode::Call(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Member(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => None,
    }
}

pub(super) fn simple_expr_name(syntax: &SyntaxTrees, expression: ExpressionHandle) -> Option<&str> {
    if !expression.is_valid() {
        return None;
    }
    let ExpressionNode::Name { members, .. } = syntax.expressions.expression(expression) else {
        return None;
    };
    syntax
        .expressions
        .identifier_path_members(*members)
        .last()
        .map(|ident| ident.as_str(syntax))
}

// =============================================================================
// Pass 2: Compile-time constant evaluation
// =============================================================================
