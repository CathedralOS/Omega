//! Sidecar indexes and top-level program, conformance, and static-argument walks.

use super::*;

type ProductOperandRow = (
    SymbolHandle,
    arena::Handle<crate::source_state::product_operand::ProductOperandApplication>,
);

/// Machine-owned rows found by owner symbol. Specialization receipts carry
/// their own instance index ([`crate::source_state::MachineSpecializations`]),
/// and authored service ceilings are sorted by owner in their own table.
#[derive(Default)]
pub struct MachineSidecarIndex {
    product_operands: std::sync::OnceLock<Vec<ProductOperandRow>>,
    requirement_invocations: std::sync::OnceLock<
        Vec<(
            SymbolHandle,
            arena::Handle<crate::callable_applications::AppliedCallableSignature>,
        )>,
    >,
}

pub(super) fn sidecar_symbol_key(symbol: SymbolHandle) -> u64 {
    (u64::from(symbol.arena_index()) << 32) | u64::from(symbol.generation())
}

pub(super) fn sidecar_symbol_rows<Row>(
    rows: &[(SymbolHandle, Row)],
    symbol: SymbolHandle,
) -> &[(SymbolHandle, Row)] {
    if rows.is_empty() {
        return &[];
    }
    let key = sidecar_symbol_key(symbol);
    let start = rows.partition_point(|(candidate, _)| sidecar_symbol_key(*candidate) < key);
    if rows
        .get(start)
        .is_none_or(|(candidate, _)| sidecar_symbol_key(*candidate) != key)
    {
        return &[];
    }
    if rows
        .get(start + 1)
        .is_none_or(|(candidate, _)| sidecar_symbol_key(*candidate) != key)
    {
        return &rows[start..start + 1];
    }
    let end = start
        + 2
        + rows[start + 2..].partition_point(|(candidate, _)| sidecar_symbol_key(*candidate) == key);
    &rows[start..end]
}

impl MachineSidecarIndex {
    pub(crate) fn requirement_invocation_signatures<'program>(
        &'program self,
        program: &'program TypedTrees,
        owner: SymbolHandle,
    ) -> impl Iterator<Item = &'program crate::source_state::signature::StateSignature> {
        // Some visitors never read derived rows. Prepare the complete owner
        // associations only after this machine's visitor asks for them, then
        // reuse them for this immutable walk. Stable sorting preserves arena
        // order within each full owner, including repeated declaration views.
        let rows = self.requirement_invocations.get_or_init(|| {
            let mut rows = program
                .requirement_invocation_signature_rows()
                .collect::<Vec<_>>();
            if rows.len() > 1 && !rows.is_sorted_by_key(|(owner, _)| sidecar_symbol_key(*owner)) {
                rows.sort_by_key(|(owner, _)| sidecar_symbol_key(*owner));
            }
            rows
        });
        sidecar_symbol_rows(rows, owner)
            .iter()
            .map(move |(_, row)| program.requirement_invocation_signature(*row))
    }
}

pub fn visit_program(program: &TypedTrees, roots: &mut impl TypedReferences) {
    visit_program_with_sidecars(program, roots, &MachineSidecarIndex::default());
}

pub fn visit_program_with_sidecars(
    program: &TypedTrees,
    roots: &mut impl TypedReferences,
    sidecars: &MachineSidecarIndex,
) {
    visit_declarations_with_sidecars(program, roots, sidecars);
    for machine in program.machines() {
        if roots.declaration(machine.symbol) {
            visit_machine_with_sidecars(program, roots, machine, Some(sidecars));
        }
    }
}

pub fn visit_product_operand_inputs(
    program: &TypedTrees,
    roots: &mut impl TypedReferences,
    owner: SymbolHandle,
) {
    // A standalone machine walk often has no supplying application at all.
    if program
        .product_operand_applications
        .iter()
        .any(|(_, application)| {
            program
                .static_machine_application(application.supplying_application)
                .lexical_owner
                == owner
        })
    {
        MachineSidecarIndex::default().visit_product_operand_inputs(program, roots, owner);
    }
}

impl MachineSidecarIndex {
    fn product_operand_rows(
        &self,
        program: &TypedTrees,
        owner: SymbolHandle,
    ) -> &[ProductOperandRow] {
        let rows = self.product_operands.get_or_init(|| {
            let mut rows = program
                .live_product_operand_applications()
                .into_iter()
                .map(|handle| {
                    let application = program.product_operand_applications.get(handle);
                    let source =
                        program.static_machine_application(application.supplying_application);
                    (source.lexical_owner, handle)
                })
                .collect::<Vec<_>>();
            // The live census appends retained-only handles. Within a supplier,
            // references visit all applications in their original arena order.
            if rows.len() > 1
                && !rows.is_sorted_by_key(|(owner, handle)| {
                    (sidecar_symbol_key(*owner), handle.arena_index())
                })
            {
                rows.sort_unstable_by_key(|(owner, handle)| {
                    (sidecar_symbol_key(*owner), handle.arena_index())
                });
            }
            rows
        });
        sidecar_symbol_rows(rows, owner)
    }

    pub(super) fn visit_product_operand_inputs(
        &self,
        program: &TypedTrees,
        roots: &mut impl TypedReferences,
        owner: SymbolHandle,
    ) {
        if program.product_operand_applications.is_empty() {
            return;
        }
        for &(_, handle) in self.product_operand_rows(program, owner) {
            let application = program.product_operand_applications.get(handle);
            let source = program.static_machine_application(application.supplying_application);
            roots.enter_lexical_scope(application.declaration);
            roots.declaration_description_dependency(application.declaration);
            visit_type_parameters(program, roots, application.declaration_parameters);
            roots.leave_lexical_scope();
            roots.enter_lexical_scope(source.lexical_owner);
            for selection in program
                .product_input_selections
                .span_or_empty(application.input_selections)
            {
                if let Some(occurrence) = selection.occurrence {
                    roots.authored_selection(occurrence);
                }
            }
            visit_static_machine_bindings(program, roots, application.supplying_application);
            // The request selected the head in Product. Its supplied arguments
            // and the provider's own parents still have their original readers.
            let designated = application
                .selected_head(program)
                .map(|_| application.supplying_application);
            visit_static_argument_with_product_head(
                program,
                roots,
                &application.argument,
                designated,
            );
            application.scope.visit_references(program, roots);
            roots.leave_lexical_scope();
        }
    }
}

pub(super) fn visit_proof_facts(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    facts: arena::HandleSpan<ProofFact>,
) {
    for (offset, fact) in program.proof_facts.span_or_empty(facts).iter().enumerate() {
        let handle = facts.handle_at(offset as u32);
        if retained.proof_fact(handle) {
            visit_proof_fact(program, retained, fact);
        }
    }
}

pub(super) fn visit_service_reach(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    id: semantic_vocabulary::ServiceReachId,
) {
    let Some(row) = program.service_reaches.definition(id) else {
        return;
    };
    visit_symbol(retained, row.symbol);
    if let Some(application) = &row.application {
        application.arguments.visit_references(program, retained);
    }
}

pub(super) fn visit_symbol(retained: &mut impl TypedReferences, symbol: SymbolHandle) {
    retained.extend([symbol]);
}

/// A domain's establishment routes name the trait requirement or exact machine
/// that may issue a value into the domain. Lowering and the checker resolve
/// those names from the domain itself, not from any expression, so a reached
/// domain reaches its issuers: a program narrowed to what it reaches must
/// still hold the trait a route names.
pub(super) fn visit_domain_establishment_routes(
    retained: &mut impl TypedReferences,
    routes: &[source_declarations::DomainEstablishmentRoute],
) {
    for route in routes {
        match *route {
            source_declarations::DomainEstablishmentRoute::CheckedRequirement {
                trait_definition: owner,
                requirement,
            }
            | source_declarations::DomainEstablishmentRoute::BoundaryRequirement {
                boundary_trait: owner,
                requirement,
            } => retained.extend([owner, requirement]),
            source_declarations::DomainEstablishmentRoute::ExactMachine { machine } => {
                retained.extend([machine]);
            }
        }
    }
}

pub(super) fn visit_callable_symbol(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    symbol: SymbolHandle,
) {
    retained.callable_use(symbol);
    visit_symbol(retained, symbol);
    if !retained.derived_declaration_references() {
        return;
    }
    for (_, plan) in program.access_lifecycle_plans.iter() {
        if let crate::source_state::AccessLifecyclePlan::Evaluated {
            callable,
            policy,
            schema,
            policy_machine,
            storage,
            profile_carrier,
            ..
        } = plan
            && *callable == symbol
        {
            visit_symbol(retained, *policy);
            visit_symbol(retained, *schema);
            visit_symbol(retained, *policy_machine);
            visit_type_reference(program, retained, storage.carrier);
            if let Some(profile) = profile_carrier {
                visit_type_reference(program, retained, *profile);
            }
            for field in [&storage.base, &storage.length] {
                visit_symbol(retained, field.symbol);
                visit_type_reference(program, retained, field.type_reference);
            }
            if let crate::source_state::AccessLifecycleOwner::Run {
                carrier,
                storage,
                count,
                ..
            } = &storage.owner
            {
                visit_type_reference(program, retained, *carrier);
                for field in [storage, count] {
                    visit_symbol(retained, field.symbol);
                    visit_type_reference(program, retained, field.type_reference);
                }
            }
        }
    }
    let Some(application) = program.closed_requirement_application(symbol) else {
        return;
    };
    visit_symbol(retained, application.declaring_trait);
    visit_symbol(retained, application.template);
    application.trait_scope.visit_references(program, retained);
    for reference in application.trait_arguments.iter().copied().chain(
        application
            .local_arguments
            .iter()
            .map(|argument| argument.type_reference()),
    ) {
        visit_type_reference(program, retained, reference);
    }
    let source = program.static_machine_application(application.application);
    visit_symbol(retained, source.binding_declaration);
    visit_static_machine_bindings(program, retained, application.application);
}

pub(super) fn visit_authored_selection(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    occurrence: crate::source_state::AuthoredDeclarationSelectionOccurrenceId,
) {
    retained.authored_selection(occurrence);
    if let Some(selection) = program.authored_declaration_selections().get(occurrence)
        && let crate::source_state::AuthoredDeclarationSelectionTarget::Resolved(target) =
            selection.target()
        && program.symbols.get(target.selected_symbol()).kind == symbols::SymbolKind::Const
    {
        visit_symbol(retained, target.selected_symbol());
    }
}

pub fn visit_static_argument(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    argument: &StaticMachineArgument,
) {
    visit_static_argument_with_product_head(program, retained, argument, None);
}

pub(super) fn visit_static_argument_with_product_head(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    argument: &StaticMachineArgument,
    designated: Option<StaticMachineApplicationHandle>,
) {
    if let Some(occurrence) = argument.authored_selection {
        visit_authored_selection(program, retained, occurrence);
    }
    // A literal supplies its value, not a declaration. Keep every nonempty
    // handle so the receiving owner still authenticates malformed references.
    // A named data argument already selects its declaration through its
    // type occurrence. The occurrence retains the supplying invocation even
    // when a generic callable forwards it across a source boundary.
    if let Some(application) = designated {
        retained.product_application_head(application, argument.symbol);
    } else if argument.symbol != SymbolHandle::invalid() {
        let named_data = program.symbols.symbols().nodes().is_valid(argument.symbol)
            && program.symbols.get(argument.symbol).kind == symbols::SymbolKind::Data
            && program
                .type_reference_table
                .contains_type_reference(argument.type_reference)
            && matches!(program.type_reference_node(argument.type_reference),
                TypeReferenceNode::Named { symbol, .. }
                | TypeReferenceNode::Generic { base_symbol: symbol, .. }
                if *symbol == argument.symbol);
        if !named_data {
            visit_callable_symbol(program, retained, argument.symbol);
        }
    }
    visit_type_reference(program, retained, argument.type_reference);
    if program
        .expression_table
        .static_machine_application_is_valid(argument.authored_machine_application)
    {
        let prepared = program.static_machine_application(argument.authored_machine_application);
        retained.static_application(
            argument.authored_machine_application,
            prepared.lexical_owner,
        );
        visit_symbol(retained, prepared.binding_declaration);
    }
    if let Some(application) = &argument.application {
        for nested in application.arguments.iter() {
            visit_static_argument(program, retained, nested);
        }
        if let Some(member) = program.expression_table.static_member(application.member) {
            visit_static_argument(program, retained, member);
        }
    }
}

pub fn visit_static_machine_bindings(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    application: StaticMachineApplicationHandle,
) {
    if !retained.derived_declaration_references() || !application.is_valid() {
        return;
    }
    visit_static_machine_bindings_inner(
        program,
        retained,
        application,
        &mut crate::storage::HandleSet::new(),
        RuntimeValues::Operand,
    );
}

/// Visits the application that formed a specialized instance. A runtime value
/// binder contributes only its type: the instance takes the value as an
/// ordinary argument, so the supplying caller's binding and expression stay
/// that caller's own references (generics.md, "Value binders and const
/// requirements"). Every caller's call visits them in its own scope.
pub fn visit_specialization_bindings(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    application: StaticMachineApplicationHandle,
) {
    if !retained.derived_declaration_references() || !application.is_valid() {
        return;
    }
    visit_static_machine_bindings_inner(
        program,
        retained,
        application,
        &mut crate::storage::HandleSet::new(),
        RuntimeValues::TypeOnly,
    );
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RuntimeValues {
    /// The supplying call site: its runtime value is one of its own operands.
    Operand,
    /// A specialized instance shared by every runtime value of that type.
    TypeOnly,
}

fn visit_static_machine_bindings_inner(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    application: StaticMachineApplicationHandle,
    visited: &mut crate::storage::HandleSet<
        crate::source_state::static_applications::StaticMachineApplication,
    >,
    runtime_values: RuntimeValues,
) {
    if !retained.derived_declaration_references()
        || !application.is_valid()
        || !visited.insert(application)
    {
        return;
    }
    let source = program.static_machine_application(application);
    retained.static_application(application, source.lexical_owner);
    if let Ok(Some((binder, owner))) = program.static_record_source_receiver(application) {
        // Only the authenticated retained application can re-enter its original scope.
        // Source capture reports malformed receiver metadata through static_application.
        retained.enter_lexical_scope(owner);
        retained.declaration_description_dependency(binder);
        retained.leave_lexical_scope();
    }
    visit_static_machine_bindings_inner(
        program,
        retained,
        source.callable_contract_source,
        visited,
        runtime_values,
    );
    if !program
        .static_machine_application_lifetimes(application)
        .is_empty()
    {
        retained.declaration_description_dependency(source.lifetime_binding_declaration);
    }
    for selection in program
        .product_input_selections
        .span_or_empty(source.input_selections)
    {
        if let Some(occurrence) = selection.occurrence {
            retained.authored_selection(occurrence);
        }
    }
    if let Some(selection) = &source.conformance_selection
        && let Some(selected) = selection.application.as_deref()
    {
        visit_closed_conformance_inner(program, retained, selected, visited);
    }
    for applied in program.applied_machine_callables(application) {
        visit_static_machine_bindings_inner(
            program,
            retained,
            applied.provider,
            visited,
            runtime_values,
        );
        visit_signature(program, retained, applied.required);
        visit_signature(program, retained, applied.selected);
    }
    for selected in program
        .expression_table
        .static_machine_application_selected_machines(application)
    {
        visit_static_argument(program, retained, selected);
    }
    for binding in program.static_machine_application_bindings(application) {
        use crate::source_state::static_applications::StaticMachineBindingValue;
        match &binding.value {
            StaticMachineBindingValue::Type(reference)
            | StaticMachineBindingValue::Const(reference) => {
                visit_type_reference(program, retained, *reference)
            }
            StaticMachineBindingValue::RuntimeValue {
                type_reference,
                subject,
                expression,
            } => {
                visit_type_reference(program, retained, *type_reference);
                if runtime_values == RuntimeValues::Operand {
                    if subject.is_valid() || !expression.is_valid() {
                        visit_symbol(retained, *subject);
                    }
                    visit_expression(program, retained, *expression);
                }
            }
            StaticMachineBindingValue::Machine(argument)
            | StaticMachineBindingValue::Proof(argument)
            | StaticMachineBindingValue::Conformance(argument) => {
                visit_static_argument(program, retained, argument)
            }
        }
    }
}

pub fn visit_closed_conformance(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    application: &crate::source_state::ClosedConformanceApplication,
) {
    if !retained.derived_declaration_references() {
        return;
    }
    visit_closed_conformance_inner(
        program,
        retained,
        application,
        &mut crate::storage::HandleSet::new(),
    );
}

pub(super) fn visit_closed_conformance_inner(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    application: &crate::source_state::ClosedConformanceApplication,
    visited: &mut crate::storage::HandleSet<
        crate::source_state::static_applications::StaticMachineApplication,
    >,
) {
    if !retained.derived_declaration_references() {
        return;
    }
    application.trait_scope.visit_references(program, retained);
    visit_static_machine_bindings_inner(
        program,
        retained,
        application.callable_application,
        visited,
        RuntimeValues::Operand,
    );
    for argument in &application.const_arguments {
        use crate::source_state::ClosedConformanceConstArgument;
        let (parameter, argument) = match argument {
            ClosedConformanceConstArgument::Evaluated {
                parameter_carrier,
                declared_carrier,
                ..
            } => (*parameter_carrier, *declared_carrier),
            ClosedConformanceConstArgument::CallerExpression {
                parameter_carrier,
                expression,
            } => (*parameter_carrier, *expression),
            ClosedConformanceConstArgument::CallerBinder {
                parameter_carrier,
                binder_carrier,
                ..
            } => (*parameter_carrier, *binder_carrier),
        };
        visit_type_reference(program, retained, parameter);
        visit_type_reference(program, retained, argument);
    }
    for machine in application.machine_arguments.iter() {
        visit_symbol(retained, *machine);
    }
    for argument in application.arguments.iter() {
        visit_static_argument(program, retained, argument);
    }
    for row in &application.rows {
        visit_symbol(retained, row.realization_machine);
        visit_symbol(retained, row.realization_state);
    }
}

pub(super) fn visit_declaration_dependencies(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    owner: SymbolHandle,
    sidecars: Option<&MachineSidecarIndex>,
) {
    if !retained.derived_declaration_references() {
        return;
    }
    visit_constant_evaluation_entries(program, retained, owner);
    if let Some(index) = sidecars {
        index.visit_product_operand_inputs(program, retained, owner);
    } else {
        visit_product_operand_inputs(program, retained, owner);
    }
    let has_captures = !program.captured_machine_applications.is_empty();
    if !program.data_implementation_applications.is_empty() {
        for (_, selected) in program
            .data_implementation_applications
            .iter()
            .filter(|(_, selected)| selected.lexical_owner == owner)
        {
            visit_type_reference(program, retained, selected.source_application);
            visit_type_reference(program, retained, selected.argument);
            visit_static_machine_bindings(program, retained, selected.supplying_application);
            visit_closed_conformance(program, retained, &selected.application);
            if has_captures {
                for (_, capture) in
                    program
                        .captured_machine_applications
                        .iter()
                        .filter(|(_, capture)| {
                            program
                                .static_machine_application(capture.supplying_application)
                                .lexical_owner
                                == owner
                                && capture.conformance_application == selected.application
                        })
                {
                    for body in &capture.declarations {
                        if program
                            .owned_conformance_realization(body.template)
                            .is_some()
                        {
                            visit_symbol(retained, body.instance);
                        }
                    }
                }
            }
        }
    }
    if program.trait_implementation_applications.is_empty() {
        return;
    }
    for (_, selected) in program
        .trait_implementation_applications
        .iter()
        .filter(|(_, selected)| {
            program
                .static_machine_application(selected.supplying_application)
                .lexical_owner
                == owner
        })
    {
        selected.source_scope.visit_references(program, retained);
        visit_type_reference(program, retained, selected.argument);
        visit_static_machine_bindings(program, retained, selected.supplying_application);
        visit_closed_conformance(program, retained, &selected.application);
        if has_captures {
            for (_, capture) in
                program
                    .captured_machine_applications
                    .iter()
                    .filter(|(_, capture)| {
                        program
                            .static_machine_application(capture.supplying_application)
                            .lexical_owner
                            == owner
                            && capture.conformance_application == selected.application
                    })
            {
                for body in &capture.declarations {
                    if program
                        .owned_conformance_realization(body.template)
                        .is_some()
                    {
                        visit_symbol(retained, body.instance);
                    }
                }
            }
        }
    }
}

/// Types and declarations used to form the implementation's trait application.
pub fn conformance_header_dependencies(
    program: &TypedTrees,
    conformance: &crate::source_state::trait_definition::Conformance,
) -> impl Iterator<Item = SymbolHandle> {
    let mut dependencies = ComputationDependencies::default();
    visit_conformance_header(program, &mut dependencies, conformance);
    let owner = conformance.symbol;
    let references = dependencies.current;
    references
        .symbols
        .into_iter()
        .chain(references.descriptor_symbols)
        .filter(move |symbol| symbol.is_valid() && *symbol != owner)
}

pub(super) fn visit_conformance_header(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    conformance: &crate::source_state::trait_definition::Conformance,
) {
    visit_type_parameters(program, retained, conformance.type_parameters);
    visit_symbol(retained, conformance.trait_symbol);
    for argument in program.type_reference_handles(conformance.arguments) {
        visit_type_reference(program, retained, *argument);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sidecar_symbol_rows_handles_zero_one_and_multiple_matches() {
        let s = |index, generation| SymbolHandle::from_parts(index, generation);
        let rows = [
            (s(1, 1), 10u32),
            (s(3, 1), 20u32),
            (s(3, 1), 21u32),
            (s(3, 1), 22u32),
            (s(3, 2), 30u32),
            (s(7, 1), 40u32),
        ];
        assert!(sidecar_symbol_rows::<u32>(&[], s(1, 1)).is_empty());
        assert!(sidecar_symbol_rows(&rows, s(0, 1)).is_empty());
        assert!(sidecar_symbol_rows(&rows, s(2, 1)).is_empty());
        assert!(sidecar_symbol_rows(&rows, s(9, 1)).is_empty());
        assert_eq!(sidecar_symbol_rows(&rows, s(1, 1)), &[(s(1, 1), 10)]);
        assert_eq!(sidecar_symbol_rows(&rows, s(3, 2)), &[(s(3, 2), 30)]);
        assert_eq!(sidecar_symbol_rows(&rows, s(7, 1)), &[(s(7, 1), 40)]);
        assert_eq!(
            sidecar_symbol_rows(&rows, s(3, 1)),
            &[(s(3, 1), 20), (s(3, 1), 21), (s(3, 1), 22)]
        );
    }
}
