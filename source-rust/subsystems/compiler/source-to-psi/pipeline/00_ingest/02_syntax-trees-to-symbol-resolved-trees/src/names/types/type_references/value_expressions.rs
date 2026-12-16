/*
    Type-bound value expressions use their declaration's ordinary value namespace.
    Type/domain names retain declaration lookup; index expressions must resolve
    lexical subjects before a later phase can establish that their value is static.
*/

use crate::source_resolved::{
    expression::ExpressionTable,
    signature::StateParameter,
    types::{DomainConstraint, FixedArrayLength, TypeReference},
};
use crate::source_symbols::SymbolTable;
use arena::{Handle, RetainedArena as Arena};
use symbols::{SymbolHandle, SymbolKind};

use crate::names::expressions::lexical_value_head;
use crate::names::scopes::MachineScope;
use crate::source_resolved::data::DataMember;
use crate::source_resolved::name::DiagnosticName;

fn type_reference_needs_value_resolution(type_reference: &TypeReference) -> bool {
    match type_reference {
        TypeReference::Named {
            supplied_operand_owner,
            ..
        } => supplied_operand_owner.is_valid(),
        TypeReference::Callable { .. } | TypeReference::Unit => false,
        _ => true,
    }
}

/*
    Constant and field types contain the same value expressions as parameter types.
    Resolve them after declaration and type identities exist, before typing can
    copy an unresolved call into a constant position. Data owns its generic and
    field names but has no machine activation: no state parameters or locals are
    in scope. Field references remain symbolic, not same-spelled global constants.
*/
pub(in crate::names) fn assign_declaration_type_value_expression_symbols(
    program: &mut crate::source_resolved::SymbolResolvedTrees,
    symbols: &SymbolTable,
    declaration_scopes: &crate::names::scopes::DeclarationScopeIndex,
    roots_start: crate::lowering::lowerer::RootWatermarks,
) {
    if roots_start.data_definitions >= program.roots.data_definitions.len()
        && roots_start.domain_definitions >= program.roots.domain_definitions.len()
        && roots_start.conformances >= program.roots.conformances.len()
        && roots_start.traits >= program.roots.traits.len()
        && roots_start.const_declarations >= program.roots.const_declarations.len()
        && roots_start.type_aliases >= program.roots.type_aliases.len()
    {
        return;
    }
    let attached_machines = &declaration_scopes.attached_machines;
    let binder_roles = &declaration_scopes.binder_roles;
    let declarations = &mut program.tables.declarations;
    let mut resolve_static_selection = |owner, parameters, selection| {
        let scope = MachineScope {
            symbol: owner,
            lexical_requirements: crate::names::scopes::LexicalRequirements::none(),
            attached_machines,
            binder_roles,
            type_parameters: declarations.data_type_parameters.span_or_empty(parameters),
            attached_data_symbol: SymbolHandle::invalid(),
            inherited_data_members: None,
            owned_data: &[],
            prior_statements: &[],
            contract_result_data: symbols::SymbolHandle::invalid(),
            data_definitions: &program.roots.data_definitions,
            type_aliases: &program.roots.type_aliases,
            conformances: &program.roots.conformances,
            traits: &program.roots.traits,
            operand_owners: &program.tables.types.operand_lifetime_owners,
            data_members: &declarations.data_members,
            data_type_parameters: &declarations.data_type_parameters,
            data_payload_fields: &declarations.data_payload_fields,
            type_constraints: &program.tables.types.constraints,
        };
        crate::names::expressions::assign_static_arguments_type_symbols(
            symbols,
            &scope,
            &[],
            SymbolHandle::invalid(),
            &mut program.tables.bodies.expressions,
            &mut declarations.child_type_references,
            std::slice::from_ref(selection),
        );
    };
    for declaration in program
        .roots
        .data_definitions
        .iter()
        .skip(roots_start.data_definitions)
    {
        if let Some(selection) = &declaration.cleanup_selection {
            resolve_static_selection(declaration.symbol, declaration.type_parameters, selection);
        }
    }
    for declaration in program
        .roots
        .domain_definitions
        .iter()
        .skip(roots_start.domain_definitions)
    {
        for selection in declaration
            .cleanup_selection
            .iter()
            .chain(declaration.access_policy.iter())
        {
            resolve_static_selection(declaration.symbol, declaration.type_parameters, selection);
        }
    }
    let mut resolve_trait_arguments = |owner, parameters, target, arguments| {
        let scope = MachineScope {
            symbol: owner,
            lexical_requirements: crate::names::scopes::LexicalRequirements::none(),
            attached_machines,
            binder_roles,
            type_parameters: declarations.data_type_parameters.span_or_empty(parameters),
            attached_data_symbol: SymbolHandle::invalid(),
            inherited_data_members: None,
            owned_data: &[],
            prior_statements: &[],
            contract_result_data: symbols::SymbolHandle::invalid(),
            data_definitions: &program.roots.data_definitions,
            type_aliases: &program.roots.type_aliases,
            conformances: &program.roots.conformances,
            traits: &program.roots.traits,
            operand_owners: &program.tables.types.operand_lifetime_owners,
            data_members: &declarations.data_members,
            data_type_parameters: &declarations.data_type_parameters,
            data_payload_fields: &declarations.data_payload_fields,
            type_constraints: &program.tables.types.constraints,
        };
        assign_type_argument_value_expression_symbols(
            symbols,
            &scope,
            target,
            &mut program.tables.bodies.expressions,
            &mut declarations.child_type_references,
            arguments,
        );
    };
    for conformance in program
        .roots
        .conformances
        .iter()
        .skip(roots_start.conformances)
    {
        if !conformance.arguments.is_empty() {
            resolve_trait_arguments(
                conformance.symbol,
                conformance.type_parameters,
                conformance.trait_symbol,
                conformance.arguments,
            );
        }
    }
    for declaration in program.roots.traits.iter().skip(roots_start.traits) {
        let parents = declarations
            .trait_requirements
            .span_or_empty(declaration.requires);
        for parent in parents.iter().chain(declaration.refines.iter()) {
            if !parent.arguments.is_empty() {
                resolve_trait_arguments(
                    declaration.symbol,
                    declaration.type_parameters,
                    parent.symbol,
                    parent.arguments,
                );
            }
        }
    }
    program.roots.const_declarations.for_each_mut_from(
        roots_start.const_declarations,
        |declaration| {
            let Some(declared_type) = &mut declaration.declared_type else {
                return;
            };
            if !type_reference_needs_value_resolution(declared_type) {
                return;
            }
            let scope = MachineScope {
                symbol: declaration.symbol,
                lexical_requirements: crate::names::scopes::LexicalRequirements::none(),
                attached_machines,
                binder_roles,
                type_parameters: &[],
                attached_data_symbol: SymbolHandle::invalid(),
                inherited_data_members: None,
                owned_data: &[],
                prior_statements: &[],
                contract_result_data: symbols::SymbolHandle::invalid(),
                data_definitions: &program.roots.data_definitions,
                type_aliases: &program.roots.type_aliases,
                conformances: &program.roots.conformances,
                traits: &program.roots.traits,
                operand_owners: &program.tables.types.operand_lifetime_owners,
                data_members: &declarations.data_members,
                data_type_parameters: &declarations.data_type_parameters,
                data_payload_fields: &declarations.data_payload_fields,
                type_constraints: &program.tables.types.constraints,
            };
            assign_type_value_expression_symbols(
                symbols,
                &scope,
                &[],
                SymbolHandle::invalid(),
                &mut program.tables.bodies.expressions,
                &mut declarations.child_type_references,
                declared_type,
            );
        },
    );
    let alias_start = roots_start.type_aliases;
    let alias_count = program.roots.type_aliases.len();
    let has_alias_value_resolution = program
        .roots
        .type_aliases
        .iter()
        .skip(alias_start)
        .any(|alias| type_reference_needs_value_resolution(&alias.expansion));
    let mut alias_expansions = if has_alias_value_resolution {
        let mut expansions = Vec::with_capacity(alias_count.saturating_sub(alias_start));
        for index in alias_start..alias_count {
            let alias = &mut program.roots.type_aliases[index];
            expansions.push((
                alias.symbol,
                alias.type_parameters,
                std::mem::take(&mut alias.expansion),
            ));
        }
        expansions
    } else {
        Vec::new()
    };
    let mut resolve_declaration_type = |owner, formals, reference: &mut TypeReference| {
        if !type_reference_needs_value_resolution(reference) {
            return;
        }
        let parameters = declarations.data_type_parameters.span_or_empty(formals);
        let scope = MachineScope {
            symbol: owner,
            lexical_requirements: crate::names::scopes::LexicalRequirements::none(),
            attached_machines,
            binder_roles,
            type_parameters: parameters,
            attached_data_symbol: SymbolHandle::invalid(),
            inherited_data_members: None,
            owned_data: &[],
            prior_statements: &[],
            contract_result_data: symbols::SymbolHandle::invalid(),
            data_definitions: &program.roots.data_definitions,
            type_aliases: &program.roots.type_aliases,
            conformances: &program.roots.conformances,
            traits: &program.roots.traits,
            operand_owners: &program.tables.types.operand_lifetime_owners,
            data_members: &declarations.data_members,
            data_type_parameters: &declarations.data_type_parameters,
            data_payload_fields: &declarations.data_payload_fields,
            type_constraints: &program.tables.types.constraints,
        };
        assign_type_value_expression_symbols(
            symbols,
            &scope,
            &[],
            SymbolHandle::invalid(),
            &mut program.tables.bodies.expressions,
            &mut declarations.child_type_references,
            reference,
        );
    };
    for (symbol, type_parameters, expansion) in &mut alias_expansions {
        resolve_declaration_type(*symbol, *type_parameters, expansion);
    }
    for index in roots_start.domain_definitions..program.roots.domain_definitions.len() {
        let domain = &mut program.roots.domain_definitions[index];
        resolve_declaration_type(
            domain.symbol,
            domain.type_parameters,
            &mut domain.target_type,
        );
    }
    if !alias_expansions.is_empty() {
        let mut alias_expansions = alias_expansions.into_iter();
        for index in alias_start..alias_count {
            program.roots.type_aliases[index].expansion =
                alias_expansions.next().expect("unchanged alias roster").2;
        }
    }
    let mut field_updates = Vec::new();
    let mut payload_updates = Vec::new();
    for definition in program
        .roots
        .data_definitions
        .iter()
        .skip(roots_start.data_definitions)
    {
        let members = declarations.data_members.span_or_empty(definition.members);
        let mut scope = MachineScope {
            symbol: definition.symbol,
            lexical_requirements: crate::names::scopes::LexicalRequirements::none(),
            attached_machines,
            binder_roles,
            type_parameters: declarations
                .data_type_parameters
                .span_or_empty(definition.type_parameters),
            attached_data_symbol: definition.symbol,
            inherited_data_members: Some(members),
            owned_data: &[],
            prior_statements: &[],
            contract_result_data: symbols::SymbolHandle::invalid(),
            data_definitions: &program.roots.data_definitions,
            type_aliases: &program.roots.type_aliases,
            conformances: &program.roots.conformances,
            traits: &program.roots.traits,
            operand_owners: &program.tables.types.operand_lifetime_owners,
            data_members: &declarations.data_members,
            data_type_parameters: &declarations.data_type_parameters,
            data_payload_fields: &declarations.data_payload_fields,
            type_constraints: &program.tables.types.constraints,
        };
        for (member_offset, member) in members.iter().enumerate() {
            let (fields, payload) = match member {
                DataMember::Field(field) => {
                    scope.symbol = definition.symbol;
                    (std::slice::from_ref(field), None)
                }
                DataMember::Variant(variant) => {
                    scope.symbol = variant.symbol;
                    (
                        declarations
                            .data_payload_fields
                            .span_or_empty(variant.payload),
                        Some(variant.payload),
                    )
                }
            };
            for (field_offset, field) in fields.iter().enumerate() {
                if !type_reference_needs_value_resolution(&field.type_reference) {
                    continue;
                }
                let mut reference = field.type_reference.clone();
                assign_type_value_expression_symbols(
                    symbols,
                    &scope,
                    &[],
                    SymbolHandle::invalid(),
                    &mut program.tables.bodies.expressions,
                    &mut declarations.child_type_references,
                    &mut reference,
                );
                if let Some(payload) = payload {
                    payload_updates.push((payload.handle_at(field_offset as u32), reference));
                } else {
                    field_updates.push((
                        definition.members.handle_at(member_offset as u32),
                        reference,
                    ));
                }
            }
        }
    }
    for (handle, reference) in field_updates {
        if let DataMember::Field(field) = declarations.data_members.get_mut(handle) {
            field.type_reference = reference;
        }
    }
    for (handle, reference) in payload_updates {
        declarations
            .data_payload_fields
            .get_mut(handle)
            .type_reference = reference;
    }
}

/*
    Bind value expressions in an argument list under its declaration owner.
    Type-name binding alone does not select calls or values inside an argument.
*/
pub(in crate::names) fn assign_type_argument_value_expression_symbols(
    symbols: &SymbolTable,
    scope: &MachineScope<'_>,
    target: SymbolHandle,
    expressions: &mut ExpressionTable,
    child_types: &mut crate::source_resolved::types::TypeReferenceArena,
    arguments: arena::HandleSpan<TypeReference>,
) {
    if arguments.is_empty() {
        return;
    }
    for argument in arguments.handles() {
        if !type_reference_needs_value_resolution(child_types.get(argument)) {
            continue;
        }
        let mut reference = std::mem::take(child_types.get_mut(argument));
        assign_type_value_expression_symbols(
            symbols,
            scope,
            &[],
            SymbolHandle::invalid(),
            expressions,
            child_types,
            &mut reference,
        );
        *child_types.get_mut(argument) = reference;
    }
    if target.is_valid()
        && symbols.get(target).kind == SymbolKind::Trait
        && let Some(declaration) = scope.traits.iter().find(|row| row.symbol == target)
    {
        bind_named_slot_arguments(
            symbols,
            scope.symbol,
            scope.type_parameters,
            scope
                .data_type_parameters
                .span_or_empty(declaration.type_parameters),
            child_types,
            arguments,
            |name| {
                Some(super::assignment::resolve_value_in_type_symbol(
                    symbols,
                    scope.type_parameters,
                    name,
                ))
            },
        );
    }
}

/*
    A mathematical definition names its own value binders inside its
    types: `let retain<Length: u64, Total: u64>(value: Vector<Length,
    Total>)`. The type pass reads a bare name as a type, and a value
    binder never hides one, so each argument the applied declaration takes
    as a value is bound here to the definition's binder of that name.
    `declared` gives the applied declaration's own parameters.
*/
pub(in crate::names) fn bind_binder_value_arguments<'a>(
    symbols: &SymbolTable,
    expressions: &mut ExpressionTable,
    declared: &dyn Fn(SymbolHandle) -> Option<&'a [crate::source_resolved::data::TypeParameter]>,
    child_types: &mut crate::source_resolved::types::TypeReferenceArena,
    binders: &[crate::source_resolved::data::TypeParameter],
    type_reference: &TypeReference,
) {
    let TypeReference::Generic(generic) = type_reference else {
        return;
    };
    if crate::names::mathematical::bind_sort_level(
        symbols,
        child_types,
        expressions,
        binders,
        type_reference,
    ) {
        return;
    }
    if let Some(parameters) = declared(generic.base_symbol) {
        bind_named_slot_arguments(
            symbols,
            SymbolHandle::invalid(),
            binders,
            parameters,
            child_types,
            generic.arguments,
            |name| {
                binders
                    .iter()
                    .find(|binder| {
                        binder.name.as_str() == name.as_str()
                            && super::assignment::introduces_value(&binder.kind)
                    })
                    .map(|binder| binder.symbol)
            },
        );
    }
    for handle in generic.arguments.handles() {
        if !matches!(child_types.get(handle), TypeReference::Generic(_)) {
            continue;
        }
        let nested = std::mem::take(child_types.get_mut(handle));
        bind_binder_value_arguments(
            symbols,
            expressions,
            declared,
            child_types,
            binders,
            &nested,
        );
        *child_types.get_mut(handle) = nested;
    }
}

/// The selected declaration determines each non-type argument slot's role:
/// values read through `value_lookup`, while callable and implementation
/// slots read matching binders or declarations without letting types hide them.
pub(in crate::names) fn bind_named_slot_arguments(
    symbols: &SymbolTable,
    scope_symbol: SymbolHandle,
    local_type_parameters: &[crate::source_resolved::data::TypeParameter],
    parameters: &[crate::source_resolved::data::TypeParameter],
    child_types: &mut crate::source_resolved::types::TypeReferenceArena,
    arguments: arena::HandleSpan<TypeReference>,
    value_lookup: impl Fn(&DiagnosticName) -> Option<SymbolHandle>,
) {
    use crate::names::scopes::BinderRole;
    for (formal, actual) in parameters.iter().zip(arguments.handles()) {
        let role = BinderRole::of(symbols, &formal.kind);
        match (role, child_types.get_mut(actual)) {
            (BinderRole::Value, TypeReference::Named { symbol, name, .. }) => {
                if let Some(selected) = value_lookup(name) {
                    *symbol = selected;
                }
            }
            (
                role @ (BinderRole::Callable | BinderRole::Implementation),
                TypeReference::Named { symbol, name, .. },
            ) => {
                let selected = resolve_non_value_slot_argument(
                    symbols,
                    scope_symbol,
                    local_type_parameters,
                    role,
                    name,
                );
                let selected = if role == BinderRole::Callable
                    && !matches!(
                        formal.kind,
                        crate::source_resolved::data::TypeParameterKind::Machine {
                            contract: crate::source_resolved::data::MachineParameterContract::RequirementIdentity,
                        }
                    )
                {
                    machine_declaration_for_type_slot(symbols, selected)
                } else {
                    selected
                };
                if selected.is_valid() {
                    *symbol = selected;
                }
            }
            (BinderRole::Implementation, TypeReference::Generic(generic)) => {
                let selected = resolve_non_value_slot_argument(
                    symbols,
                    scope_symbol,
                    local_type_parameters,
                    BinderRole::Implementation,
                    &generic.storage.base_name,
                );
                if selected.is_valid() {
                    generic.storage.base_symbol = selected;
                }
            }
            _ => {}
        }
    }
}

/// Calls and `RequirementIdentity` trait arguments select a machine's entry
/// state, while a machine named inside a data or domain type application
/// identifies the machine declaration itself (matching Stage 04 specialization
/// in `copy.rs`). Trait requirement states keep their state symbol because
/// their parent is `SymbolKind::Trait`.
fn machine_declaration_for_type_slot(
    symbols: &SymbolTable,
    selected: SymbolHandle,
) -> SymbolHandle {
    if selected.is_valid() && symbols.get(selected).kind == SymbolKind::State {
        let parent = symbols.get(selected).parent;
        if parent.is_valid() && symbols.get(parent).kind == SymbolKind::Machine {
            return parent;
        }
    }
    selected
}

pub(in crate::names) fn resolve_non_value_slot_argument(
    symbols: &SymbolTable,
    scope_symbol: SymbolHandle,
    local_type_parameters: &[crate::source_resolved::data::TypeParameter],
    role: crate::names::scopes::BinderRole,
    name: &DiagnosticName,
) -> SymbolHandle {
    use crate::names::scopes::BinderRole;
    use crate::source_resolved::data::TypeParameterKind;
    if !name.as_str().contains("::") {
        if let Some(binder) = local_type_parameters.iter().rev().find(|parameter| {
            parameter.name.as_str() == name.as_str()
                && match role {
                    BinderRole::Callable => matches!(
                        parameter.kind,
                        TypeParameterKind::Machine { .. } | TypeParameterKind::Proof { .. }
                    ),
                    BinderRole::Implementation => matches!(
                        parameter.kind,
                        TypeParameterKind::Implementation | TypeParameterKind::Const { .. }
                    ),
                    _ => false,
                }
        }) {
            return binder.symbol;
        }
        return crate::names::targets::resolve_static_machine_argument_symbol(
            symbols,
            scope_symbol,
            std::slice::from_ref(name),
            role,
        );
    }
    let members = name
        .as_str()
        .split("::")
        .map(|member| DiagnosticName::from_str(member, name.source_span()))
        .collect::<Vec<_>>();
    crate::names::targets::resolve_static_machine_argument_symbol(
        symbols,
        scope_symbol,
        &members,
        role,
    )
}

#[allow(clippy::too_many_arguments)]
pub(in crate::names) fn assign_type_value_expression_symbols(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    state_symbol: SymbolHandle,
    expressions: &mut ExpressionTable,
    child_types: &mut crate::source_resolved::types::TypeReferenceArena,
    type_reference: &mut TypeReference,
) {
    if !type_reference_needs_value_resolution(type_reference) {
        return;
    }
    assign_type_value_expressions_with_declarations(
        symbols,
        machine,
        parameters,
        state_symbol,
        expressions,
        child_types,
        type_reference,
        &[],
    );
}

#[allow(clippy::too_many_arguments)]
fn assign_type_value_expressions_with_declarations(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    state_symbol: SymbolHandle,
    expressions: &mut ExpressionTable,
    child_types: &mut crate::source_resolved::types::TypeReferenceArena,
    type_reference: &mut TypeReference,
    declaration_references: &[source_text::SourceSpan],
) {
    let owner = type_reference.supplied_operand_owner();
    let supplied_scope = owner
        .is_valid()
        .then(|| machine.supplied_scope(owner))
        .flatten();
    if owner.is_valid() && supplied_scope.is_none() {
        return;
    }
    let (machine, parameters, state_symbol) = supplied_scope
        .as_ref()
        .map_or((machine, parameters, state_symbol), |scope| {
            (scope, &[][..], SymbolHandle::invalid())
        });
    if supplied_scope.is_some() {
        super::assignment::assign_type_reference_with_definitions(
            symbols,
            child_types,
            machine.type_constraints,
            machine.type_parameters,
            type_reference,
            declaration_references,
        );
    }
    if crate::names::mathematical::bind_sort_level(
        symbols,
        child_types,
        expressions,
        machine.type_parameters,
        type_reference,
    ) {
        return;
    }
    let mut child = |handle: Handle<TypeReference>| {
        if !type_reference_needs_value_resolution(child_types.get(handle)) {
            return;
        }
        let mut reference = std::mem::take(child_types.get_mut(handle));
        assign_type_value_expressions_with_declarations(
            symbols,
            machine,
            parameters,
            state_symbol,
            expressions,
            child_types,
            &mut reference,
            declaration_references,
        );
        *child_types.get_mut(handle) = reference;
    };
    match type_reference {
        TypeReference::Reference(reference) => child(reference.referee),
        TypeReference::FixedArray(array) => {
            child(array.element_type);
            if let FixedArrayLength::Expression(value) = array.length {
                child(value);
            }
            if let FixedArrayLength::ConstParameter { symbol, name } = &mut array.length
                && let Some(selected) = resolve_index_subject(symbols, machine, parameters, name)
            {
                *symbol = selected;
            }
        }
        TypeReference::Slice(slice) => child(slice.element_type),
        TypeReference::Generic(generic) => {
            for argument in generic.arguments.handles() {
                child(argument);
            }
            // Supplied operands bind only after the supplying scope has
            // replaced the caller's scope above.
            crate::constants::bind_receiving_application(
                child_types,
                generic.receiving_application,
                &generic.base_name,
                generic.base_symbol,
                generic.arguments,
            );
            /*
                An integer width is a const argument: like an array extent,
                its name is a value read in the complete lexical scope, so a
                runtime parameter hides a same-spelled constant and typing
                refuses it as a runtime width.
            */
            if symbols.integer_family(generic.base_symbol).is_some() {
                for argument in generic.arguments.handles() {
                    if let TypeReference::Named { symbol, name, .. } = child_types.get_mut(argument)
                        && let Some(selected) =
                            resolve_index_subject(symbols, machine, parameters, name)
                    {
                        *symbol = selected;
                    }
                }
                return;
            }
            // A value argument resolves in the caller's lexical scope.
            // Its position comes from the exact nominal header, including
            // when the receiver of a requirement call is a trait.
            let owner = generic.base_symbol;
            let header = match symbols.get(owner).kind {
                SymbolKind::Data => machine
                    .data_definitions
                    .by_symbol(owner)
                    .map(|data| data.type_parameters),
                SymbolKind::Trait => machine
                    .traits
                    .iter()
                    .find(|declaration| declaration.symbol == owner)
                    .map(|declaration| declaration.type_parameters),
                SymbolKind::Conformance => machine
                    .conformances
                    .iter()
                    .find(|conformance| conformance.symbol == owner)
                    .map(|conformance| conformance.type_parameters),
                SymbolKind::TypeAlias => {
                    let mut aliases = machine
                        .type_aliases
                        .iter()
                        .filter(|alias| alias.symbol == owner);
                    match (aliases.next(), aliases.next()) {
                        (Some(alias), None) => Some(alias.type_parameters),
                        _ => None,
                    }
                }
                _ => None,
            };
            if let Some(header) = header {
                bind_named_slot_arguments(
                    symbols,
                    machine.symbol,
                    machine.type_parameters,
                    machine.data_type_parameters.span_or_empty(header),
                    child_types,
                    generic.arguments,
                    |name| resolve_index_subject(symbols, machine, parameters, name),
                );
            }
        }
        TypeReference::Constrained(constrained) => {
            child(constrained.base_type);
            for domain in machine
                .type_constraints
                .span_or_empty(constrained.constraints)
            {
                for handle in domain.arguments.handles() {
                    if !type_reference_needs_value_resolution(child_types.get(handle)) {
                        continue;
                    }
                    let mut reference = std::mem::take(child_types.get_mut(handle));
                    assign_type_value_expressions_with_declarations(
                        symbols,
                        machine,
                        parameters,
                        state_symbol,
                        expressions,
                        child_types,
                        &mut reference,
                        declaration_references,
                    );
                    *child_types.get_mut(handle) = reference;
                }
                assign_domain_index_values(
                    symbols,
                    machine,
                    parameters,
                    &domain.name,
                    domain.arguments,
                    child_types,
                    declaration_references,
                );
            }
        }
        TypeReference::ConstExpression(expression) => {
            if !expression.supplied_operand_owner.is_valid() && !expression.lexical_owner.is_valid()
            {
                expression.lexical_owner = machine.symbol;
            }
            crate::names::expressions::assign_expression_with_declaration_references(
                symbols,
                machine,
                parameters,
                state_symbol,
                expressions,
                child_types,
                expression.expression,
                declaration_references,
            );
        }
        TypeReference::AliasUse {
            expansion,
            application,
            provenance,
            ..
        } => {
            assign_type_value_expressions_with_declarations(
                symbols,
                machine,
                parameters,
                state_symbol,
                expressions,
                child_types,
                application,
                declaration_references,
            );
            if provenance.definition_references.is_empty() {
                assign_type_value_expressions_with_declarations(
                    symbols,
                    machine,
                    parameters,
                    state_symbol,
                    expressions,
                    child_types,
                    expansion,
                    declaration_references,
                );
            } else if declaration_references.is_empty() {
                assign_type_value_expressions_with_declarations(
                    symbols,
                    machine,
                    parameters,
                    state_symbol,
                    expressions,
                    child_types,
                    expansion,
                    &provenance.definition_references,
                );
            } else {
                let mut references = Vec::with_capacity(
                    declaration_references.len() + provenance.definition_references.len(),
                );
                references.extend_from_slice(declaration_references);
                references.extend_from_slice(&provenance.definition_references);
                assign_type_value_expressions_with_declarations(
                    symbols,
                    machine,
                    parameters,
                    state_symbol,
                    expressions,
                    child_types,
                    expansion,
                    &references,
                );
            }
        }
        TypeReference::Named { .. } | TypeReference::Callable { .. } | TypeReference::Unit => {}
    }
}

/*
    A cast or static argument can refer to constraints in the program's
    type table. Bind its type names and value expressions before replacing
    the child reference.
*/
pub(in crate::names) fn reassign_type_reference_symbols_and_values(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    state_symbol: SymbolHandle,
    expressions: &mut ExpressionTable,
    child_types: &mut crate::source_resolved::types::TypeReferenceArena,
    handle: Handle<TypeReference>,
) {
    let mut type_reference = std::mem::take(child_types.get_mut(handle));
    crate::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
        symbols,
        child_types,
        machine.type_constraints,
        machine.type_parameters,
        &mut type_reference,
    );
    assign_type_value_expression_symbols(
        symbols,
        machine,
        parameters,
        state_symbol,
        expressions,
        child_types,
        &mut type_reference,
    );
    *child_types.get_mut(handle) = type_reference;
}

/*
    Re-assign symbols on a moved child type reference, then write it back —
    the tail every symbol-only reassign site repeats.
*/
pub(in crate::names) fn reassign_type_reference_symbols(
    symbols: &SymbolTable,
    child_types: &mut crate::source_resolved::types::TypeReferenceArena,
    type_constraints: &Arena<DomainConstraint>,
    local_type_parameters: &[crate::source_resolved::data::TypeParameter],
    handle: Handle<TypeReference>,
) {
    let mut type_reference = std::mem::take(child_types.get_mut(handle));
    crate::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
        symbols,
        child_types,
        type_constraints,
        local_type_parameters,
        &mut type_reference,
    );
    *child_types.get_mut(handle) = type_reference;
}

/// Resolve named const indices in the domain's own slots. Type indices and
/// already normalized values retain the selections made for their roles.
pub(in crate::names) fn assign_domain_index_values(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    domain_name: &DiagnosticName,
    arguments: arena::HandleSpan<TypeReference>,
    child_types: &mut crate::source_resolved::types::TypeReferenceArena,
    declaration_references: &[source_text::SourceSpan],
) {
    if arguments.is_empty() {
        return;
    }
    let crate::names::DomainMembership::Unique(domain) = crate::names::membership_domain_lookup(
        symbols,
        domain_name.as_str(),
        domain_name.source_span(),
    ) else {
        return;
    };
    let roles = machine.binder_roles.for_declaration(domain);
    for (handle, role) in arguments.handles().zip(roles) {
        let TypeReference::Named {
            symbol,
            name,
            supplied_operand_owner,
        } = child_types.get_mut(handle)
        else {
            continue;
        };
        if !name.is_source_backed() {
            continue;
        }
        match role {
            crate::names::scopes::BinderRole::Value => {
                let selected = if declaration_references.contains(&name.source_span()) {
                    Some(crate::names::lookup::top_level_symbol_for_source(
                        symbols,
                        SymbolKind::Const,
                        name,
                    ))
                } else if supplied_operand_owner.is_valid() {
                    machine
                        .supplied_scope(*supplied_operand_owner)
                        .and_then(|scope| resolve_index_subject(symbols, &scope, &[], name))
                } else {
                    resolve_index_subject(symbols, machine, parameters, name)
                };
                if let Some(selected) = selected {
                    *symbol = selected;
                }
            }
            role @ (crate::names::scopes::BinderRole::Callable
            | crate::names::scopes::BinderRole::Implementation) => {
                let selected = if declaration_references.contains(&name.source_span()) {
                    resolve_non_value_slot_argument(
                        symbols,
                        SymbolHandle::invalid(),
                        &[],
                        *role,
                        name,
                    )
                } else if supplied_operand_owner.is_valid() {
                    machine
                        .supplied_scope(*supplied_operand_owner)
                        .map(|scope| {
                            resolve_non_value_slot_argument(
                                symbols,
                                scope.symbol,
                                scope.type_parameters,
                                *role,
                                name,
                            )
                        })
                        .unwrap_or_default()
                } else {
                    resolve_non_value_slot_argument(
                        symbols,
                        machine.symbol,
                        machine.type_parameters,
                        *role,
                        name,
                    )
                };
                let selected = if *role == crate::names::scopes::BinderRole::Callable {
                    machine_declaration_for_type_slot(symbols, selected)
                } else {
                    selected
                };
                if selected.is_valid() {
                    *symbol = selected;
                }
            }
            crate::names::scopes::BinderRole::Type
            | crate::names::scopes::BinderRole::Declaration => {}
        }
    }
}

/*
    Type-bound indices use the declaration's value scope. Active payload
    binders precede enclosing generic names. A common descriptor synthesized
    from a value binder keeps that binder identity for application substitution;
    ordinary common fields still resolve through declaration lookup. Machine
    parameters and preceding locals retain their normal frontier. Namespace-headed
    paths select constants in the source's declaration scope: the preceding
    type-name pass cannot bind a constant in a value slot. Other namespace
    selections retain that pass's declaration identity.
*/
fn resolve_index_subject(
    symbols: &SymbolTable,
    machine: &MachineScope<'_>,
    parameters: &[StateParameter],
    name: &DiagnosticName,
) -> Option<SymbolHandle> {
    if !name.as_str().contains("::") {
        let (_, declared) = crate::names::paths::resolve_state_scoped_members(
            symbols,
            machine.symbol,
            SymbolHandle::invalid(),
            std::slice::from_ref(name),
            None,
        );
        let payload_subject = symbols.get(machine.symbol).kind == SymbolKind::Variant
            && declared.is_valid()
            && symbols.get(declared).kind == SymbolKind::Field
            && symbols.get(declared).parent == machine.symbol;
        let lexical = if payload_subject {
            declared
        } else {
            let frontier = lexical_value_head(machine, parameters, name.as_str(), false);
            if frontier.is_valid() {
                frontier
            } else {
                machine
                    .type_parameters
                    .iter()
                    .find(|parameter| parameter.name.as_str() == name.as_str())
                    .map(|parameter| parameter.symbol)
                    .unwrap_or_else(SymbolHandle::invalid)
            }
        };
        return Some(if lexical.is_valid() {
            lexical
        } else {
            declared
        });
    }
    let members = name
        .as_str()
        .split("::")
        .map(|member| DiagnosticName::from_str(member, name.source_span()))
        .collect::<Vec<_>>();
    let (head_name, suffix) = members.split_first()?;
    let (_, declared) = crate::names::paths::resolve_state_scoped_members(
        symbols,
        machine.symbol,
        SymbolHandle::invalid(),
        std::slice::from_ref(head_name),
        None,
    );
    let payload_subject = symbols.get(machine.symbol).kind == SymbolKind::Variant
        && declared.is_valid()
        && symbols.get(declared).kind == SymbolKind::Field
        && symbols.get(declared).parent == machine.symbol;
    let lexical = if payload_subject {
        declared
    } else {
        let frontier =
            lexical_value_head(machine, parameters, head_name.as_str(), !suffix.is_empty());
        if frontier.is_valid() {
            frontier
        } else {
            machine
                .type_parameters
                .iter()
                .find(|parameter| parameter.name.as_str() == head_name.as_str())
                .map(|parameter| parameter.symbol)
                .unwrap_or_else(SymbolHandle::invalid)
        }
    };
    if lexical.is_valid() {
        return Some(
            crate::names::paths::resolve_path_members_from_head(symbols, lexical, suffix)
                .last()
                .copied()
                .unwrap_or_else(SymbolHandle::invalid),
        );
    }
    if suffix.is_empty() {
        return Some(declared);
    }
    if declared.is_valid()
        && !matches!(
            symbols.get(declared).kind,
            SymbolKind::Module
                | SymbolKind::Data
                | SymbolKind::Machine
                | SymbolKind::Trait
                | SymbolKind::BuiltinType
        )
    {
        return Some(
            crate::names::paths::resolve_path_members_from_head(symbols, declared, suffix)
                .last()
                .copied()
                .unwrap_or_else(SymbolHandle::invalid),
        );
    }
    let selected = crate::names::targets::resolve_static_machine_argument_symbol(
        symbols,
        machine.symbol,
        &members,
        crate::names::scopes::BinderRole::Value,
    );
    (selected.is_valid()
        && matches!(
            symbols.get(selected).kind,
            SymbolKind::Const | SymbolKind::Variant
        ))
    .then_some(selected)
}

#[cfg(test)]
mod subject_binding_tests;

#[cfg(test)]
mod callable_slot_tests {
    use super::*;
    use crate::source_resolved::data::{
        MachineParameterContract, TypeParameter, TypeParameterKind,
    };
    use crate::source_resolved::types::TypeReferenceArena;
    use crate::source_symbols::SymbolTableBuilder;
    use source_text::SourceSpan;
    use symbols::SymbolNameRef;

    fn name(value: &str) -> DiagnosticName {
        DiagnosticName::from_str(value, SourceSpan::default())
    }

    #[test]
    fn callable_type_slots_select_machine_declarations_except_requirement_identities() {
        let mut builder = SymbolTableBuilder::default();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let roots = builder.insert_children(
            root,
            crate::source_symbols::builtin_type_symbols()
                .into_iter()
                .chain([
                    (SymbolKind::Machine, SymbolNameRef::Static("worker")),
                    (SymbolKind::Machine, SymbolNameRef::Static("u32")),
                    (SymbolKind::Trait, SymbolNameRef::Static("Callback")),
                ]),
        );
        let worker = roots.handle_at(symbols::BUILTIN_TYPE_COUNT as u32);
        let builtin_named_machine = roots.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 1);
        let callback_trait = roots.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 2);
        let worker_entry = builder
            .insert_children(
                worker,
                [(SymbolKind::State, SymbolNameRef::Static("entry"))],
            )
            .start();
        let _builtin_entry = builder
            .insert_children(
                builtin_named_machine,
                [(SymbolKind::State, SymbolNameRef::Static("entry"))],
            )
            .start();
        let callback_read = builder
            .insert_children(
                callback_trait,
                [(SymbolKind::State, SymbolNameRef::Static("read"))],
            )
            .start();
        let symbols = builder.finish();

        let formals = [
            TypeParameter {
                symbol: SymbolHandle::invalid(),
                name: name("M"),
                kind: TypeParameterKind::Machine {
                    contract: MachineParameterContract::Inferred,
                },
                ..Default::default()
            },
            TypeParameter {
                symbol: SymbolHandle::invalid(),
                name: name("BuiltinNamed"),
                kind: TypeParameterKind::Machine {
                    contract: MachineParameterContract::Inferred,
                },
                ..Default::default()
            },
            TypeParameter {
                symbol: SymbolHandle::invalid(),
                name: name("Req"),
                kind: TypeParameterKind::Machine {
                    contract: MachineParameterContract::RequirementIdentity,
                },
                ..Default::default()
            },
        ];

        let mut child_types = TypeReferenceArena::default();
        let args = child_types.insert_many([
            TypeReference::Named {
                supplied_operand_owner: Default::default(),
                symbol: SymbolHandle::invalid(),
                name: name("worker"),
            },
            TypeReference::Named {
                supplied_operand_owner: Default::default(),
                symbol: SymbolHandle::invalid(),
                name: name("u32"),
            },
            TypeReference::Named {
                supplied_operand_owner: Default::default(),
                symbol: SymbolHandle::invalid(),
                name: name("worker"),
            },
        ]);

        bind_named_slot_arguments(
            &symbols,
            SymbolHandle::invalid(),
            &[],
            &formals,
            &mut child_types,
            args,
            |_| None,
        );

        let bound: Vec<SymbolHandle> = child_types
            .span_or_empty(args)
            .iter()
            .map(|reference| match reference {
                TypeReference::Named { symbol, .. } => *symbol,
                other => panic!("expected named type reference, got {other:?}"),
            })
            .collect();
        assert_eq!(bound[0], worker);
        assert_eq!(bound[1], builtin_named_machine);
        assert_eq!(bound[2], worker_entry);
        assert_eq!(
            machine_declaration_for_type_slot(&symbols, callback_read),
            callback_read
        );
    }
}
