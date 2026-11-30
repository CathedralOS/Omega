/*
    Symbol assignment for call, transition and static-namespace targets.
    A call selects a source-visible declaration before the builtin roster, and
    compile-time machine and value arguments are stamped at their exact slots.
*/

mod calls {
    /*
        Calls select a source-visible declaration before the root builtin roster.
        A builtin is the receiverless default, not authority attached to a spelling:
        choosing it before an authored machine erased that machine's implementation
        and contracts during intrinsic normalization. Keep ambiguity distinct from
        absence so competing authored declarations cannot fall back to an intrinsic.
        The same callable family roster serves executable expressions, contracts,
        mathematical bodies and qualified namespaces. Selecting a mathematical
        declaration retains its identity; the calculus owns application formation.
    */

    use crate::declaration_selection::BuildOperation;
    use crate::source_symbols::{JoinedPath, SymbolLookup, SymbolTable};
    use symbols::{SymbolHandle, SymbolKind};

    use crate::resolution::names::lookup::{
        call_target_for_attached_data, child_symbol_by_kinds, diagnostic_path_source_span,
        top_level_symbol_by_kinds, top_level_symbol_for_source,
    };
    /*
        Callable declaration identity is independent of executable or proof use.
        Formation later decides whether the selected declaration can satisfy the
        demanded role; resolution must retain mathematical targets there as well.
    */
    pub(in crate::resolution::names) const SOURCE_CALL_KINDS: &[SymbolKind] = &[
        SymbolKind::Machine,
        SymbolKind::Operator,
        SymbolKind::Proposition,
        SymbolKind::MathematicalDefinition,
    ];

    use crate::resolution::names::scopes::{BinderRole, MachineScope};
    use crate::resolution::names::type_references::call_target_for_type_reference;
    use crate::source_resolved::data::TypeParameterKind;
    use crate::source_resolved::expression::StaticMachineArgument;
    use crate::source_resolved::statement::Statement;

    pub(in crate::resolution::names) fn resolve_call_target_symbol(
        machine: &MachineScope<'_>,
        parameters: &[crate::source_resolved::signature::StateParameter],
        has_receiver: bool,
        receiver_symbol: SymbolHandle,
        target: &crate::source_resolved::name::DiagnosticName,
        child_type_references: &arena::Arena<crate::source_resolved::types::TypeReference>,
        symbols: &SymbolTable,
    ) -> SymbolHandle {
        if has_receiver && receiver_symbol.is_valid() {
            if matches!(symbols.get(receiver_symbol).kind, SymbolKind::Local) {
                let Some(mut reference) =
                    machine
                        .prior_statements
                        .iter()
                        .find_map(|statement| match statement {
                            Statement::LocalData(local) if local.symbol == receiver_symbol => {
                                Some(&local.type_reference)
                            }
                            _ => None,
                        })
                else {
                    return SymbolHandle::invalid();
                };
                loop {
                    use crate::source_resolved::types::TypeReference;
                    reference = match reference {
                        TypeReference::Reference(reference) => {
                            child_type_references.get(reference.referee)
                        }
                        TypeReference::Constrained(constrained) => {
                            child_type_references.get(constrained.base_type)
                        }
                        TypeReference::FixedArray(_) | TypeReference::Slice(_) => {
                            return SymbolHandle::invalid();
                        }
                        _ => break,
                    };
                }
                return call_target_for_type_reference(
                    machine,
                    symbols,
                    child_type_references,
                    reference,
                    target,
                );
            }
            if let Some(field_type_reference) =
                machine.field_type_reference(symbols, receiver_symbol)
            {
                let symbol = call_target_for_type_reference(
                    machine,
                    symbols,
                    child_type_references,
                    field_type_reference,
                    target,
                );
                return symbol;
            }

            let receiver_kind = symbols.get(receiver_symbol).kind;
            if receiver_kind == SymbolKind::Module {
                /*
                    The same declaration the static pass selects. A child whose
                    stored name is only the leaf misses `machine kit::work`,
                    whose name is the qualified spelling and whose state is
                    `work`; asking that miss for `entry` was a third answer.
                */
                let qualified = format!(
                    "{}::{}",
                    symbols.display_path(receiver_symbol, "::"),
                    target.as_str()
                );
                let callable = symbols
                    .find_top_level_by_name_and_kinds_from_source(
                        &qualified,
                        SOURCE_CALL_KINDS,
                        target.source_span(),
                    )
                    .unwrap_or_else(SymbolHandle::invalid);
                match symbols.get(callable).kind {
                    SymbolKind::Machine => {
                        return machine_entry_symbol(symbols, callable, target.as_str());
                    }
                    SymbolKind::Operator
                    | SymbolKind::Proposition
                    | SymbolKind::MathematicalDefinition => {
                        return callable;
                    }
                    _ => return SymbolHandle::invalid(),
                }
            }
            // A typed static record keeps its Const binder. Select its
            // member from the exact declared schema just as for an ordinary
            // parameter; specialization supplies the record value later.
            if let Some(type_reference) = machine.type_parameters.iter().find_map(|parameter| {
                if parameter.symbol != receiver_symbol {
                    return None;
                }
                match &parameter.kind {
                    TypeParameterKind::Const { type_reference } => Some(type_reference),
                    _ => None,
                }
            }) {
                return call_target_for_type_reference(
                    machine,
                    symbols,
                    child_type_references,
                    type_reference,
                    target,
                );
            }
            if let Some(parameter) = parameters
                .iter()
                .find(|parameter| parameter.symbol == receiver_symbol)
            {
                let direct = call_target_for_type_reference(
                    machine,
                    symbols,
                    child_type_references,
                    &parameter.type_reference,
                    target,
                );
                if direct.is_valid() {
                    return direct;
                }
            }
            if matches!(receiver_kind, SymbolKind::BuiltinType) {
                return child_symbol_by_kinds(
                    symbols,
                    receiver_symbol,
                    &[SymbolKind::BuiltinFunction],
                    target.as_str(),
                );
            }
            if matches!(receiver_kind, SymbolKind::Data) {
                let target_symbol = machine.attached_call_target(symbols, receiver_symbol, target);
                if target_symbol.is_valid() {
                    return target_symbol;
                }
                if let Some(operator) = symbols
                    .lookup_signature_free_top_level_from_source_matching(
                        &format!(
                            "{}::{}",
                            symbols.display_path(receiver_symbol, "::"),
                            target.as_str()
                        ),
                        &[SymbolKind::Operator],
                        target.source_span(),
                        |_| true,
                    )
                    .unique()
                {
                    return operator;
                }
            }
            if matches!(receiver_kind, SymbolKind::Domain) {
                let owner = symbols.name(receiver_symbol);
                let direct = call_target_for_attached_data(
                    symbols,
                    owner,
                    target.as_str(),
                    target.source_span(),
                );
                if direct.is_valid() {
                    return direct;
                }
                if let Some(leaf) = owner.rsplit("::").next() {
                    let leaf = call_target_for_attached_data(
                        symbols,
                        leaf,
                        target.as_str(),
                        target.source_span(),
                    );
                    if leaf.is_valid() {
                        return leaf;
                    }
                }
            }
            if receiver_kind == SymbolKind::Machine {
                if receiver_symbol == machine.symbol && machine.attached_data_symbol.is_valid() {
                    let target_symbol =
                        machine.attached_call_target(symbols, machine.attached_data_symbol, target);
                    if target_symbol.is_valid() {
                        return target_symbol;
                    }
                }

                return SymbolHandle::invalid();
            }
            if matches!(
                receiver_kind,
                SymbolKind::Trait | SymbolKind::ConformanceParameter
            ) {
                return child_symbol_by_kinds(
                    symbols,
                    receiver_symbol,
                    &[SymbolKind::State],
                    target.as_str(),
                );
            }
        }

        if has_receiver {
            return SymbolHandle::invalid();
        }

        let generic_owner = if symbols.get(machine.symbol).kind == SymbolKind::Variant {
            symbols.get(machine.symbol).parent
        } else {
            machine.symbol
        };
        let parameter_target = machine
            .type_parameters
            .iter()
            .find(|parameter| {
                parameter.name.as_str() == target.as_str()
                    && matches!(
                        parameter.kind,
                        TypeParameterKind::Machine { .. } | TypeParameterKind::Proof { .. }
                    )
            })
            .map(|parameter| parameter.symbol)
            .unwrap_or_else(|| {
                child_symbol_by_kinds(
                    symbols,
                    generic_owner,
                    &[SymbolKind::MachineParameter],
                    target.as_str(),
                )
            });
        if parameter_target.is_valid() {
            return parameter_target;
        }

        let proposition_parameter = child_symbol_by_kinds(
            symbols,
            generic_owner,
            &[SymbolKind::PropositionParameter],
            target.as_str(),
        );
        if proposition_parameter.is_valid() {
            return proposition_parameter;
        }

        match crate::resolution::names::lookup::lexical_declaration_lookup(
            symbols,
            machine.symbol,
            target.as_str(),
            &[SymbolKind::Machine],
        ) {
            SymbolLookup::Unique(declaration) => {
                machine_entry_symbol(symbols, declaration, target.as_str())
            }
            SymbolLookup::Ambiguous { .. } => SymbolHandle::invalid(),
            SymbolLookup::NotFound => {
                let requirement = machine
                    .lexical_requirements
                    .select(symbols, target.as_str());
                if requirement.is_valid() {
                    requirement
                } else {
                    resolve_free_call_target_symbol(symbols, target)
                }
            }
        }
    }

    /*
        A visible authored callable shadows the outermost builtin. Ambiguity and
        a machine with no entry retain absence rather than selecting another kind.
    */
    pub(in crate::resolution::names) fn resolve_free_call_target_symbol(
        symbols: &SymbolTable,
        target: &crate::source_resolved::name::DiagnosticName,
    ) -> SymbolHandle {
        match symbols.lookup_top_level_by_name_and_kinds_from_source_matching(
            target.as_str(),
            SOURCE_CALL_KINDS,
            target.source_span(),
            |_| true,
        ) {
            SymbolLookup::Unique(declaration) => {
                if symbols.get(declaration).kind == SymbolKind::Machine {
                    machine_entry_symbol(symbols, declaration, target.as_str())
                } else {
                    declaration
                }
            }
            SymbolLookup::Ambiguous { .. } => SymbolHandle::invalid(),
            SymbolLookup::NotFound => {
                top_level_symbol_by_kinds(symbols, &[SymbolKind::BuiltinFunction], target.as_str())
            }
        }
    }

    /*
        The entry-state symbol of the free top-level machine named `target`, or
        invalid. A free machine's implicit entry state is named `entry` (the parser
        generates the name); explicit `entry foo` states are matched by the call
        target name first.
    */
    pub(in crate::resolution::names) fn resolve_free_machine_entry_state_symbol(
        symbols: &SymbolTable,
        target: &crate::source_resolved::name::DiagnosticName,
    ) -> SymbolHandle {
        let machine_symbol = top_level_symbol_for_source(symbols, SymbolKind::Machine, target);
        if !machine_symbol.is_valid() {
            return SymbolHandle::invalid();
        }

        machine_entry_symbol(symbols, machine_symbol, target.as_str())
    }

    pub(crate) fn machine_entry_symbol(
        symbols: &SymbolTable,
        machine_symbol: SymbolHandle,
        target: &str,
    ) -> SymbolHandle {
        crate::resolution::names::select_machine_entry(target, |name| {
            let state = child_symbol_by_kinds(symbols, machine_symbol, &[SymbolKind::State], name);
            state.is_valid().then_some(state)
        })
        .unwrap_or_else(SymbolHandle::invalid)
    }

    /*
        Resolve a compile-time static argument in the role of the binder it fills
        (`wiki/spec/language/modules.md#builtin-type-names`). A type binder reads
        a builtin or data type and a value binder reads a constant or named
        record; lexical binders and runtime subjects are the caller's, which
        knows their kinds.
        Otherwise the argument selects a declaration: a machine stands for its
        entry state (a free machine is spelled `work`, an attached one
        `Card::power`) and denotes no runtime value. Lookup never tries both
        roles to choose one: a spelling that is both a constant and a type
        selects nothing when the binder's role is unknown.
    */
    pub(in crate::resolution::names) fn resolve_static_machine_argument_symbol(
        symbols: &SymbolTable,
        machine_symbol: SymbolHandle,
        path: &[crate::source_resolved::name::DiagnosticName],
        role: BinderRole,
    ) -> SymbolHandle {
        let Some((target, owner)) = path.split_last() else {
            return SymbolHandle::invalid();
        };
        let reference = diagnostic_path_source_span(path);
        let rendered = if owner.is_empty() {
            target.as_str().to_owned()
        } else {
            format!("{}::{}", owner.joined_path(), target.as_str())
        };
        let top_level = |kinds: &[SymbolKind]| {
            symbols
                .find_top_level_by_name_and_kinds_from_source(&rendered, kinds, reference)
                .unwrap_or_else(SymbolHandle::invalid)
        };
        match role {
            BinderRole::Type => return top_level(&[SymbolKind::BuiltinType, SymbolKind::Data]),
            BinderRole::Value => {
                let named = top_level(&[SymbolKind::Const, SymbolKind::Conformance]);
                if named.is_valid() || owner.is_empty() {
                    return named;
                }
                let Some(data) = symbols.find_top_level_by_name_and_kinds_from_source(
                    &owner.joined_path(),
                    &[SymbolKind::Data],
                    diagnostic_path_source_span(owner),
                ) else {
                    return SymbolHandle::invalid();
                };
                return child_symbol_by_kinds(
                    symbols,
                    data,
                    &[SymbolKind::Variant],
                    target.as_str(),
                );
            }
            BinderRole::Implementation => {
                if owner.is_empty() {
                    let binding = child_symbol_by_kinds(
                        symbols,
                        machine_symbol,
                        &[SymbolKind::ConformanceParameter],
                        target.as_str(),
                    );
                    if binding.is_valid() {
                        return binding;
                    }
                }
                return top_level(&[SymbolKind::Conformance]);
            }
            BinderRole::Callable => {
                if owner.is_empty() {
                    let binding = child_symbol_by_kinds(
                        symbols,
                        machine_symbol,
                        &[SymbolKind::MachineParameter],
                        target.as_str(),
                    );
                    if binding.is_valid() {
                        return binding;
                    }
                    return match crate::resolution::names::lookup::lexical_declaration_lookup(
                        symbols,
                        machine_symbol,
                        target.as_str(),
                        &[SymbolKind::Machine],
                    ) {
                        SymbolLookup::Unique(declaration) => {
                            machine_entry_symbol(symbols, declaration, target.as_str())
                        }
                        SymbolLookup::Ambiguous { .. } => SymbolHandle::invalid(),
                        SymbolLookup::NotFound => {
                            resolve_free_machine_entry_state_symbol(symbols, target)
                        }
                    };
                }
                let machine = top_level(&[SymbolKind::Machine]);
                return if machine.is_valid() {
                    machine_entry_symbol(symbols, machine, target.as_str())
                } else {
                    machine
                };
            }
            BinderRole::Declaration => {}
        }
        if owner.is_empty() {
            for kind in [
                SymbolKind::TypeParameter,
                SymbolKind::MachineParameter,
                SymbolKind::ConformanceParameter,
            ] {
                let binding =
                    child_symbol_by_kinds(symbols, machine_symbol, &[kind], target.as_str());
                if binding.is_valid() {
                    return binding;
                }
            }
        }
        let conformance = top_level(&[SymbolKind::Conformance]);
        if conformance.is_valid() {
            return conformance;
        }
        match (
            top_level(&[SymbolKind::Const]),
            top_level(&[SymbolKind::BuiltinType, SymbolKind::Data]),
        ) {
            (constant, concrete_type) if constant.is_valid() && concrete_type.is_valid() => {
                return SymbolHandle::invalid();
            }
            (constant, _) if constant.is_valid() => return constant,
            (_, concrete_type) if concrete_type.is_valid() => return concrete_type,
            _ => {}
        }
        if owner.is_empty() {
            return match crate::resolution::names::lookup::lexical_declaration_lookup(
                symbols,
                machine_symbol,
                target.as_str(),
                &[SymbolKind::Machine],
            ) {
                SymbolLookup::Unique(declaration) => {
                    machine_entry_symbol(symbols, declaration, target.as_str())
                }
                SymbolLookup::Ambiguous { .. } => SymbolHandle::invalid(),
                SymbolLookup::NotFound => resolve_free_machine_entry_state_symbol(symbols, target),
            };
        }
        let machine = top_level(&[SymbolKind::Machine]);
        if machine.is_valid() {
            machine_entry_symbol(symbols, machine, target.as_str())
        } else {
            machine
        }
    }

    /*
        Stamp one static argument and every declaration-owned nested application.
        Nested application slots may be types, consts, or machines, so they use the
        proof-static resolver; their final category is checked against the selected
        declaration's own telescope after typed lowering.
    */
    pub(in crate::resolution::names) fn assign_static_argument_symbols(
        symbols: &SymbolTable,
        scope_symbol: SymbolHandle,
        lexical_parameters: &[crate::source_resolved::data::TypeParameter],
        argument: &mut StaticMachineArgument,
        proof_static: bool,
    ) {
        assign_static_argument_symbol(
            symbols,
            scope_symbol,
            lexical_parameters,
            argument,
            proof_static,
        );
        if let Some(application) = &mut argument.application {
            for nested in &mut application.arguments {
                assign_static_argument_symbols(
                    symbols,
                    scope_symbol,
                    lexical_parameters,
                    nested,
                    true,
                );
            }
        }
    }

    /// Bind one static operand in its exact lexical telescope. Context owners
    /// that also resolve structural type references walk their own typed operand
    /// graph; the ordinary recursive walker uses the same binding operation.
    /// A projection `TERM.member` names the constant `TERM` when one is in
    /// scope; a call in a body may instead name a local or formal
    /// (`assign_projected_value_symbol`). The receiving reader decides what
    /// the projection may cite.
    fn projected_constant(
        symbols: &SymbolTable,
        scope_symbol: SymbolHandle,
        argument: &mut StaticMachineArgument,
    ) {
        if argument.type_reference.is_valid() || argument.const_literal.is_some() {
            return;
        }
        let Some(projection) = &mut argument.evidence_projection else {
            return;
        };
        let term = resolve_static_machine_argument_symbol(
            symbols,
            scope_symbol,
            std::slice::from_ref(&projection.term),
            BinderRole::Value,
        );
        projection.term_symbol = if term.is_valid() && symbols.get(term).kind == SymbolKind::Const {
            term
        } else {
            SymbolHandle::invalid()
        };
    }

    pub(in crate::resolution::names) fn assign_static_argument_symbol(
        symbols: &SymbolTable,
        scope_symbol: SymbolHandle,
        lexical_parameters: &[crate::source_resolved::data::TypeParameter],
        argument: &mut StaticMachineArgument,
        proof_static: bool,
    ) {
        if argument.type_reference.is_valid()
            || argument.evidence_projection.is_some()
            || argument.const_literal.is_some()
        {
            argument.symbol = SymbolHandle::invalid();
            projected_constant(symbols, scope_symbol, argument);
        } else if let [name] = argument.path.as_ref()
            && let Some(parameter) = lexical_parameters
                .iter()
                .find(|parameter| parameter.name == *name)
        {
            argument.symbol = parameter.symbol;
        } else {
            argument.symbol = if proof_static {
                resolve_proposition_binder_argument_symbol(symbols, scope_symbol, &argument.path)
            } else {
                resolve_static_machine_argument_symbol(
                    symbols,
                    scope_symbol,
                    &argument.path,
                    BinderRole::Declaration,
                )
            };
        }
    }

    /*
        Read one static argument of a call in the role of the binder it fills.
        A type binder reads a type binder in scope, then a builtin or data type.
        A value binder reads a value binder in scope, then a parameter or local
        of `subjects` (the enclosing state, or invalid where no runtime value is
        in scope), then a constant or named record. A binding of the other
        role is never consulted: `const u16` cannot stand for the type `u16`,
        and the type never stands in for a missing value.
    */
    fn assign_role_argument_symbol(
        symbols: &SymbolTable,
        machine: &MachineScope<'_>,
        subjects: SymbolHandle,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        argument: &mut StaticMachineArgument,
        role: BinderRole,
    ) {
        if argument.type_reference.is_valid()
            || argument.evidence_projection.is_some()
            || argument.const_literal.is_some()
        {
            argument.symbol = SymbolHandle::invalid();
            if argument.type_reference.is_valid()
                && matches!(role, BinderRole::Callable | BinderRole::Implementation)
                && let crate::source_resolved::types::TypeReference::Named { symbol, name, .. } =
                    child_type_references.get_mut(argument.type_reference)
            {
                let selected =
                    crate::resolution::names::type_references::resolve_non_value_slot_argument(
                        symbols,
                        machine.symbol,
                        machine.type_parameters,
                        role,
                        name,
                    );
                if selected.is_valid() {
                    *symbol = selected;
                }
            }
            projected_constant(symbols, machine.symbol, argument);
            if matches!(role, BinderRole::Callable | BinderRole::Implementation) {
                assign_projected_value_symbol(symbols, machine, subjects, argument);
            }
        } else {
            let name = match argument.path.as_ref() {
                [name] => Some(name),
                _ => None,
            };
            let binder = name.and_then(|name| {
                machine.type_parameters.iter().find(|parameter| {
                    parameter.name == *name
                        && match role {
                            BinderRole::Type => {
                                crate::resolution::names::type_references::introduces_type(
                                    symbols,
                                    &parameter.kind,
                                )
                            }
                            BinderRole::Value => matches!(
                                parameter.kind,
                                TypeParameterKind::Const { .. }
                                    | TypeParameterKind::Value { .. }
                                    | TypeParameterKind::Implementation
                            ),
                            BinderRole::Implementation => matches!(
                                parameter.kind,
                                TypeParameterKind::Implementation | TypeParameterKind::Const { .. }
                            ),
                            BinderRole::Callable => matches!(
                                parameter.kind,
                                TypeParameterKind::Machine { .. } | TypeParameterKind::Proof { .. }
                            ),
                            BinderRole::Declaration => true,
                        }
                })
            });
            let subject = match (role, name) {
                (BinderRole::Value, Some(name))
                    if subjects.is_valid() && argument.application.is_none() =>
                {
                    child_symbol_by_kinds(
                        symbols,
                        subjects,
                        &[SymbolKind::Parameter, SymbolKind::Local],
                        name.as_str(),
                    )
                }
                _ => SymbolHandle::invalid(),
            };
            argument.symbol = match binder {
                Some(binder) => binder.symbol,
                None if subject.is_valid() => subject,
                None => resolve_static_machine_argument_symbol(
                    symbols,
                    machine.symbol,
                    &argument.path,
                    role,
                ),
            };
        }
        if let Some(application) = &mut argument.application {
            for nested in &mut application.arguments {
                assign_static_argument_symbols(
                    symbols,
                    machine.symbol,
                    machine.type_parameters,
                    nested,
                    true,
                );
            }
        }
    }

    /*
        Stamp one static argument of a call whose target is already selected:
        an argument filling a type or value binder reads in that role, and any
        other (a machine, implementation or proposition binder, a target whose
        telescope is unknown here, or a proof-position target) selects a
        declaration. `subjects` is the state whose runtime values a value
        argument may name, including the owning contract's explicit parameters.
    */
    #[allow(clippy::too_many_arguments)]
    pub(in crate::resolution::names) fn assign_call_static_argument_symbol(
        symbols: &SymbolTable,
        machine: &MachineScope<'_>,
        subjects: SymbolHandle,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        target_symbol: SymbolHandle,
        position: usize,
        argument: &mut StaticMachineArgument,
    ) {
        let proof_static = proof_static_call_target(symbols, target_symbol);
        let role = if proof_static {
            BinderRole::Declaration
        } else {
            machine.binder_roles.role(symbols, target_symbol, position)
        };
        if role != BinderRole::Declaration {
            assign_role_argument_symbol(
                symbols,
                machine,
                subjects,
                child_type_references,
                argument,
                role,
            );
            return;
        }
        assign_static_argument_symbols(
            symbols,
            machine.symbol,
            machine.type_parameters,
            argument,
            proof_static,
        );
        assign_projected_value_symbol(symbols, machine, subjects, argument);
        if !proof_static {
            assign_runtime_subject_argument_symbol(symbols, subjects, argument);
        }
    }

    /*
        `term.member` names a value of the call's own body before any
        constant of that name, as an ordinary value would: a local already in
        the lexical frontier, else a formal of the owning state. The receiving
        reader decides whether that value has one possible selection.
    */
    fn assign_projected_value_symbol(
        symbols: &SymbolTable,
        machine: &MachineScope<'_>,
        subjects: SymbolHandle,
        argument: &mut StaticMachineArgument,
    ) {
        let Some(projection) = &mut argument.evidence_projection else {
            return;
        };
        let name = projection.term.as_str();
        let value = machine
            .prior_statements
            .iter()
            .rev()
            .find_map(|statement| match statement {
                crate::source_resolved::statement::Statement::LocalData(local)
                    if local.name.as_str() == name =>
                {
                    Some(local.symbol)
                }
                _ => None,
            })
            .unwrap_or_else(|| {
                if subjects.is_valid() {
                    child_symbol_by_kinds(symbols, subjects, &[SymbolKind::Parameter], name)
                } else {
                    SymbolHandle::invalid()
                }
            });
        if value.is_valid() {
            projection.term_symbol = value;
        }
    }

    /*
        Stamp one single-segment static argument naming a value-scope subject: a
        state parameter or a `let` local of the enclosing state. Runtime-capable
        `Value` binders accept such subjects as ordinary runtime arguments, so the
        name resolves like an executable `Name` instead of remaining an unresolved
        declaration selection. This runs only after the declaration resolver above
        has failed: a same-named declaration keeps its static identity.
    */
    pub(in crate::resolution::names) fn assign_runtime_subject_argument_symbol(
        symbols: &SymbolTable,
        state_symbol: SymbolHandle,
        argument: &mut StaticMachineArgument,
    ) {
        if argument.type_reference.is_valid()
            || argument.symbol.is_valid()
            || argument.application.is_some()
            || argument.evidence_projection.is_some()
            || argument.const_literal.is_some()
            || !state_symbol.is_valid()
        {
            return;
        }
        let [name] = argument.path.as_ref() else {
            return;
        };
        argument.symbol = child_symbol_by_kinds(
            symbols,
            state_symbol,
            &[SymbolKind::Parameter, SymbolKind::Local],
            name.as_str(),
        );
    }

    /*
        Whether a call target names a proof-position declaration: propositions,
        their binders, and mathematical definitions take proof-static operands
        rather than executable static-machine arguments.
    */
    pub(in crate::resolution::names) fn proof_static_call_target(
        symbols: &SymbolTable,
        target_symbol: SymbolHandle,
    ) -> bool {
        target_symbol.is_valid()
            && matches!(
                symbols.get(target_symbol).kind,
                SymbolKind::Proposition
                    | SymbolKind::PropositionParameter
                    | SymbolKind::MathematicalDefinition
            )
    }

    /*
        Route every machine argument of one call through the operand route its
        already-selected target implies: build-operation operands take their own
        exact declaration resolvers, and the rest read by the role of the binder
        they fill (`assign_call_static_argument_symbol`). Body expression calls
        and statement calls share this one owner.
    */
    #[allow(clippy::too_many_arguments)]
    pub(in crate::resolution::names) fn assign_call_machine_argument_symbols(
        symbols: &SymbolTable,
        machine: &crate::resolution::names::scopes::MachineScope<'_>,
        state_symbol: SymbolHandle,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        target: &crate::source_resolved::name::DiagnosticName,
        target_symbol: SymbolHandle,
        has_receiver: bool,
        machine_arguments: &mut [StaticMachineArgument],
    ) {
        let operand_route = build_operand_route(symbols, target, target_symbol);
        let layout_query = language_core::data_layout_queries::is_data_layout_query_spelling(
            target.as_str(),
            target_symbol.is_valid(),
            has_receiver,
        );
        for (index, argument) in machine_arguments.iter_mut().enumerate() {
            match operand_route {
                Some(BuildOperation::ProviderReadiness | BuildOperation::ServiceDescription)
                    if index == 0 =>
                {
                    let mut application = argument.application.take();
                    assign_provider_selection_argument_symbol(symbols, argument, true);
                    if let Some(application) = &mut application {
                        for operand in &mut application.arguments {
                            assign_static_argument_symbols(
                                symbols,
                                machine.symbol,
                                machine.type_parameters,
                                operand,
                                true,
                            );
                        }
                    }
                    argument.application = application;
                }
                Some(BuildOperation::TestGroupRegistration) => {
                    assign_build_requirement_argument_symbol(symbols, argument);
                }
                Some(BuildOperation::RepresentationSelection) => {
                    assign_representation_selection_argument_symbol(symbols, argument, index == 0);
                }
                Some(operation) => assign_provider_selection_argument_symbol(
                    symbols,
                    argument,
                    matches!(
                        operation,
                        BuildOperation::ProviderSelection
                            | BuildOperation::ProviderExport
                            | BuildOperation::ProviderReadiness
                            | BuildOperation::BoundaryAcceptance
                    ) && index == 0,
                ),
                None if layout_query && index == 0 => {
                    assign_role_argument_symbol(
                        symbols,
                        machine,
                        state_symbol,
                        child_type_references,
                        argument,
                        BinderRole::Type,
                    );
                    if !argument.symbol.is_valid() && !argument.path.is_empty() {
                        // Retain a wrong-kind declaration for the query's diagnostic.
                        let declaration = resolve_static_machine_argument_symbol(
                            symbols,
                            machine.symbol,
                            &argument.path,
                            BinderRole::Declaration,
                        );
                        if declaration.is_valid()
                            && symbols.get(declaration).kind != SymbolKind::TypeParameter
                        {
                            argument.symbol = declaration;
                        }
                    }
                }
                None => assign_call_static_argument_symbol(
                    symbols,
                    machine,
                    state_symbol,
                    child_type_references,
                    target_symbol,
                    index,
                    argument,
                ),
            }
        }
    }

    // Module calls are normalized before their operands are bound. A
    // qualified Build call still uses the declaration roles of its operation.
    fn build_operand_route(
        symbols: &SymbolTable,
        target: &crate::source_resolved::name::DiagnosticName,
        target_symbol: SymbolHandle,
    ) -> Option<BuildOperation> {
        if target_symbol.is_valid() {
            return None;
        }
        let spelling = target.as_str();
        let (qualifier, operation) = spelling
            .rsplit_once("::")
            .map_or((None, spelling), |(qualifier, name)| {
                (Some(qualifier), name)
            });
        let operation = BuildOperation::from_call_target(operation)
            .filter(|operation| operation.has_designated_operands())?;
        if let Some(qualifier) = qualifier {
            let namespace = symbols.find_top_level_by_name_and_kinds_from_source(
                qualifier,
                &[SymbolKind::Module],
                target.source_span(),
            )?;
            if symbols.name(namespace) != "Build" || !symbols.is_build_prelude_symbol(namespace) {
                return None;
            }
        }
        Some(operation)
    }

    /*
        A bound selection argument (already carrying a type reference, evidence,
        const, or application payload) takes no symbol; unbound ones render their
        qualified path for name resolution.
    */
    fn selection_argument_rendered_path(argument: &mut StaticMachineArgument) -> Option<String> {
        if argument.type_reference.is_valid()
            || argument.evidence_projection.is_some()
            || argument.const_literal.is_some()
            || argument.application.is_some()
        {
            argument.symbol = SymbolHandle::invalid();
            return None;
        }
        Some(argument.path.joined_path())
    }

    /*
        Build operands follow ordinary name resolution (modules spec,
        "Resolution"): a unique source-scoped answer wins, and an ambiguous one
        refuses instead of letting root-roster order choose. Only a qualified
        member path the top-level lookup cannot answer, such as a requirement
        `Clock::now` beneath its boundary trait, walks to a descendant. That walk
        starts from every same-named root declaration the reference's file may
        select (its own, its module's, or one it imported), and two such
        starting points that both reach a matching member are ambiguous too.
    */
    fn selection_symbol(
        symbols: &SymbolTable,
        argument: &StaticMachineArgument,
        kinds: &[SymbolKind],
        lookup: SymbolLookup,
    ) -> SymbolHandle {
        match lookup {
            SymbolLookup::Unique(symbol) => symbol,
            SymbolLookup::Ambiguous { .. } => SymbolHandle::invalid(),
            SymbolLookup::NotFound => descendant_selection_symbol(symbols, argument, kinds),
        }
    }

    fn descendant_selection_symbol(
        symbols: &SymbolTable,
        argument: &StaticMachineArgument,
        kinds: &[SymbolKind],
    ) -> SymbolHandle {
        let (Some(head), Some(member)) = (argument.path.first(), argument.path.last()) else {
            return SymbolHandle::invalid();
        };
        if argument.path.len() < 2 {
            return SymbolHandle::invalid();
        }
        let reference = member.source_span();
        let head_reference = head.source_span();
        let mut found = symbols
            .top_level_candidates_from_source(
                head.as_str(),
                &[
                    SymbolKind::Data,
                    SymbolKind::Machine,
                    SymbolKind::Trait,
                    SymbolKind::Conformance,
                    SymbolKind::TypeAlias,
                    SymbolKind::Module,
                ],
                head_reference,
            )
            .into_iter()
            .filter_map(|root| {
                symbols.find_descendant_by_path(
                    root,
                    argument.path.iter().skip(1).map(|name| name.as_str()),
                )
            })
            .filter(|symbol| kinds.contains(&symbols.get(*symbol).kind))
            .filter(|symbol| symbols.source_reference_can_see_symbol(reference, *symbol));
        let Some(first) = found.next() else {
            return SymbolHandle::invalid();
        };
        if found.any(|other| other != first) {
            return SymbolHandle::invalid();
        }
        first
    }

    /*
        Resolve a provider-selection operand as an exact declaration, not an
        executable static machine. The subject may name a boundary trait, top-level
        requirement or operator family; the provider may name data or a named map.
        Both lexical and qualified resolution preserve that declaration category.
        Harvesting validates the resolved declaration after typed lowering.
    */
    pub(in crate::resolution::names) fn assign_provider_selection_argument_symbol(
        symbols: &SymbolTable,
        argument: &mut StaticMachineArgument,
        allow_operator_family: bool,
    ) {
        let Some(rendered) = selection_argument_rendered_path(argument) else {
            return;
        };
        let kinds: &[SymbolKind] = if allow_operator_family {
            &[
                SymbolKind::Trait,
                SymbolKind::Machine,
                SymbolKind::Operator,
                SymbolKind::Data,
                SymbolKind::BuiltinType,
            ]
        } else {
            &[
                SymbolKind::Trait,
                SymbolKind::Operator,
                SymbolKind::Data,
                SymbolKind::Conformance,
                SymbolKind::BuiltinType,
            ]
        };
        let Some(name) = argument.path.last() else {
            argument.symbol = SymbolHandle::invalid();
            return;
        };
        let reference = name.source_span();
        let lookup = symbols.lookup_top_level_by_name_and_kinds_from_source_matching(
            &rendered,
            kinds,
            reference,
            |_| true,
        );
        // An overloaded operator family is several same-path declarations;
        // its own resolver decides whether they form one family.
        let family = (allow_operator_family && !matches!(lookup, SymbolLookup::Unique(_)))
            .then(|| {
                symbols.find_top_level_declaration_or_operator_family_from_source(
                    &rendered, kinds, reference,
                )
            })
            .flatten();
        argument.symbol = match family {
            Some(family) => family,
            None => selection_symbol(symbols, argument, kinds, lookup),
        };
    }

    /*
        A test group names its exact requirement and may supply an adapter.
        Both operands use the Build occurrence’s visibility.
    */
    pub(in crate::resolution::names) fn assign_build_requirement_argument_symbol(
        symbols: &SymbolTable,
        argument: &mut StaticMachineArgument,
    ) {
        let Some(rendered) = selection_argument_rendered_path(argument) else {
            return;
        };
        let kinds = &[SymbolKind::State, SymbolKind::Machine];
        let Some(name) = argument.path.last() else {
            argument.symbol = SymbolHandle::invalid();
            return;
        };
        let lookup = symbols.lookup_top_level_by_name_and_kinds_from_source_matching(
            &rendered,
            kinds,
            name.source_span(),
            |_| true,
        );
        argument.symbol = selection_symbol(symbols, argument, kinds, lookup);
    }

    /*
        Resolve `Build::select_representation` arguments as declaration identity,
        not as executable static machines.
    */
    pub(in crate::resolution::names) fn assign_representation_selection_argument_symbol(
        symbols: &SymbolTable,
        argument: &mut StaticMachineArgument,
        opaque_argument: bool,
    ) {
        let Some(rendered) = selection_argument_rendered_path(argument) else {
            return;
        };
        let kinds = if opaque_argument {
            &[SymbolKind::Data][..]
        } else {
            &[SymbolKind::Conformance][..]
        };
        let candidates = symbols
            .symbols()
            .nodes()
            .iter()
            .filter(|(handle, _)| kinds.contains(&symbols.get(*handle).kind))
            .map(|(handle, _)| (handle, true))
            .collect::<Vec<_>>();
        argument.symbol = argument
            .path
            .last()
            .and_then(|name| {
                symbols.find_product_declaration_from_source(
                    &rendered,
                    name.source_span(),
                    candidates,
                )
            })
            .unwrap_or_else(SymbolHandle::invalid);
    }

    /*
        Resolve a proof-static proposition-family binder argument. Unlike an
        executable call's machine selection, proposition arguments may name a
        lexical type/const binder, a concrete type, or a machine identity. The
        proposition declaration's typed telescope performs the final category
        check.
    */
    pub(in crate::resolution::names) fn resolve_proposition_binder_argument_symbol(
        symbols: &SymbolTable,
        scope_symbol: SymbolHandle,
        path: &[crate::source_resolved::name::DiagnosticName],
    ) -> SymbolHandle {
        let [target] = path else {
            return resolve_static_machine_argument_symbol(
                symbols,
                scope_symbol,
                path,
                BinderRole::Declaration,
            );
        };
        let mut lexical_scope = scope_symbol;
        while lexical_scope.is_valid() {
            let lexical = child_symbol_by_kinds(
                symbols,
                lexical_scope,
                &[
                    SymbolKind::TypeParameter,
                    SymbolKind::MachineParameter,
                    SymbolKind::PropositionMachineParameter,
                ],
                target.as_str(),
            );
            if lexical.is_valid() {
                return lexical;
            }
            lexical_scope = symbols.get(lexical_scope).parent;
        }
        let concrete_type = symbols
            .find_top_level_by_name_and_kinds_from_source(
                target.as_str(),
                &[SymbolKind::BuiltinType, SymbolKind::Data],
                target.source_span(),
            )
            .unwrap_or_else(SymbolHandle::invalid);
        if concrete_type.is_valid() {
            return concrete_type;
        }
        resolve_static_machine_argument_symbol(symbols, scope_symbol, path, BinderRole::Declaration)
    }
}
mod static_namespaces {
    /*
        Source-certified static namespaces for every invocation carrier.

        Ordinary expressions, statement calls and terminal targets share declaration
        selection, lexical shadowing and receiver erasure. Qualification retains its
        source authority and selected callable; it contributes no runtime argument.
    */

    use crate::resolution::names::{
        lookup,
        qualified_calls::{StaticCallPrefix, static_call_prefix},
    };
    use crate::source_resolved::data::TypeParameter;
    use crate::source_resolved::expression::{ExpressionHandle, ExpressionNode, ExpressionTable};
    use crate::source_resolved::name::DiagnosticName;
    use symbols::{SymbolHandle, SymbolKind};

    /*
        Resolve an authored static path through ordinary source-owned selection.
        A package alias need not have a Module symbol: its loader-certified import
        already selects the exact declaration owner. A machine stands for the
        state `machine_entry_symbol` selects: the child spelled like the call
        when one exists, and `entry` otherwise. An unresolved member still
        claims the call with an invalid target so later passes see a selection,
        not a spelling.
        Every invocation carrier applies this one law: keeping the
        lookup in one place is what stops the two carriers from drifting apart.
    */
    fn static_call_target(
        symbols: &crate::source_symbols::SymbolTable,
        receiver_name: &str,
        name: &str,
        reference: source_text::SourceSpan,
        lexical_head: SymbolHandle,
    ) -> Option<SymbolHandle> {
        // A leaf import selects the whole callable without exposing its
        // module as a bare name. Use that same source-owned selection for
        // every call form, without choosing among an ambiguous family.
        let candidates =
            symbols.top_level_candidates_from_source(name, super::SOURCE_CALL_KINDS, reference);
        // A root-owned qualified declaration need not introduce a separate
        // value or module for its written prefix. The source-visible complete
        // callable path supplies its static selection, including a root header.
        // A conformance-owned body keeps its selected-call owner; its source
        // namespace cannot replace that public route.
        let declared_owner = candidates.first().and_then(|first| {
            let owner = symbols.namespace_parent(*first);
            (owner.is_valid()
                && matches!(
                    symbols.get(owner).kind,
                    SymbolKind::Module | SymbolKind::Root
                )
                && candidates.iter().all(|candidate| {
                    !symbols.get(*candidate).declaration_owner.is_valid()
                        && symbols.namespace_parent(*candidate) == owner
                }))
            .then_some(owner)
        });
        let namespace = symbols.find_top_level_by_name_and_kinds_from_source(
            receiver_name,
            &[SymbolKind::Module],
            reference,
        );
        if !namespace.is_some_and(|symbol| symbols.get(symbol).kind == SymbolKind::Module)
            && declared_owner.is_none()
        {
            // A source-free qualified operation has a declaration too. Only an
            // unbound namespace may reach that default; visible authored owners
            // retain their ordinary selection and never acquire builtin custody.
            if !lexical_head.is_valid()
                && symbols::BuiltinFunction::from_name(name)
                    .is_some_and(symbols::BuiltinFunction::is_source_special_form)
            {
                return Some(super::calls::resolve_free_call_target_symbol(
                    symbols,
                    &DiagnosticName::from_str(name, reference),
                ));
            }
            return None;
        }
        Some(
            candidates
                .first()
                .copied()
                .filter(|first| candidates.iter().all(|candidate| candidate == first))
                .map(|symbol| {
                    if symbols.get(symbol).kind == SymbolKind::Machine {
                        let call_target = name
                            .strip_prefix(receiver_name)
                            .and_then(|suffix| suffix.strip_prefix("::"))
                            .unwrap_or(name);
                        super::calls::machine_entry_symbol(symbols, symbol, call_target)
                    } else {
                        symbol
                    }
                })
                .unwrap_or_else(SymbolHandle::invalid),
        )
    }

    // Resolve only after the receiver's ordinary lexical visit. An unresolved
    // receiver before that visit might still be a parameter or local, so a
    // declaration-wide pass cannot safely erase it.
    pub(in crate::resolution::names) fn normalize_expression_module_call(
        symbols: &crate::source_symbols::SymbolTable,
        binders: &[TypeParameter],
        expressions: &mut ExpressionTable,
        expression: ExpressionHandle,
    ) -> Option<SymbolHandle> {
        use crate::source_symbols::JoinedPath;
        let ExpressionNode::Call(call) = expressions.expression(expression) else {
            return None;
        };
        if !call.target_is_static || !call.receiver.is_valid() {
            return None;
        }
        let receiver_handle = call.receiver;
        let ExpressionNode::Name(path) = expressions.expression(call.receiver) else {
            return None;
        };
        if path.static_application.is_valid() {
            return None;
        }
        let path = *path;
        let receiver = expressions.name_path_members(path.members);
        match static_call_prefix(symbols, binders, receiver, path.head_symbol) {
            StaticCallPrefix::Namespace => {}
            StaticCallPrefix::KeepReceiver => return None,
            StaticCallPrefix::Owner(owner) => {
                expressions.set_name_path_member_symbol_at_offset(path.member_symbols, 0, owner);
                if let ExpressionNode::Name(path) = expressions.expression_mut(receiver_handle) {
                    path.head_symbol = owner;
                    path.symbol = owner;
                }
                expressions.set_unresolved_name(receiver_handle, Default::default());
                return None;
            }
        }
        if receiver.is_empty() {
            return None;
        }
        let receiver_name = receiver.joined_path();
        let mut reference = lookup::diagnostic_path_source_span(receiver);
        if reference.source_id == call.target.source_span().source_id {
            reference.span.end = call.target.source_span().span.end;
        }
        let name = format!("{receiver_name}::{}", call.target.as_str());
        let selected =
            static_call_target(symbols, &receiver_name, &name, reference, path.head_symbol)?;
        let mut prefix = String::new();
        for offset in 0..receiver.len() {
            if !prefix.is_empty() {
                prefix.push_str("::");
            }
            prefix.push_str(expressions.name_path_members(path.members)[offset].as_str());
            let module = symbols
                .find_top_level_by_name_and_kinds_from_source(
                    &prefix,
                    &[SymbolKind::Module],
                    reference,
                )
                .unwrap_or_default();
            expressions.set_name_path_member_symbol_at_offset(
                path.member_symbols,
                offset as u32,
                module,
            );
        }
        // The proven static qualifier is no longer a value operand. Retain its
        // scoped lookup outcome on the whole call, not as a missing value read
        // on the detached receiver (a leaf import need not expose that module).
        expressions.set_unresolved_name(receiver_handle, Default::default());
        if let ExpressionNode::Call(call) = expressions.expression_mut(expression) {
            call.receiver = ExpressionHandle::invalid();
            call.target = DiagnosticName::from_str(&name, reference);
            call.target_symbol = selected;
        }
        Some(selected)
    }

    pub(in crate::resolution::names) fn normalize_statement_module_call(
        symbols: &crate::source_symbols::SymbolTable,
        binders: &[TypeParameter],
        members: &arena::Arena<DiagnosticName>,
        call: &mut crate::source_resolved::statement::Call,
    ) -> Option<SymbolHandle> {
        use crate::source_symbols::JoinedPath;
        if !call.target_is_static || call.receiver.is_empty() {
            return None;
        }
        let receiver = members.span_or_empty(call.receiver);
        match static_call_prefix(symbols, binders, receiver, call.receiver_root_symbol) {
            StaticCallPrefix::Namespace => {}
            StaticCallPrefix::KeepReceiver => return None,
            StaticCallPrefix::Owner(owner) => {
                call.receiver_root_symbol = owner;
                call.receiver_symbol = owner;
                return None;
            }
        }
        let receiver_name = receiver.joined_path();
        let mut reference = lookup::diagnostic_path_source_span(receiver);
        if reference.source_id == call.target.source_span().source_id {
            reference.span.end = call.target.source_span().span.end;
        }
        let name = format!("{receiver_name}::{}", call.target.as_str());
        let selected = static_call_target(
            symbols,
            &receiver_name,
            &name,
            reference,
            call.receiver_root_symbol,
        )?;
        call.receiver = arena::HandleSpan::empty();
        call.receiver_symbol = SymbolHandle::invalid();
        call.receiver_root_symbol = SymbolHandle::invalid();
        call.target = DiagnosticName::from_str(&name, reference);
        call.target_symbol = selected;
        Some(selected)
    }

    /*
        Static qualification is settled before typed call construction. Keep the
        original authored occurrence and source span; the runtime path has only its
        selected callable coordinate, just as an ordinary normalized call does.
    */
    pub(in crate::resolution::names) fn normalize_terminal_namespace(
        symbols: &crate::source_symbols::SymbolTable,
        binders: &[TypeParameter],
        members: &mut arena::Arena<DiagnosticName>,
        named: &mut crate::source_resolved::statement::NamedTransitionTarget,
    ) -> bool {
        use crate::source_symbols::JoinedPath;
        let path = members.span_or_empty(named.path);
        let Some((target, receiver)) = path
            .split_last()
            .filter(|(_, receiver)| !receiver.is_empty())
        else {
            return false;
        };
        match static_call_prefix(symbols, binders, receiver, named.head_symbol) {
            StaticCallPrefix::Namespace => {}
            StaticCallPrefix::KeepReceiver => return false,
            StaticCallPrefix::Owner(owner) => {
                named.receiver_symbol = owner;
                named.head_symbol = owner;
                return false;
            }
        }
        let receiver_name = receiver.joined_path();
        let reference = lookup::diagnostic_path_source_span(path);
        let name = format!("{receiver_name}::{}", target.as_str());
        let Some(selected) =
            static_call_target(symbols, &receiver_name, &name, reference, named.head_symbol)
        else {
            return false;
        };
        let invocation = super::transitions::terminal_call_target(symbols, selected);
        let mut canonical = arena::HandleSpan::empty();
        members.append_to_span(&mut canonical, DiagnosticName::from_str(&name, reference));
        named.path = canonical;
        named.symbol = invocation;
        named.head_symbol = invocation;
        named.receiver_symbol = SymbolHandle::invalid();
        true
    }
}
mod transitions {
    use crate::source_symbols::SymbolTable;
    use arena::Arena;
    use symbols::{SymbolHandle, SymbolKind};

    use crate::resolution::names::expressions::{
        assign_expression_span_symbols, assign_statement_expression_symbols,
    };
    use crate::resolution::names::paths::resolve_lexical_members;
    use crate::resolution::names::scopes::MachineScope;

    pub(in crate::resolution::names) fn assign_transition_target_symbols(
        machine: &MachineScope<'_>,
        parameters: &[crate::source_resolved::signature::StateParameter],
        state_symbol: SymbolHandle,
        expression_table: &mut crate::source_resolved::expression::ExpressionTable,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        statement_path_members: &mut Arena<crate::source_resolved::name::DiagnosticName>,
        target: &mut crate::source_resolved::statement::TransitionTarget,
        symbols: &SymbolTable,
    ) {
        let crate::source_resolved::statement::TransitionTarget::Named(named) = target else {
            if let crate::source_resolved::statement::TransitionTarget::Value(expression) = target {
                assign_statement_expression_symbols(
                    symbols,
                    machine,
                    parameters,
                    state_symbol,
                    expression_table,
                    child_type_references,
                    *expression,
                );
            }
            return;
        };

        assign_statement_expression_symbols(
            symbols,
            machine,
            parameters,
            state_symbol,
            expression_table,
            child_type_references,
            named.callee,
        );
        if crate::source_resolved::callable_values::callee_uses_value_binding(
            symbols,
            expression_table,
            named.callee,
        ) && let Some(member) = statement_path_members.span_or_empty(named.path).last()
        {
            let expression =
                terminal_call_expression(expression_table, named, member, Default::default());
            *target = crate::source_resolved::statement::TransitionTarget::Value(expression);
            assign_statement_expression_symbols(
                symbols,
                machine,
                parameters,
                state_symbol,
                expression_table,
                child_type_references,
                expression,
            );
            return;
        }

        named.receiver_symbol = SymbolHandle::invalid();
        named.head_symbol = SymbolHandle::invalid();
        named.symbol = SymbolHandle::invalid();
        assign_expression_span_symbols(
            symbols,
            machine,
            parameters,
            state_symbol,
            expression_table,
            child_type_references,
            named.arguments,
        );

        let path = statement_path_members.span_or_empty(named.path);
        let target_name = path.last().cloned();
        named.unresolved_name = if let Some((target, receiver)) = path.split_last() {
            crate::resolution::names::expressions::unresolved_call_name(
                symbols, machine, parameters, receiver, target,
            )
        } else {
            Default::default()
        };

        if path.len() == 1
            && let Some(target_name) = target_name.as_ref()
        {
            let target_symbol = super::calls::resolve_call_target_symbol(
                machine,
                parameters,
                false,
                SymbolHandle::invalid(),
                target_name,
                child_type_references,
                symbols,
            );
            if target_symbol.is_valid() {
                let invocation = terminal_call_target(symbols, target_symbol);
                named.head_symbol = invocation;
                named.symbol = invocation;
                return;
            }
        }

        let (head_symbol, symbol) = resolve_lexical_members(symbols, machine, parameters, path);
        named.head_symbol = head_symbol;
        if path.len() >= 2 {
            let (receiver_head, receiver) =
                resolve_lexical_members(symbols, machine, parameters, &path[..path.len() - 1]);
            named.head_symbol = receiver_head;
            named.receiver_symbol = receiver;
            if super::static_namespaces::normalize_terminal_namespace(
                symbols,
                machine.type_parameters,
                statement_path_members,
                named,
            ) {
                return;
            }
            if let Some(leaf) = target_name.as_ref() {
                if named.receiver_symbol.is_valid()
                    && symbols.get(named.receiver_symbol).kind == symbols::SymbolKind::Conformance
                    && let [prefix, _] = statement_path_members.span_or_empty(named.path)
                {
                    // A named implementation selects a public requirement and its map.
                    // Keep the ordinary call expression so preparation captures that map
                    // and invocation checks the same contract as in any value.
                    use crate::source_resolved::expression::{ExpressionNode, TableNamePath};
                    let mut members = Default::default();
                    expression_table.push_name_path_member(&mut members, prefix.clone());
                    let member_symbols = expression_table.reserve_name_path_member_symbols(1);
                    expression_table.set_name_path_member_symbol_at_offset(
                        member_symbols,
                        0,
                        named.receiver_symbol,
                    );
                    let selected =
                        expression_table.insert(ExpressionNode::Name(TableNamePath::new(
                            members,
                            member_symbols,
                            named.head_symbol,
                            named.receiver_symbol,
                        )));
                    expression_table.set_source_span(selected, prefix.source_span());
                    let expression =
                        terminal_call_expression(expression_table, named, leaf, selected);
                    *target =
                        crate::source_resolved::statement::TransitionTarget::Value(expression);
                    assign_statement_expression_symbols(
                        symbols,
                        machine,
                        parameters,
                        state_symbol,
                        expression_table,
                        child_type_references,
                        expression,
                    );
                    return;
                }
                let selected = super::calls::resolve_call_target_symbol(
                    machine,
                    parameters,
                    true,
                    named.receiver_symbol,
                    leaf,
                    child_type_references,
                    symbols,
                );
                if selected.is_valid() {
                    named.symbol = terminal_call_target(symbols, selected);
                    return;
                }
            }
        }
        let body_coordinate = symbols.get(symbol).kind == SymbolKind::State
            && symbols.get(symbols.get(symbol).parent).kind == SymbolKind::Machine;
        if symbol.is_valid() && !body_coordinate {
            named.symbol = symbol;
            return;
        }
        if body_coordinate && named.head_symbol == symbol {
            named.head_symbol = SymbolHandle::invalid();
        }
    }

    /// Stored callable and named implementation invocations forward their
    /// results from a transition arm through the ordinary call representation.
    fn terminal_call_expression(
        expressions: &mut crate::source_resolved::expression::ExpressionTable,
        named: &mut crate::source_resolved::statement::NamedTransitionTarget,
        name: &crate::source_resolved::name::DiagnosticName,
        receiver: crate::source_resolved::expression::ExpressionHandle,
    ) -> crate::source_resolved::expression::ExpressionHandle {
        use crate::source_resolved::expression::{ExpressionNode, TableCallExpression};

        let expression = expressions.insert(ExpressionNode::Call(TableCallExpression {
            callee: named.callee,
            target_is_static: true,
            authored_call_binding: None,
            receiver,
            target_symbol: SymbolHandle::invalid(),
            callback_result_relation: SymbolHandle::invalid(),
            target: name.clone(),
            requirement_application: Default::default(),
            machine_arguments: Box::default(),
            arguments: named.arguments,
            evidence_arguments: std::mem::take(&mut named.storage.evidence_arguments),
            operational_acknowledgement: named.operational_acknowledgement,
        }));
        expressions.set_source_span(expression, named.source_span);
        if let Some(exposure) = expressions.authored_expression_exposure(named.callee) {
            expressions.set_authored_expression_exposure(expression, exposure);
            if receiver.is_valid() {
                expressions.set_authored_expression_exposure(receiver, exposure);
            }
        }
        if let Some(partition) = expressions.compiler_selection_partition(named.callee) {
            expressions.set_compiler_selection_partition(expression, partition);
            if receiver.is_valid() {
                expressions.set_compiler_selection_partition(receiver, partition);
            }
        }
        expression
    }

    /*
        Callable entry coordinates supply a signature, while the owning machine
        supplies invocation identity. This does not make a body name source-visible.
    */
    pub(in crate::resolution::names) fn terminal_call_target(
        symbols: &SymbolTable,
        target: SymbolHandle,
    ) -> SymbolHandle {
        if symbols.get(target).kind == SymbolKind::State
            && symbols.get(symbols.get(target).parent).kind == SymbolKind::Machine
        {
            symbols.get(target).parent
        } else {
            target
        }
    }
}

pub(crate) use calls::machine_entry_symbol;

pub(in crate::resolution::names) use calls::{
    SOURCE_CALL_KINDS, assign_call_machine_argument_symbols, assign_call_static_argument_symbol,
    assign_static_argument_symbol, assign_static_argument_symbols, resolve_call_target_symbol,
    resolve_free_call_target_symbol, resolve_free_machine_entry_state_symbol,
    resolve_static_machine_argument_symbol,
};
pub(in crate::resolution::names) use transitions::assign_transition_target_symbols;

pub(in crate::resolution::names) use static_namespaces::{
    normalize_expression_module_call, normalize_statement_module_call,
};

#[cfg(test)]
mod tests {
    /*
        `machine kit::work` names its callable state `work`. The static pass
        used to ask only for a child named `entry` and left `kit::work()`
        with no target. The call keeps that `work` state.
    */

    use crate::resolution::frontend_fixture::Lexer;
    use crate::resolution::{ResolutionRequest, resolve};
    use crate::source_resolved::expression::ExpressionNode;
    use symbols::SymbolKind;

    #[test]
    fn compiler_queries_resolve_to_declarations_without_stealing_authored_calls() {
        let text = "machine chosen() -> u32 { 1 }\n\
                    machine expose(value: @u32) -> address { address_of(value) }\n\
                    machine describe() { let layout: CodeLayout = code_layout::<chosen>(); }";
        for query in ["address_of", "code_layout"] {
            let call = resolved_call(text, query);
            assert!(call.target_symbol.is_valid(), "{query} has no declaration");
            assert_eq!(call.symbols_kind, SymbolKind::BuiltinFunction);
        }
        for query in ["address_of", "code_layout"] {
            let text = format!(
                "machine {query}() -> u32 {{ 7 }}\n\
                 machine caller() -> u32 {{ {query}() }}"
            );
            let authored = resolved_call(&text, query);
            assert_eq!(authored.symbols_kind, SymbolKind::State);
            assert_eq!(authored.machine_name, query);
        }
        for operation in ["Quotient::lift", "Quotient::define"] {
            // Resolution answers the declaration even when its owning operation
            // must later reject the deliberately missing theorem arguments.
            let query = resolved_call(&format!("machine caller() {{ {operation}(); }}"), operation);
            assert_eq!(query.symbols_kind, SymbolKind::BuiltinFunction);
            let authored = resolved_call_in(
                "Quotient",
                &format!(
                    "machine {operation}() -> u32 {{ 7 }} \
                     machine caller() -> u32 {{ {operation}() }}"
                ),
                operation,
            );
            assert_eq!(authored.symbols_kind, SymbolKind::State);
            assert_eq!(authored.machine_name, operation);
        }
    }

    #[test]
    fn root_owned_qualified_calls_retain_the_callable_without_a_value_receiver() {
        let text = r#"
            machine names::identity(value: u32) -> u32 { value }
            machine caller() -> u32 { names::identity(42) }
            machine shadow(names: u32) -> u32 { names::identity(42) }
        "#;
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources.add("main.omg".into(), text.to_owned()).source_id;
        let tokens = Lexer::new(text).tokenize().expect("tokenize");
        let syntax =
            crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens)
                .expect("parse");
        let program = resolve(ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .expect("resolve");
        let expressions = &program.tables.bodies.expressions;
        let calls: Vec<_> = expressions
            .iter_expressions()
            .filter_map(|(_, node)| {
                if let ExpressionNode::Call(call) = node {
                    Some(call)
                } else {
                    None
                }
            })
            .collect();
        let selected = calls
            .iter()
            .find(|call| call.target.as_str() == "names::identity")
            .expect("root-owned static call");
        assert!(!selected.receiver.is_valid());
        assert_eq!(
            program.symbols.get(selected.target_symbol).kind,
            SymbolKind::State
        );
        let owner = program.symbols.get(selected.target_symbol).parent;
        assert_eq!(program.symbols.name(owner), "names::identity");
        let shadow = calls
            .iter()
            .find(|call| call.receiver.is_valid())
            .expect("the shadowing value stays a runtime receiver");
        let ExpressionNode::Name(path) = expressions.expression(shadow.receiver) else {
            panic!("the actual parameter reference");
        };
        assert!(path.symbol.is_valid());
        assert_eq!(program.symbols.name(path.symbol), "names");
        assert_ne!(program.symbols.get(path.symbol).kind, SymbolKind::Module);
    }

    #[test]
    fn static_module_call_keeps_the_state_named_the_call_target() {
        let text = r#"
            machine kit::work() -> i32 { 1 }
            machine caller() -> i32 { kit::work() }
        "#;
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add_with_metadata(
                "root/kit/main.omg".into(),
                text.to_owned(),
                "root".into(),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let tokens = Lexer::new(text).tokenize().expect("tokenize");
        let syntax =
            crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens)
                .expect("parse");
        let program = resolve(ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .expect("resolve");
        let call = program
            .tables
            .bodies
            .expressions
            .iter_expressions()
            .find_map(|(_, expression)| match expression {
                ExpressionNode::Call(call) if call.target.as_str() == "kit::work" => Some(call),
                _ => None,
            })
            .expect("the qualified call");
        assert!(
            call.target_symbol.is_valid(),
            "the static pass dropped the state named the call target"
        );
        assert_eq!(
            program.symbols.get(call.target_symbol).kind,
            SymbolKind::State
        );
        assert_eq!(program.symbols.name(call.target_symbol), "work");
        assert_eq!(
            program
                .symbols
                .name(program.symbols.get(call.target_symbol).parent),
            "kit::work"
        );
    }

    /*
        `kit.work()` resolves its receiver to the module. The old arm looked
        for a child stored as `work`, then a state named `entry`.
        `machine kit::work` is stored as `kit::work`, so the call had no
        target, while `kit::work()` kept the state `work`. Both calls now
        keep that state.
    */
    #[test]
    fn module_receiver_call_keeps_the_state_named_the_call_target() {
        let text = r#"
            machine kit::work() -> i32 { 1 }
            machine caller() -> i32 { kit.work() }
        "#;
        let call = resolved_call_in("kit", text, "work");
        assert!(
            call.target_symbol.is_valid(),
            "the module receiver dropped the state named the call target"
        );
        assert_eq!(call.symbols_kind, SymbolKind::State);
        assert_eq!(call.state_name, "work");
        assert_eq!(call.machine_name, "kit::work");
    }

    #[test]
    fn file_qualified_machine_call_keeps_the_generated_entry_state() {
        let call = resolved_file_call("machine work() -> i32 { 1 }", "|kit|::work");
        assert_eq!(call.symbols_kind, SymbolKind::State);
        assert_eq!(call.state_name, "entry");
        assert_eq!(call.machine_name, "work");
        assert!(source_is_rejected(
            r"machine caller() -> i32 { kit\work() }"
        ));
    }

    /*
        A statement call uses the same module receiver as an expression call.
        `kit.work();` keeps the state named `work`.
    */
    #[test]
    fn module_receiver_statement_matches_the_static_pass() {
        let text = r#"
            machine kit::work() -> i32 { 1 }
            machine caller() { kit.work(); }
        "#;
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add_with_metadata(
                "root/kit/main.omg".into(),
                text.to_owned(),
                "root".into(),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let tokens = Lexer::new(text).tokenize().expect("tokenize");
        let syntax =
            crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens)
                .expect("parse");
        let program = resolve(ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .expect("resolve");
        let call = program
            .tables
            .declarations
            .state_statements
            .iter()
            .find_map(|(_, statement)| match statement {
                crate::source_resolved::statement::Statement::Call(call)
                    if call.target.as_str() == "work" =>
                {
                    Some(call)
                }
                _ => None,
            })
            .expect("the statement call");
        assert!(call.target_symbol.is_valid());
        assert_eq!(
            program.symbols.get(call.target_symbol).kind,
            SymbolKind::State
        );
        assert_eq!(program.symbols.name(call.target_symbol), "work");
        assert_eq!(
            program
                .symbols
                .name(program.symbols.get(call.target_symbol).parent),
            "kit::work"
        );
    }

    // Selecting a file member in a call leaves ordinary value receivers local.
    #[test]
    fn file_qualified_calls_and_value_receivers_have_distinct_owners() {
        let library = "public machine work() -> u64 { 7 } public machine sibling() -> u64 { 8 }";
        let caller = r#"
            use {omega}/language/core/kit/work.omg as kit;
            machine expression() -> u64 { |kit|::work() }
            machine statement() { |kit|::work(); }
            machine parameter_shadow(kit: u64) { kit.work(); }
            machine local_shadow() { let kit: u64 = 0; kit.work(); }
            machine unimported() { sibling(); }
        "#;
        let mut sources = crate::source_inputs::SourceMap::default();
        let library_id = sources
            .add_with_metadata(
                "toolchain/kit/work.omg".into(),
                library.into(),
                "toolchain".into(),
                None,
                source_admission::SourceOrigin::Toolchain,
            )
            .source_id;
        let caller_id = sources
            .add_with_metadata(
                "app/main.omg".into(),
                caller.into(),
                "app".into(),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let mut syntax = syntax_trees::SyntaxTrees::new(caller_id);
        for (id, text) in [(library_id, library), (caller_id, caller)] {
            let tokens = Lexer::new(text).tokenize().expect("tokenize retained unit");
            crate::resolution::frontend_fixture::parse(&mut syntax, id, &tokens)
                .expect("parse retained unit");
        }
        let program = resolve(ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: vec![
                crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                    caller_id, library_id, "kit",
                ),
            ],
            retained_base: None,
        })
        .expect("resolve exact imported callable");
        let work = program
            .machines
            .iter()
            .find(|machine| {
                machine.name.as_str() == "work"
                    && machine.name.source_span().source_id == library_id
            })
            .unwrap();
        let [state] = program.machine_state_handles(work.states) else {
            panic!("one actual supplied work entry")
        };
        let expected = program.machine_state(*state).symbol;
        let expression = program
            .tables
            .bodies
            .expressions
            .iter_expressions()
            .find_map(|(_, node)| match node {
                ExpressionNode::Call(call) if call.target.as_str() == "|kit|::work" => Some(call),
                _ => None,
            })
            .expect("the imported expression call");
        assert_eq!(expression.target_symbol, expected);
        assert!(!expression.receiver.is_valid());
        assert!(
            program
                .symbols
                .find_top_level_by_name_and_kinds_from_source(
                    "kit",
                    &[SymbolKind::Module],
                    expression.target.source_span(),
                )
                .is_none(),
            "the import did not expose the namespace itself"
        );
        for (name, shadow) in [
            ("statement", None),
            ("parameter_shadow", Some(SymbolKind::Parameter)),
            ("local_shadow", Some(SymbolKind::Local)),
            ("unimported", None),
        ] {
            let machine = program
                .machines
                .iter()
                .find(|machine| machine.name.as_str() == name)
                .unwrap();
            let calls = program
                .machine_state_handles(machine.states)
                .iter()
                .flat_map(|state| {
                    program.construction_statements(
                        program.machine_state(*state).construction_statement_span(),
                    )
                })
                .filter_map(|node| match node {
                    crate::source_resolved::statement::Statement::Call(call) => Some(call),
                    _ => None,
                })
                .collect::<Vec<_>>();
            let [call] = calls.as_slice() else {
                panic!("one actual call in {name}")
            };
            if name == "statement" {
                assert_eq!(call.target_symbol, expected);
                assert!(call.receiver.is_empty());
            } else {
                assert!(
                    !call.target_symbol.is_valid(),
                    "{name} cannot borrow the imported declaration"
                );
                if let Some(kind) = shadow {
                    assert!(!call.receiver.is_empty());
                    assert!(
                        call.receiver_root_symbol.is_valid(),
                        "{name} keeps its lexical value"
                    );
                    assert_eq!(program.symbols.get(call.receiver_root_symbol).kind, kind);
                } else {
                    assert!(call.receiver.is_empty());
                }
            }
        }
    }

    /*
        `operator kit::combine` stores the joined path. `kit.combine()` asks
        the module receiver for that spelling and keeps the operator itself.
    */
    #[test]
    fn module_receiver_call_resolves_a_qualified_operator() {
        let call = resolved_call_in(
            "kit",
            r#"
            operator kit::combine(left: i32, right: i32) -> i32;
            machine caller() -> i32 { kit.combine() }
            "#,
            "combine",
        );
        assert!(call.target_symbol.is_valid());
        assert_eq!(call.symbols_kind, SymbolKind::Operator);
        assert_eq!(call.state_name, "kit::combine");
    }

    #[test]
    fn file_qualified_call_selects_its_operator() {
        let call = resolved_file_call(
            "operator combine(left: i32, right: i32) -> i32;",
            "|kit|::combine",
        );
        assert_eq!(call.symbols_kind, SymbolKind::Operator);
        assert_eq!(call.state_name, "combine");
    }

    #[test]
    fn file_qualified_call_selects_its_proposition() {
        let call = resolved_file_call(
            "proposition holds(a: i32, b: i32) = a == b;",
            "|kit|::holds",
        );
        assert_eq!(call.symbols_kind, SymbolKind::Proposition);
        assert_eq!(call.state_name, "holds");
    }

    #[test]
    fn qualified_proposition_name_is_not_a_declaration() {
        assert!(
            source_is_rejected(
                r#"
                proposition kit::holds(a: i32, b: i32) = a == b;
                "#
            ),
            "a proposition path parsed, so a qualified spelling can be stored"
        );
    }

    #[test]
    fn file_qualified_call_selects_its_mathematical_definition() {
        let call = resolved_file_call("let holds(value: i32): i32 = value;", "|kit|::holds");
        assert_eq!(call.symbols_kind, SymbolKind::MathematicalDefinition);
        assert_eq!(call.state_name, "holds");
    }

    #[test]
    fn qualified_mathematical_name_is_not_a_declaration() {
        assert!(
            source_is_rejected(
                r#"
                let kit::holds(value: i32): i32 = value;
                "#
            ),
            "a mathematical path parsed, so a qualified spelling can be stored"
        );
    }

    /*
        A static argument reads in the role of the binder it fills. With
        `const u16: u64` in scope, the type binder of `identity` reads the
        builtin type `u16` and the `const` binder of `count` reads the
        constant; before, both read the constant. A parameter `u16` hides the
        constant for the value binder, the type never fills a missing value,
        and a const binder spelled `u16` never hides the type.
    */
    #[test]
    fn a_static_argument_is_read_by_its_binder_role() {
        let roles = "const u16: u64 = 3;\n\
                     machine identity<T>(value: T) -> T { value }\n\
                     machine count<const N: u64>() -> u64 { N }\n\
                     machine main() {\n\
                         let number: u16 = identity::<u16>(7u16);\n\
                         let n: u64 = count::<u16>();\n\
                     }";
        assert_eq!(
            static_argument_kinds(roles),
            [
                ("identity", Some(SymbolKind::BuiltinType)),
                ("count", Some(SymbolKind::Const)),
            ]
        );
        let hidden = "const u16: u64 = 3;\n\
                      machine count<const N: u64>() -> u64 { N }\n\
                      machine helper(u16: u64) -> u64\n\
                          requires count::<u16>() == 3\n\
                      { count::<u16>() }";
        assert_eq!(
            static_argument_kinds(hidden),
            [
                ("count", Some(SymbolKind::Parameter)),
                ("count", Some(SymbolKind::Parameter)),
            ]
        );
        let missing = "machine count<const N: u64>() -> u64 { N }\n\
                       machine main() { let n: u64 = count::<u16>(); }";
        assert_eq!(static_argument_kinds(missing), [("count", None)]);
        let binder = "machine identity<T>(value: T) -> T { value }\n\
                      machine wrap<const u16: u64>(value: u16) -> u16 { identity::<u16>(value) }";
        assert_eq!(
            static_argument_kinds(binder),
            [("identity", Some(SymbolKind::BuiltinType))]
        );
        let record = "trait Step { machine apply(); }\n\
                      Hold satisfies Step { machine apply() { } }\n\
                      machine count<const Selected: Step>() -> u64 { 0u64 }\n\
                      machine relay<const Selected: Step>() -> u64 { count::<Selected>() }\n\
                      machine main() -> u64 { count::<Hold>() }";
        assert_eq!(
            static_argument_kinds(record),
            [
                ("count", Some(SymbolKind::TypeParameter)),
                ("count", Some(SymbolKind::Conformance)),
            ]
        );
    }

    /* Each call's target and the kind its first static argument selected. */
    fn static_argument_kinds(text: &str) -> Vec<(&'static str, Option<SymbolKind>)> {
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources.add("main.omg".into(), text.to_owned()).source_id;
        let tokens = Lexer::new(text).tokenize().expect("tokenize");
        let syntax =
            crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens)
                .expect("parse");
        let program = resolve(ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .expect("resolve");
        let mut kinds = program
            .tables
            .bodies
            .expressions
            .iter_expressions()
            .filter_map(|(_, expression)| match expression {
                ExpressionNode::Call(call) => {
                    let argument = call.machine_arguments.first()?;
                    let target = ["identity", "count"]
                        .into_iter()
                        .find(|name| call.target.as_str() == *name)?;
                    Some((
                        call.target.source_span(),
                        target,
                        argument
                            .symbol
                            .is_valid()
                            .then(|| program.symbols.get(argument.symbol).kind),
                    ))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        kinds.sort_by_key(|(span, _, _)| span.span.start);
        kinds
            .into_iter()
            .map(|(_, target, kind)| (target, kind))
            .collect()
    }

    struct ResolvedCall {
        symbols_kind: SymbolKind,
        state_name: String,
        machine_name: String,
        target_symbol: symbols::SymbolHandle,
    }

    #[test]
    fn typed_const_record_members_keep_the_declared_schema_requirement() {
        for schema in ["Step", "Child"] {
            for body in ["Selected::apply()", "Selected::apply();"] {
                let text = format!(
                    "trait Step {{ machine apply(); }} trait Child: Step {{}} trait Other {{ machine apply(); }} machine relay<const Selected: {schema}>() {{ {body} }}"
                );
                let call = resolved_call(&text, "apply");
                assert_eq!(call.symbols_kind, SymbolKind::State);
                assert_eq!(call.machine_name, "Step");
                assert_eq!(call.state_name, "apply");
            }
        }
    }

    fn resolved_call(text: &str, target: &str) -> ResolvedCall {
        resolved_call_in("", text, target)
    }

    fn resolved_call_in(directory: &str, text: &str, target: &str) -> ResolvedCall {
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add_with_metadata(
                std::path::Path::new("root")
                    .join(directory)
                    .join("main.omg"),
                text.to_owned(),
                "root".into(),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let tokens = Lexer::new(text).tokenize().expect("tokenize");
        let syntax =
            crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens)
                .expect("parse");
        let program = resolve(ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .expect("resolve");
        selected_call(&program, target)
    }

    fn resolved_file_call(declaration: &str, target: &str) -> ResolvedCall {
        let caller = format!("use api/kit.omg; machine caller() -> i32 {{ {target}() }}");
        let mut sources = crate::source_inputs::SourceMap::default();
        let mut syntax = syntax_trees::SyntaxTrees::default();
        for (path, text) in [
            ("root/api/kit.omg", declaration),
            ("root/main.omg", caller.as_str()),
        ] {
            let source = sources.add_with_metadata(
                path.into(),
                text.to_owned(),
                "root".into(),
                None,
                source_admission::SourceOrigin::User,
            );
            let tokens = Lexer::new(text).tokenize().unwrap();
            crate::resolution::frontend_fixture::parse(&mut syntax, source.source_id, &tokens)
                .unwrap();
        }
        let program = resolve(ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .unwrap();
        selected_call(&program, target)
    }

    fn selected_call(
        program: &crate::source_resolved::SymbolResolvedTrees,
        target: &str,
    ) -> ResolvedCall {
        let target_symbol = program
            .tables
            .bodies
            .expressions
            .iter_expressions()
            .find_map(|(_, expression)| match expression {
                ExpressionNode::Call(call) if call.target.as_str() == target => {
                    Some(call.target_symbol)
                }
                _ => None,
            })
            .or_else(|| {
                program.machines.iter().find_map(|machine| {
                    program
                        .machine_state_handles(machine.states)
                        .iter()
                        .find_map(|state| {
                            program
                                .construction_statements(
                                    program.machine_state(*state).construction_statement_span(),
                                )
                                .iter()
                                .find_map(|statement| match statement {
                                    crate::source_resolved::statement::Statement::Call(call)
                                        if call.target.as_str() == target =>
                                    {
                                        Some(call.target_symbol)
                                    }
                                    _ => None,
                                })
                        })
                })
            })
            .unwrap_or_else(|| panic!("the call `{target}`"));
        ResolvedCall {
            symbols_kind: program.symbols.get(target_symbol).kind,
            state_name: program.symbols.name(target_symbol).to_owned(),
            machine_name: program
                .symbols
                .name(program.symbols.get(target_symbol).parent)
                .to_owned(),
            target_symbol,
        }
    }

    fn source_is_rejected(text: &str) -> bool {
        let mut sources = crate::source_inputs::SourceMap::default();
        let source_id = sources
            .add_with_metadata(
                "root/kit/main.omg".into(),
                text.to_owned(),
                "root".into(),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let tokens = Lexer::new(text).tokenize().expect("tokenize");
        crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source_id, &tokens).is_err()
    }

    /*
        A Build operand names a declaration the way any other source name does
        (modules spec, "Resolution"). Two files each declare Clock. A provider
        and its required operation must come from the explicitly selected file.
    */
    #[test]
    fn build_operands_follow_imports_and_refuse_ambiguity() {
        let clock = "public boundary trait Clock { \
                     machine now() -> u64 reaches none crashes none; }";
        let caller = r#"
            data Fixed {}
            machine build(builder: u64) {
                select_provider::<Clock, Fixed>(builder);
                group::<Clock::now>(builder);
            }
        "#;
        let resolve_with = |imports: &[&str], alias: &str| {
            let caller = caller.replace("Clock", &format!("|{alias}|::Clock"));
            let mut sources = crate::source_inputs::SourceMap::default();
            let mut units = Vec::new();
            for path in ["toolchain/a/clock.omg", "toolchain/b/clock.omg"] {
                let id = sources
                    .add_with_metadata(
                        path.into(),
                        clock.to_owned(),
                        "toolchain".into(),
                        None,
                        source_admission::SourceOrigin::Toolchain,
                    )
                    .source_id;
                units.push((id, clock));
            }
            let caller_id = sources
                .add_with_metadata(
                    "app/build.omg".into(),
                    caller.clone(),
                    "app".into(),
                    None,
                    source_admission::SourceOrigin::User,
                )
                .source_id;
            units.push((caller_id, caller.as_str()));
            let mut syntax = syntax_trees::SyntaxTrees::new(caller_id);
            for (id, text) in &units {
                let tokens = Lexer::new(text).tokenize().expect("tokenize unit");
                crate::resolution::frontend_fixture::parse(&mut syntax, *id, &tokens)
                    .expect("parse unit");
            }
            let bindings = imports
                .iter()
                .map(|module| {
                    let index = if *module == "a" { 0 } else { 1 };
                    crate::source_symbols::SourceScopedTopLevelBinding::file_import(
                        caller_id,
                        units[index].0,
                        *module,
                    )
                })
                .collect();
            let program = resolve(ResolutionRequest {
                syntax,
                sources: Some(std::sync::Arc::new(sources)),
                top_level_bindings: bindings,
                retained_base: None,
            })
            .expect("resolve Build operands");
            let operand = |target: &str| {
                let symbol = program
                    .tables
                    .declarations
                    .state_statements
                    .iter()
                    .find_map(|(_, statement)| match statement {
                        crate::source_resolved::statement::Statement::Call(call)
                            if call.target.as_str() == target =>
                        {
                            Some(call.machine_arguments[0].symbol)
                        }
                        _ => None,
                    })
                    .or_else(|| {
                        program
                            .tables
                            .bodies
                            .expressions
                            .iter_expressions()
                            .find_map(|(_, node)| match node {
                                ExpressionNode::Call(call) if call.target.as_str() == target => {
                                    Some(call.machine_arguments[0].symbol)
                                }
                                _ => None,
                            })
                    })
                    .expect("the Build operation call");
                symbol.is_valid().then(|| {
                    let owner = if program.symbols.get(symbol).kind == SymbolKind::Trait {
                        symbol
                    } else {
                        program.symbols.get(symbol).parent
                    };
                    let module = program.symbols.symbol_module(owner);
                    (
                        program.symbols.get(symbol).kind,
                        program.symbols.name(module).to_owned(),
                    )
                })
            };
            (operand("select_provider"), operand("group"))
        };

        assert_eq!(
            resolve_with(&["a", "b"], "a"),
            (
                Some((SymbolKind::Trait, "a".to_owned())),
                Some((SymbolKind::State, "a".to_owned()))
            ),
            "the imported Clock is the operand"
        );
        assert_eq!(
            resolve_with(&["a", "b"], "b"),
            (
                Some((SymbolKind::Trait, "b".to_owned())),
                Some((SymbolKind::State, "b".to_owned()))
            ),
            "the selected alias determines the operand"
        );
        assert_eq!(
            resolve_with(&["b"], "a"),
            (None, None),
            "the selected alias must have its own binding"
        );
        assert_eq!(
            resolve_with(&[], "a"),
            (None, None),
            "an unimported Clock is unnamed"
        );
    }
}
