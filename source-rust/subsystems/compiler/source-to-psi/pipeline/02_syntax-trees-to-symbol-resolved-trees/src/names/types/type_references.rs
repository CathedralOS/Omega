/*
    Symbol assignment for type references: nominal bounds, trait binder
    arguments, cast targets and the value expressions embedded in types resolve
    in the same lexical declaration scopes as signatures and bodies.
*/

mod assignment {
    use crate::resolution::tables::resolved_declarations;
    use crate::source_resolved::SymbolResolvedTrees;
    use crate::source_symbols::{JoinedPath, SymbolTable};
    use arena::{Arena, Handle, HandleSpan};
    use symbols::{SymbolHandle, SymbolKind};

    use crate::resolution::names::lookup::{
        diagnostic_path_source_span, top_level_symbol_for_source, top_level_type_symbol_for_source,
    };
    use crate::resolution::names::scopes::evidence_type_parameters;
    use crate::resolution::names::targets::resolve_free_machine_entry_state_symbol;
    use crate::source_resolved::data::DataMember;
    use crate::source_resolved::data::TypeParameter;
    use crate::source_resolved::data::TypeParameterKind;
    use crate::source_resolved::expression::StaticMachineArgument;
    use crate::source_resolved::name::DiagnosticName;
    use crate::source_resolved::proposition::PropositionBinderKind;
    use crate::source_resolved::proposition::PropositionBody;
    use crate::source_resolved::trait_definition::ConformanceRowSource;
    use crate::source_resolved::types::FixedArrayLength;
    use crate::source_resolved::types::TypeConstraint;
    use crate::source_resolved::types::TypeReference;
    use crate::source_resolved::wire::WireMember;
    use std::mem::take;

    /*
        An instantiated use and its retained application are separate type rows.
        Bind both with the same declaration-source rules before typing validates
        their identity. Completed bodies append these rows after header assignment;
        the retained prefix must not be rebound under an extension's namespace.
    */
    pub(in crate::resolution::names) fn assign_generic_application_origin_symbols(
        program: &mut SymbolResolvedTrees,
        symbols: &SymbolTable,
        frontier: usize,
    ) {
        let type_constraints = &program.tables.types.constraints;
        let child_type_references = &mut program.tables.declarations.child_type_references;
        for (_, origin) in program
            .tables
            .types
            .generic_application_origins
            .iter()
            .skip(frontier)
        {
            for handle in [origin.instance, origin.application] {
                let mut reference = take(child_type_references.get_mut(handle));
                assign_type_reference_symbol_with_locals_and_constraints(
                    symbols,
                    child_type_references,
                    type_constraints,
                    &[],
                    &mut reference,
                );
                *child_type_references.get_mut(handle) = reference;
            }
        }
    }

    /*
        For each trait, the flag each of its type parameters gets from
        `predicate` — the (trait symbol, per-parameter flags) rows the later
        argument walks join on.
    */
    fn trait_parameter_slots(
        program: &SymbolResolvedTrees,
        predicate: impl Fn(&TypeParameter) -> bool,
    ) -> Vec<(SymbolHandle, Vec<bool>)> {
        program
            .roots
            .traits
            .iter()
            .map(|trait_definition| {
                (
                    trait_definition.symbol,
                    resolved_declarations(program)
                        .data_type_parameters
                        .span_or_empty(trait_definition.type_parameters)
                        .iter()
                        .map(&predicate)
                        .collect::<Vec<_>>(),
                )
            })
            .collect::<Vec<_>>()
    }

    /*
        Resolve nominal bound arguments in the same lexical declaration scopes as
        signatures and bodies. A symbol's parent is not a capture ownership proof.
    */
    pub(crate) fn assign_nominal_machine_requirement_arguments(
        program: &mut SymbolResolvedTrees,
    ) -> Result<(), Vec<diagnostics::Diagnostic>> {
        use crate::resolution::names::scopes::{DeclarationTypeScopes, declaration_type_scope};
        use crate::source_resolved::data::{
            MachineParameterContract, TypeParameter, TypeParameterKind,
        };
        struct ArgumentScope {
            trait_definition: SymbolHandle,
            arguments: HandleSpan<TypeReference>,
            parameters: Vec<TypeParameter>,
        }
        fn collect(
            program: &SymbolResolvedTrees,
            parameters: &[TypeParameter],
            inherited: &[TypeParameter],
            scopes: &mut Vec<ArgumentScope>,
        ) {
            let lexical = declaration_type_scope(parameters, inherited);
            for parameter in parameters {
                match &parameter.kind {
                    TypeParameterKind::Machine {
                        contract:
                            MachineParameterContract::Nominal {
                                trait_definition,
                                trait_arguments,
                                ..
                            },
                    } => scopes.push(ArgumentScope {
                        trait_definition: *trait_definition,
                        arguments: *trait_arguments,
                        parameters: lexical.clone(),
                    }),
                    TypeParameterKind::Machine {
                        contract: MachineParameterContract::Structural(signature),
                    }
                    | TypeParameterKind::Proof {
                        contract: signature,
                    } => {
                        collect(
                            program,
                            program.data_type_parameters(signature.type_parameters),
                            &lexical,
                            scopes,
                        );
                    }
                    _ => {}
                }
            }
        }
        let captures = DeclarationTypeScopes::of(program)?;
        let mut scopes = Vec::new();
        for machine in program.machines.iter() {
            let attached = program
                .data_definitions
                .iter()
                .find(|data| data.symbol == machine.attached_data_symbol)
                .map_or(&[][..], |data| {
                    program.data_type_parameters(data.type_parameters)
                });
            let mut inherited =
                declaration_type_scope(captures.parameters(machine.symbol), attached);
            inherited.extend(evidence_type_parameters(&machine.conformance_bounds));
            collect(
                program,
                program.machine_type_parameters(machine),
                &inherited,
                &mut scopes,
            );
        }
        for owner in program.traits.iter() {
            let parameters = program.trait_type_parameters(owner);
            collect(program, parameters, &[], &mut scopes);
            for signature in program
                .trait_machine_signatures(owner.machines)
                .iter()
                .chain(
                    owner
                        .refinement_clauses
                        .iter()
                        .map(|clause| &clause.signature),
                )
            {
                collect(
                    program,
                    program.data_type_parameters(signature.type_parameters),
                    parameters,
                    &mut scopes,
                );
            }
        }
        let mut collect_root = |parameters: &[TypeParameter]| {
            collect(program, parameters, &[], &mut scopes);
        };
        for owner in program.conformances.iter() {
            collect_root(program.data_type_parameters(owner.type_parameters));
        }
        for owner in program.data_definitions.iter() {
            collect_root(program.data_type_parameters(owner.type_parameters));
        }
        for owner in program.type_aliases.iter() {
            collect_root(program.data_type_parameters(owner.type_parameters));
        }
        for owner in program.domain_definitions.iter() {
            collect_root(program.data_type_parameters(owner.type_parameters));
        }
        let propositions = trait_parameter_slots(program, |parameter| {
            matches!(parameter.kind, TypeParameterKind::Proposition { .. })
        });
        let machines = trait_parameter_slots(program, |parameter| {
            matches!(
                parameter.kind,
                TypeParameterKind::Machine { .. } | TypeParameterKind::Proof { .. }
            )
        });
        for scope in scopes {
            assign_type_reference_argument_symbols_with_constraints(
                &program.symbols,
                &mut program.tables.declarations.child_type_references,
                &program.tables.types.constraints,
                &scope.parameters,
                scope.arguments,
            );
            assign_trait_bound_slot_argument_symbols(
                &program.symbols,
                &mut program.tables.declarations.child_type_references,
                &scope.parameters,
                scope.trait_definition,
                scope.arguments,
                &propositions,
                &machines,
            );
        }
        Ok(())
    }

    pub(in crate::resolution::names) fn assign_type_reference_symbols(
        program: &mut SymbolResolvedTrees,
        symbols: &SymbolTable,
        openings: &mut crate::resolution::names::runtime_callable_types::CallableOpenings,
    ) {
        let cleanup_entries = program
            .machines
            .iter()
            .filter_map(|machine| {
                let entry = program.machine_state_handles(machine.states).first()?;
                Some((program.machine_state(*entry).symbol, machine.symbol))
            })
            .collect::<Vec<_>>();
        let trait_proposition_slots = trait_parameter_slots(program, |parameter| {
            matches!(parameter.kind, TypeParameterKind::Proposition { .. })
        });
        let trait_machine_identity_slots = trait_parameter_slots(program, |parameter| {
            matches!(
                parameter.kind,
                TypeParameterKind::Machine { .. } | TypeParameterKind::Proof { .. }
            )
        });
        let type_constraints = &program.tables.types.constraints;
        let data_type_parameters = &mut program.tables.declarations.data_type_parameters;
        let data_members = &mut program.tables.declarations.data_members;
        let data_payload_fields = &mut program.tables.declarations.data_payload_fields;
        let child_type_references = &mut program.tables.declarations.child_type_references;
        program
            .roots
            .const_declarations
            .for_each_mut(|declaration| {
                if let Some(declared_type) = &mut declaration.declared_type {
                    assign_type_reference_symbol_with_locals_and_constraints(
                        symbols,
                        child_type_references,
                        type_constraints,
                        &[],
                        declared_type,
                    );
                }
            });
        program
            .roots
            .data_definitions
            .for_each_mut(|data_definition| {
                let mut type_parameters = data_type_parameters
                    .span_or_empty(data_definition.type_parameters)
                    .to_vec();
                macro_rules! assign {
                    ($reference:expr) => {
                        assign_type_reference_symbol_with_locals_and_constraints(
                            symbols,
                            child_type_references,
                            type_constraints,
                            &type_parameters,
                            $reference,
                        )
                    };
                }
                let declaration_symbol = data_definition.symbol;
                if let Some(selection) = &mut data_definition.cleanup_selection {
                    assign_static_operand_types(
                        symbols,
                        child_type_references,
                        type_constraints,
                        &type_parameters,
                        selection,
                    );
                    crate::resolution::names::targets::assign_static_argument_symbols(
                        symbols,
                        declaration_symbol,
                        &type_parameters,
                        selection,
                        false,
                    );
                    if let Some((_, machine)) = cleanup_entries
                        .iter()
                        .find(|(entry, _)| *entry == selection.symbol)
                    {
                        selection.symbol = *machine;
                    }
                }
                assign_type_parameter_constraint_symbols(
                    symbols,
                    child_type_references,
                    type_constraints,
                    &type_parameters,
                    data_type_parameters.span_mut_or_empty(data_definition.type_parameters),
                );
                let storage = &mut data_definition.storage;
                if let Some(instance) = &mut storage.generic_instance {
                    assign!(instance);
                    if storage.predicate_subject_symbol.is_valid() {
                        storage.predicate_subject_type.clone_from(instance);
                    }
                }
                if let Some(quotient) = &mut data_definition.quotient {
                    assign!(&mut quotient.carrier);
                    let relation_name = quotient.relation.joined_path();
                    quotient.relation_symbol = symbols
                        .find_top_level_by_name_and_kinds_from_source(
                            &relation_name,
                            &[SymbolKind::Proposition],
                            diagnostic_path_source_span(&quotient.relation),
                        )
                        .unwrap_or_else(SymbolHandle::invalid);
                    assign_type_reference_argument_symbols_with_constraints(
                        symbols,
                        child_type_references,
                        type_constraints,
                        &type_parameters,
                        quotient.relation_arguments,
                    );
                    if let Some(selection) = &mut quotient.equivalence {
                        let relation_name = selection.relation.joined_path();
                        selection.relation_symbol = symbols
                            .find_top_level_by_name_and_kinds_from_source(
                                &relation_name,
                                &[SymbolKind::Proposition],
                                diagnostic_path_source_span(&selection.relation),
                            )
                            .unwrap_or_else(SymbolHandle::invalid);
                        selection.trait_symbol = top_level_symbol_for_source(
                            symbols,
                            SymbolKind::Trait,
                            &selection.trait_name,
                        );
                        selection.conformance_symbol = top_level_symbol_for_source(
                            symbols,
                            SymbolKind::Conformance,
                            &selection.conformance_name,
                        );
                        assign_type_reference_argument_symbols_with_constraints(
                            symbols,
                            child_type_references,
                            type_constraints,
                            &type_parameters,
                            selection.trait_arguments,
                        );
                        for arguments in [
                            selection.relation_arguments,
                            selection.conformance_arguments,
                        ] {
                            assign_type_reference_argument_symbols_with_constraints(
                                symbols,
                                child_type_references,
                                type_constraints,
                                &type_parameters,
                                arguments,
                            );
                        }
                        if let Some((_, proposition_slots)) = trait_proposition_slots
                            .iter()
                            .find(|(symbol, _)| *symbol == selection.trait_symbol)
                        {
                            assign_proposition_family_argument_symbols(
                                symbols,
                                child_type_references,
                                &type_parameters,
                                selection.trait_arguments,
                                proposition_slots,
                            );
                        }
                        if let Some((_, machine_slots)) = trait_machine_identity_slots
                            .iter()
                            .find(|(symbol, _)| *symbol == selection.trait_symbol)
                        {
                            assign_machine_declaration_identity_argument_symbols(
                                symbols,
                                child_type_references,
                                &type_parameters,
                                selection.trait_arguments,
                                machine_slots,
                            );
                        }
                    }
                }
                let parameters_before_fields = type_parameters.len();
                for member in data_members.span_mut_or_empty(data_definition.members) {
                    match member {
                        DataMember::Field(field) => {
                            assign!(&mut field.type_reference);
                            openings.include_field_types(
                                child_type_references,
                                &field.type_reference,
                                &type_parameters[parameters_before_fields..],
                                &program.tables.declarations.runtime_callable_contracts,
                            );
                            // A field that holds a mathematical type binds that type
                            // for the fields that follow it in the dependent pair.
                            if let TypeReference::Generic(application) = &field.type_reference
                                && symbols
                                    .fixed_core_declaration_for_symbol(application.base_symbol)
                                    == Some(symbols::FixedCoreDeclaration::Type)
                            {
                                type_parameters.push(TypeParameter {
                                    name: field.name.clone(),
                                    symbol: field.symbol,
                                    kind: TypeParameterKind::Type,
                                    bounds: Default::default(),
                                });
                            }
                        }
                        DataMember::Variant(variant) => {
                            for field in data_payload_fields.span_mut_or_empty(variant.payload) {
                                assign!(&mut field.type_reference);
                            }
                        }
                    }
                }
            });

        program
            .tables
            .declarations
            .wire_members
            .for_each_mut(|_, member| {
                let WireMember::Field(field) = member else {
                    return;
                };
                assign_type_reference_symbol_with_locals_and_constraints(
                    symbols,
                    child_type_references,
                    type_constraints,
                    &[],
                    &mut field.type_reference,
                );
            });

        program.roots.domain_definitions.for_each_mut(|domain| {
            let type_parameters = data_type_parameters
                .span_or_empty(domain.type_parameters)
                .to_vec();
            for selection in domain
                .cleanup_selection
                .iter_mut()
                .chain(domain.access_policy.iter_mut())
            {
                assign_static_operand_types(
                    symbols,
                    child_type_references,
                    type_constraints,
                    &type_parameters,
                    selection,
                );
                crate::resolution::names::targets::assign_static_argument_symbols(
                    symbols,
                    domain.symbol,
                    &type_parameters,
                    selection,
                    false,
                );
            }
            if let Some(selection) = &mut domain.cleanup_selection
                && let Some((_, machine)) = cleanup_entries
                    .iter()
                    .find(|(entry, _)| *entry == selection.symbol)
            {
                selection.symbol = *machine;
            }
            assign_type_parameter_constraint_symbols(
                symbols,
                child_type_references,
                type_constraints,
                &type_parameters,
                data_type_parameters.span_mut_or_empty(domain.type_parameters),
            );
            assign_type_reference_symbol_with_locals_and_constraints(
                symbols,
                child_type_references,
                type_constraints,
                &type_parameters,
                &mut domain.target_type,
            );
            // The carrier binder of T::Quantity<U> is implicit. Each written
            // index after it takes its role from the family's own declaration.
            let index_parameters = domain.index_binders(&type_parameters);
            for (position, handle) in domain.index_arguments.handles().enumerate() {
                if index_parameters
                    .get(position)
                    .is_some_and(|p| matches!(p.kind, TypeParameterKind::Const { .. }))
                    && let TypeReference::Named { symbol, name, .. } =
                        child_type_references.get_mut(handle)
                {
                    *symbol = resolve_value_in_type_symbol(symbols, &type_parameters, name);
                } else {
                    assign_type_reference_handle_symbol_with_context(
                        symbols,
                        child_type_references,
                        type_constraints,
                        &type_parameters,
                        handle,
                        &[],
                    );
                }
            }
        });

        let proposition_binders = &mut program.tables.declarations.proposition_binders;
        let state_parameters = &mut program.tables.declarations.state_parameters;
        program.roots.propositions.for_each_mut(|proposition| {
            let local_binders = proposition_binders
                .span_or_empty(proposition.binders)
                .iter()
                .map(|binder| TypeParameter {
                    symbol: binder.symbol,
                    name: binder.name.clone(),
                    kind: TypeParameterKind::Type,
                    bounds: binder.bounds,
                })
                .collect::<Vec<_>>();
            macro_rules! bind {
                ($reference:expr) => {
                    assign_type_reference_symbol_with_locals_and_constraints(
                        symbols,
                        child_type_references,
                        type_constraints,
                        &local_binders,
                        $reference,
                    )
                };
            }

            for binder in proposition_binders.span_mut_or_empty(proposition.binders) {
                let PropositionBinderKind::Const { type_reference } = &mut binder.kind else {
                    continue;
                };
                bind!(type_reference);
            }
            for parameter in state_parameters.span_mut_or_empty(proposition.parameters) {
                bind!(&mut parameter.type_reference);
            }
            if let PropositionBody::Witness { evidence } = &mut proposition.body {
                bind!(evidence);
            }
        });

        program.roots.conformances.for_each_mut(|conformance| {
            let local_type_parameters = data_type_parameters
                .span_or_empty(conformance.type_parameters)
                .to_vec();
            conformance.trait_symbol =
                top_level_symbol_for_source(symbols, SymbolKind::Trait, &conformance.trait_name);
            for row in &mut conformance.rows {
                if row.source == ConformanceRowSource::Reference {
                    row.declaring_trait = top_level_symbol_for_source(
                        symbols,
                        SymbolKind::Trait,
                        &row.declaring_trait_name,
                    );
                }
            }
            assign_type_parameter_constraint_symbols(
                symbols,
                child_type_references,
                type_constraints,
                &local_type_parameters,
                data_type_parameters.span_mut_or_empty(conformance.type_parameters),
            );
            assign_type_reference_argument_symbols_with_constraints(
                symbols,
                child_type_references,
                type_constraints,
                &local_type_parameters,
                conformance.arguments,
            );
            assign_trait_implementation_argument_symbols(
                symbols,
                child_type_references,
                &local_type_parameters,
                conformance.trait_symbol,
                conformance.arguments,
            );
            if let Some((_, proposition_slots)) = trait_proposition_slots
                .iter()
                .find(|(symbol, _)| *symbol == conformance.trait_symbol)
            {
                assign_proposition_family_argument_symbols(
                    symbols,
                    child_type_references,
                    &local_type_parameters,
                    conformance.arguments,
                    proposition_slots,
                );
            }
            if let Some((_, machine_slots)) = trait_machine_identity_slots
                .iter()
                .find(|(symbol, _)| *symbol == conformance.trait_symbol)
            {
                assign_machine_declaration_identity_argument_symbols(
                    symbols,
                    child_type_references,
                    &local_type_parameters,
                    conformance.arguments,
                    machine_slots,
                );
            }
        });
    }

    /*
        Reclassify arguments in declaration-identity machine slots after the
        selected trait has supplied their categories. Type-reference parsing keeps
        `Trait::requirement` as one delimiter-safe named leaf; this pass binds that
        leaf to the exact State symbol without pretending it is a runtime type.
        Assign the proposition and machine-identity slot symbols of one
        conformance-bound argument list: look up the bound trait in the slot
        tables, then delegate each kind to its argument walker.
    */
    pub(in crate::resolution::names) fn assign_trait_bound_slot_argument_symbols(
        symbols: &SymbolTable,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        local_type_parameters: &[TypeParameter],
        bound_trait_symbol: SymbolHandle,
        arguments: HandleSpan<TypeReference>,
        trait_proposition_slots: &[(SymbolHandle, Vec<bool>)],
        trait_machine_identity_slots: &[(SymbolHandle, Vec<bool>)],
    ) {
        assign_trait_implementation_argument_symbols(
            symbols,
            child_type_references,
            local_type_parameters,
            bound_trait_symbol,
            arguments,
        );
        if let Some((_, proposition_slots)) = trait_proposition_slots
            .iter()
            .find(|(symbol, _)| *symbol == bound_trait_symbol)
        {
            assign_proposition_family_argument_symbols(
                symbols,
                child_type_references,
                local_type_parameters,
                arguments,
                proposition_slots,
            );
        }
        if let Some((_, machine_slots)) = trait_machine_identity_slots
            .iter()
            .find(|(symbol, _)| *symbol == bound_trait_symbol)
        {
            assign_machine_declaration_identity_argument_symbols(
                symbols,
                child_type_references,
                local_type_parameters,
                arguments,
                machine_slots,
            );
        }
    }

    /*
        A trait's ordered binder children classify its written arguments. Ordinary
        type lookup excludes code maps; only an implementation slot can select one.
        Lexical binders shadow global declarations even when their kind is wrong,
        so checking diagnoses the selected binder rather than admitting a fallback.
    */
    pub(in crate::resolution::names) fn assign_trait_implementation_argument_symbols(
        symbols: &SymbolTable,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        local_type_parameters: &[TypeParameter],
        trait_symbol: SymbolHandle,
        arguments: HandleSpan<TypeReference>,
    ) {
        if !trait_symbol.is_valid() {
            return;
        }
        let parameters = symbols
            .child_handles(trait_symbol)
            .into_iter()
            .flatten()
            .take_while(|parameter| {
                matches!(
                    symbols.get(*parameter).kind,
                    SymbolKind::TypeParameter
                        | SymbolKind::MachineParameter
                        | SymbolKind::PropositionParameter
                        | SymbolKind::ConformanceParameter
                )
            });
        for (argument, parameter) in child_type_references
            .span_mut_or_empty(arguments)
            .iter_mut()
            .zip(parameters)
        {
            if symbols.get(parameter).kind != SymbolKind::ConformanceParameter {
                continue;
            }
            let (selected, name) = match argument {
                TypeReference::Named { symbol, name, .. } => (symbol, &*name),
                TypeReference::Generic(generic) => {
                    (&mut generic.storage.base_symbol, &generic.storage.base_name)
                }
                _ => continue,
            };
            *selected = local_type_parameters
                .iter()
                .find(|parameter| parameter.name.as_str() == name.as_str())
                .map(|parameter| parameter.symbol)
                .unwrap_or_else(|| {
                    top_level_symbol_for_source(symbols, SymbolKind::Conformance, name)
                });
        }
    }

    pub(in crate::resolution::names) fn assign_machine_declaration_identity_argument_symbols(
        symbols: &SymbolTable,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        local_type_parameters: &[TypeParameter],
        arguments: HandleSpan<TypeReference>,
        machine_slots: &[bool],
    ) {
        for (argument, is_machine_identity) in child_type_references
            .span_mut_or_empty(arguments)
            .iter_mut()
            .zip(machine_slots)
        {
            if !is_machine_identity {
                continue;
            }
            let TypeReference::Named { symbol, name, .. } = argument else {
                continue;
            };
            let local = local_type_parameters
                .iter()
                .find(|parameter| parameter.name.as_str() == name.as_str())
                .map(|parameter| parameter.symbol)
                .unwrap_or_else(SymbolHandle::invalid);
            if local.is_valid() {
                *symbol = local;
                continue;
            }

            let rendered = name.as_str();
            let exact_requirement = rendered
                .rsplit_once("::")
                .and_then(|(owner, requirement)| {
                    let owner = symbols.find_top_level_by_name_and_kinds_from_source(
                        owner,
                        &[SymbolKind::Trait],
                        name.source_span(),
                    )?;
                    symbols.find_child_by_name_and_kind(owner, requirement, SymbolKind::State)
                })
                .unwrap_or_else(SymbolHandle::invalid);
            *symbol = if exact_requirement.is_valid() {
                exact_requirement
            } else {
                resolve_free_machine_entry_state_symbol(symbols, name)
            };
        }
    }

    pub(in crate::resolution::names) fn assign_proposition_family_argument_symbols(
        symbols: &SymbolTable,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        local_type_parameters: &[TypeParameter],
        arguments: HandleSpan<TypeReference>,
        proposition_slots: &[bool],
    ) {
        for (argument, is_proposition) in child_type_references
            .span_mut_or_empty(arguments)
            .iter_mut()
            .zip(proposition_slots)
        {
            if !is_proposition {
                continue;
            }
            // A proposition generic over types names its declaration as the
            // application's base (`same_count<T>`); its arguments are types,
            // resolved with the others.
            if let TypeReference::Generic(generic) = argument {
                let storage = &mut generic.storage;
                if !storage.base_symbol.is_valid() {
                    storage.base_symbol =
                        crate::resolution::names::lookup::top_level_symbol_for_source(
                            symbols,
                            SymbolKind::Proposition,
                            &storage.base_name,
                        );
                }
                continue;
            }
            let TypeReference::Named { symbol, name, .. } = argument else {
                continue;
            };
            let local = local_type_parameters
                .iter()
                .find(|parameter| parameter.name.as_str() == name.as_str())
                .map(|parameter| parameter.symbol)
                .unwrap_or_else(SymbolHandle::invalid);
            *symbol = if local.is_valid() {
                local
            } else {
                crate::resolution::names::lookup::top_level_symbol_for_source(
                    symbols,
                    SymbolKind::Proposition,
                    name,
                )
            };
        }
    }

    pub(in crate::resolution::names) fn assign_type_reference_symbol_with_locals_and_constraints(
        symbols: &SymbolTable,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        type_constraints: &Arena<TypeConstraint>,
        local_type_parameters: &[TypeParameter],
        type_reference: &mut TypeReference,
    ) {
        assign_type_reference_symbol_with_context(
            symbols,
            child_type_references,
            type_constraints,
            local_type_parameters,
            type_reference,
        );
    }

    fn assign_type_reference_symbol_with_context(
        symbols: &SymbolTable,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        type_constraints: &Arena<TypeConstraint>,
        local_type_parameters: &[TypeParameter],
        type_reference: &mut TypeReference,
    ) {
        assign_type_reference_with_definitions(
            symbols,
            child_type_references,
            type_constraints,
            local_type_parameters,
            type_reference,
            &[],
        );
    }

    pub(in crate::resolution::names) fn assign_type_reference_with_definitions(
        symbols: &SymbolTable,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        type_constraints: &Arena<crate::source_resolved::types::TypeConstraint>,
        local_type_parameters: &[crate::source_resolved::data::TypeParameter],
        type_reference: &mut crate::source_resolved::types::TypeReference,
        definition_references: &[source_text::SourceSpan],
    ) {
        match type_reference {
            TypeReference::Reference(reference) => {
                assign_type_reference_handle_symbol_with_context(
                    symbols,
                    child_type_references,
                    type_constraints,
                    local_type_parameters,
                    reference.referee,
                    definition_references,
                );
            }
            TypeReference::Constrained(constrained) => {
                assign_type_reference_handle_symbol_with_context(
                    symbols,
                    child_type_references,
                    type_constraints,
                    local_type_parameters,
                    constrained.base_type,
                    definition_references,
                );
                for constraint in type_constraints.span_or_empty(constrained.constraints) {
                    let TypeConstraint::Domain(domain) = constraint else {
                        continue;
                    };
                    if domain.receiving_application.is_valid() {
                        let selected =
                            crate::resolution::names::lookup::top_level_symbol_for_source(
                                symbols,
                                SymbolKind::Domain,
                                &domain.name,
                            );
                        crate::resolution::constants::bind_receiving_application(
                            child_type_references,
                            domain.receiving_application,
                            &domain.name,
                            selected,
                            domain.arguments,
                        );
                    }
                    assign_type_arguments_with_definitions(
                        symbols,
                        child_type_references,
                        type_constraints,
                        local_type_parameters,
                        domain.arguments,
                        definition_references,
                    );
                }
            }
            TypeReference::FixedArray(fixed_array) => {
                assign_type_reference_handle_symbol_with_context(
                    symbols,
                    child_type_references,
                    type_constraints,
                    local_type_parameters,
                    fixed_array.element_type,
                    definition_references,
                );
                if let FixedArrayLength::Expression(value) = fixed_array.length {
                    assign_type_reference_handle_symbol_with_context(
                        symbols,
                        child_type_references,
                        type_constraints,
                        local_type_parameters,
                        value,
                        definition_references,
                    );
                }
                let from_definition = matches!(&fixed_array.length, crate::source_resolved::types::FixedArrayLength::ConstParameter { name, .. } if definition_references.contains(&name.source_span()));
                assign_fixed_array_length_symbol(
                    symbols,
                    if from_definition {
                        &[]
                    } else {
                        local_type_parameters
                    },
                    &mut fixed_array.length,
                );
            }
            TypeReference::Slice(slice) => {
                assign_type_reference_handle_symbol_with_context(
                    symbols,
                    child_type_references,
                    type_constraints,
                    local_type_parameters,
                    slice.element_type,
                    definition_references,
                );
            }
            TypeReference::Generic(generic) => {
                generic.base_symbol =
                    if definition_references.contains(&generic.base_name.source_span()) {
                        top_level_type_symbol_for_source(symbols, &generic.base_name)
                    } else {
                        resolve_type_symbol(symbols, local_type_parameters, &generic.base_name)
                    };
                if !generic.supplied_operand_owner.is_valid() {
                    crate::resolution::constants::bind_receiving_application(
                        child_type_references,
                        generic.receiving_application,
                        &generic.base_name,
                        generic.base_symbol,
                        generic.arguments,
                    );
                }
                /*
                    The width of `u<N>` is a const argument, and the level of
                    `core::Type<u>` / `core::Strict<u>` is a level binder, so its
                    name reads a value binder, never a type. Each other argument
                    takes its role from the selected declaration's binder, which
                    the value pass knows.
                */
                if symbols.integer_family(generic.base_symbol).is_some()
                    || symbols
                        .universe_sort_for_symbol(generic.base_symbol)
                        .is_some()
                {
                    for handle in generic.arguments.handles() {
                        if let TypeReference::Named { symbol, name, .. } =
                            child_type_references.get_mut(handle)
                        {
                            let binders = if definition_references.contains(&name.source_span()) {
                                &[][..]
                            } else {
                                local_type_parameters
                            };
                            *symbol = resolve_value_in_type_symbol(symbols, binders, name);
                        }
                    }
                } else {
                    assign_type_arguments_with_definitions(
                        symbols,
                        child_type_references,
                        type_constraints,
                        local_type_parameters,
                        generic.arguments,
                        definition_references,
                    );
                }
            }
            TypeReference::ConstExpression(_) => {}
            crate::source_resolved::types::TypeReference::Named { symbol, name, .. } => {
                *symbol = if definition_references.contains(&name.source_span()) {
                    top_level_type_symbol_for_source(symbols, name)
                } else {
                    resolve_type_symbol(symbols, local_type_parameters, name)
                };
            }
            crate::source_resolved::types::TypeReference::AliasUse {
                expansion,
                application,
                definition_references: own_references,
                ..
            } => {
                assign_type_reference_with_definitions(
                    symbols,
                    child_type_references,
                    type_constraints,
                    local_type_parameters,
                    application,
                    definition_references,
                );
                let mut references = definition_references.to_vec();
                references.extend_from_slice(own_references);
                assign_type_reference_with_definitions(
                    symbols,
                    child_type_references,
                    type_constraints,
                    local_type_parameters,
                    expansion,
                    &references,
                );
            }
            // The callable declaration resolves its formals once in its own
            // scope. A holder does not lend its local namespace to that type.
            TypeReference::Callable { .. } | TypeReference::Unit => {}
        }
    }

    fn assign_fixed_array_length_symbol(
        symbols: &SymbolTable,
        local_type_parameters: &[TypeParameter],
        length: &mut FixedArrayLength,
    ) {
        match length {
            FixedArrayLength::ConstParameter { symbol, name } => {
                *symbol = resolve_value_in_type_symbol(symbols, local_type_parameters, name);
            }
            FixedArrayLength::ConstCall { machine, name } => {
                let entry = resolve_free_machine_entry_state_symbol(symbols, name);
                *machine = if entry.is_valid() {
                    symbols.get(entry).parent
                } else {
                    SymbolHandle::invalid()
                };
            }
            FixedArrayLength::Literal(_) | FixedArrayLength::Expression(_) => {}
        }
    }

    fn assign_type_parameter_constraint_symbols(
        symbols: &SymbolTable,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        type_constraints: &Arena<TypeConstraint>,
        local_type_parameters: &[TypeParameter],
        type_parameters: &mut [TypeParameter],
    ) {
        for parameter in type_parameters {
            let (TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference }) = &mut parameter.kind
            else {
                continue;
            };
            assign_type_reference_symbol_with_locals_and_constraints(
                symbols,
                child_type_references,
                type_constraints,
                local_type_parameters,
                type_reference,
            );
        }
    }

    fn assign_type_reference_handle_symbol_with_context(
        symbols: &SymbolTable,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        type_constraints: &Arena<crate::source_resolved::types::TypeConstraint>,
        local_type_parameters: &[crate::source_resolved::data::TypeParameter],
        handle: Handle<crate::source_resolved::types::TypeReference>,
        definition_references: &[source_text::SourceSpan],
    ) {
        let mut type_reference = std::mem::take(child_type_references.get_mut(handle));
        assign_type_reference_with_definitions(
            symbols,
            child_type_references,
            type_constraints,
            local_type_parameters,
            &mut type_reference,
            definition_references,
        );
        *child_type_references.get_mut(handle) = type_reference;
    }

    fn assign_type_arguments_with_definitions(
        symbols: &SymbolTable,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        type_constraints: &Arena<crate::source_resolved::types::TypeConstraint>,
        local_type_parameters: &[crate::source_resolved::data::TypeParameter],
        arguments: HandleSpan<crate::source_resolved::types::TypeReference>,
        definition_references: &[source_text::SourceSpan],
    ) {
        for handle in arguments.handles() {
            assign_type_reference_handle_symbol_with_context(
                symbols,
                child_type_references,
                type_constraints,
                local_type_parameters,
                handle,
                definition_references,
            );
        }
    }

    pub(in crate::resolution::names) fn assign_type_reference_argument_symbols_with_constraints(
        symbols: &SymbolTable,
        child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
        type_constraints: &Arena<TypeConstraint>,
        local_type_parameters: &[TypeParameter],
        arguments: HandleSpan<TypeReference>,
    ) {
        for handle in arguments.handles() {
            let mut argument = take(child_type_references.get_mut(handle));
            assign_type_reference_symbol_with_context(
                symbols,
                child_type_references,
                type_constraints,
                local_type_parameters,
                &mut argument,
            );
            *child_type_references.get_mut(handle) = argument;
        }
    }

    /// Boundary applications use ordinary type and value lookup in the author's
    /// declaration. A named integer actual takes the value role from its slot.
    pub(crate) fn bind_service_application_arguments(
        program: &mut SymbolResolvedTrees,
        first_service: usize,
        first_trait: usize,
    ) -> Result<(), Vec<diagnostics::Diagnostic>> {
        use crate::resolution::names::{runtime_callable_types, scopes};
        let applications = program
            .service_reaches
            .definitions()
            .iter()
            .skip(first_service)
            .filter_map(|row| {
                row.application.as_ref().map(|application| {
                    (
                        application.lexical_owner,
                        row.symbol,
                        application.arguments.arguments,
                    )
                })
            })
            .chain(
                program
                    .traits
                    .iter()
                    .skip(first_trait)
                    .filter(|child| child.is_boundary)
                    .flat_map(|child| {
                        program
                            .trait_requirements(child.requires)
                            .iter()
                            .map(|parent| (child.symbol, parent.symbol, parent.arguments))
                    }),
            )
            .filter(|(_, _, arguments)| !arguments.is_empty())
            .collect::<Vec<_>>();
        if applications.is_empty() {
            return Ok(());
        }
        let captured = scopes::DeclarationTypeScopes::of(program)?;
        let attached = scopes::attached_machines(program);
        let roles = scopes::BinderRoles::of(program, &program.symbols);
        for (owner, target, arguments) in applications {
            let local = runtime_callable_types::owner_parameters(
                program,
                &program.symbols,
                &captured,
                &Default::default(),
                owner,
                Vec::new(),
            )
            .map_err(|diagnostic| vec![diagnostic])?;
            if program.trait_definition(target).is_none() {
                continue;
            }
            let tables = &mut program.tables;
            let declarations = &mut tables.declarations;
            let context = scopes::ContractScopeContext {
                attached_machines: &attached,
                binder_roles: &roles,
                resolution_indexes: &program.resolution_indexes,
                data_definitions: &program.roots.data_definitions,
                type_aliases: &program.roots.type_aliases,
                conformances: &program.roots.conformances,
                traits: &program.roots.traits,
                operand_owners: &tables.types.operand_lifetime_owners,
                data_members: &declarations.data_members,
                data_type_parameters: &declarations.data_type_parameters,
                data_payload_fields: &declarations.data_payload_fields,
                type_constraints: &tables.types.constraints,
            };
            let scope = context.scope(
                owner,
                scopes::LexicalRequirements::none(),
                &local,
                SymbolHandle::invalid(),
                None,
                &[],
            );
            let actuals = &mut declarations.child_type_references;
            assign_type_reference_argument_symbols_with_constraints(
                &program.symbols,
                actuals,
                &tables.types.constraints,
                &local,
                arguments,
            );
            super::value_expressions::assign_type_argument_value_expression_symbols(
                &program.symbols,
                &scope,
                target,
                &mut tables.bodies.expressions,
                actuals,
                arguments,
            );
        }
        Ok(())
    }

    /*
        A name in type position reads only the type role
        (`wiki/spec/language/modules.md#builtin-type-names`): a generic binder
        that introduces a value, callable or operation record never hides a type,
        so with `const u32: Player` or `const u32: Transform` in scope `u32` here
        is still the builtin type.
    */
    fn resolve_type_symbol(
        symbols: &SymbolTable,
        local_type_parameters: &[TypeParameter],
        name: &DiagnosticName,
    ) -> SymbolHandle {
        local_type_parameters
            .iter()
            .rev()
            .find(|parameter| {
                parameter.name.as_str() == name.as_str()
                    && introduces_type(symbols, &parameter.kind)
            })
            .map(|parameter| parameter.symbol)
            .unwrap_or_else(|| top_level_type_symbol_for_source(symbols, name))
    }

    pub(in crate::resolution::names) fn introduces_type(
        symbols: &SymbolTable,
        kind: &TypeParameterKind,
    ) -> bool {
        match kind {
            TypeParameterKind::Type | TypeParameterKind::SomeType => true,
            TypeParameterKind::Value {
                type_reference: TypeReference::Generic(application),
            } => symbols
                .universe_sort_for_symbol(application.base_symbol)
                .is_some(),
            TypeParameterKind::Implementation
            | TypeParameterKind::Const { .. }
            | TypeParameterKind::Value { .. }
            | TypeParameterKind::Proof { .. }
            | TypeParameterKind::Machine { .. }
            | TypeParameterKind::Proposition { .. } => false,
        }
    }

    /*
        A value named inside a type, such as an array extent or an integer
        width, reads only the value role in the declaration's own binders and
        then its constants. A type never stands in for a missing value. Where
        the type sits in a machine, the value pass rebinds the same name in the
        machine's complete lexical scope, so a parameter or local still hides a
        same-spelled constant.
    */
    pub(in crate::resolution::names) fn resolve_value_in_type_symbol(
        symbols: &SymbolTable,
        local_type_parameters: &[TypeParameter],
        name: &DiagnosticName,
    ) -> SymbolHandle {
        local_type_parameters
            .iter()
            .find(|parameter| {
                parameter.name.as_str() == name.as_str() && introduces_value(&parameter.kind)
            })
            .map(|parameter| parameter.symbol)
            .unwrap_or_else(|| top_level_symbol_for_source(symbols, SymbolKind::Const, name))
    }

    pub(in crate::resolution::names) fn introduces_value(kind: &TypeParameterKind) -> bool {
        matches!(
            kind,
            TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
        )
    }

    /*
        A selected declaration operand may retain type handles instead of
        paths. Resolve its entire type graph in the selecting declaration's
        scope before static argument selection.
    */
    fn assign_static_operand_types(
        symbols: &SymbolTable,
        types: &mut crate::source_resolved::types::TypeReferenceArena,
        constraints: &Arena<TypeConstraint>,
        parameters: &[TypeParameter],
        argument: &mut StaticMachineArgument,
    ) {
        if argument.type_reference.is_valid() {
            let mut reference = take(types.get_mut(argument.type_reference));
            assign_type_reference_symbol_with_locals_and_constraints(
                symbols,
                types,
                constraints,
                parameters,
                &mut reference,
            );
            *types.get_mut(argument.type_reference) = reference;
        }
        if let Some(application) = &mut argument.application {
            for nested in &mut application.arguments {
                assign_static_operand_types(symbols, types, constraints, parameters, nested);
            }
        }
    }
}
mod queries {
    use crate::source_symbols::SymbolTable;
    use arena::Arena;
    use symbols::{SymbolHandle, SymbolKind};

    use crate::resolution::names::lookup::child_symbol_by_kinds;
    use crate::resolution::names::scopes::MachineScope;
    use crate::source_resolved::name::DiagnosticName;
    use crate::source_resolved::types::TypeReference;

    fn type_reference_symbol(
        child_type_references: &Arena<TypeReference>,
        type_reference: &TypeReference,
    ) -> SymbolHandle {
        match type_reference {
            crate::source_resolved::types::TypeReference::AliasUse { expansion, .. } => {
                type_reference_symbol(child_type_references, expansion)
            }
            crate::source_resolved::types::TypeReference::Reference(reference) => {
                type_reference_symbol(
                    child_type_references,
                    child_type_references.get(reference.referee),
                )
            }
            TypeReference::Constrained(constrained) => type_reference_symbol(
                child_type_references,
                child_type_references.get(constrained.base_type),
            ),
            TypeReference::FixedArray(fixed_array) => type_reference_symbol(
                child_type_references,
                child_type_references.get(fixed_array.element_type),
            ),
            TypeReference::Slice(slice) => type_reference_symbol(
                child_type_references,
                child_type_references.get(slice.element_type),
            ),
            TypeReference::Generic(generic) => generic.base_symbol,
            TypeReference::ConstExpression(_) | TypeReference::Callable { .. } => {
                SymbolHandle::invalid()
            }
            TypeReference::Named { symbol, .. } => *symbol,
            TypeReference::Unit => SymbolHandle::invalid(),
        }
    }

    pub(in crate::resolution::names) fn call_target_for_type_reference(
        machine: &MachineScope<'_>,
        symbols: &SymbolTable,
        child_type_references: &Arena<TypeReference>,
        type_reference: &TypeReference,
        target: &DiagnosticName,
    ) -> SymbolHandle {
        let type_symbol = type_reference_symbol(child_type_references, type_reference);
        if type_symbol.is_valid() && symbols.get(type_symbol).kind == SymbolKind::Trait {
            return machine
                .lexical_requirements
                .select_in(symbols, type_symbol, target.as_str());
        }
        let direct_child =
            child_symbol_by_kinds(symbols, type_symbol, &[SymbolKind::State], target.as_str());
        if direct_child.is_valid() {
            return direct_child;
        }

        if type_symbol.is_valid() && matches!(symbols.get(type_symbol).kind, SymbolKind::Data) {
            return machine.attached_call_target(symbols, type_symbol, target);
        }

        SymbolHandle::invalid()
    }
}
mod value_expressions {
    /*
        Type-bound value expressions use their declaration's ordinary value namespace.
        Type/domain names retain declaration lookup; index expressions must resolve
        lexical subjects before a later phase can establish that their value is static.
    */

    use crate::source_resolved::{
        expression::ExpressionTable,
        signature::StateParameter,
        types::{FixedArrayLength, TypeConstraint, TypeReference},
    };
    use crate::source_symbols::SymbolTable;
    use arena::{Arena, Handle};
    use symbols::{SymbolHandle, SymbolKind};

    use crate::resolution::names::expressions::lexical_value_head;
    use crate::resolution::names::scopes::MachineScope;
    use crate::source_resolved::data::DataMember;
    use crate::source_resolved::name::DiagnosticName;

    /*
        Constant and field types contain the same value expressions as parameter types.
        Resolve them after declaration and type identities exist, before typing can
        copy an unresolved call into a constant position. Data owns its generic and
        field names but has no machine activation: no state parameters or locals are
        in scope. Field references remain symbolic, not same-spelled global constants.
    */
    pub(in crate::resolution::names) fn assign_declaration_type_value_expression_symbols(
        program: &mut crate::source_resolved::SymbolResolvedTrees,
        symbols: &SymbolTable,
    ) {
        let attached_machines = crate::resolution::names::scopes::attached_machines(program);
        let binder_roles = crate::resolution::names::scopes::BinderRoles::of(program, symbols);
        let declarations = &mut program.tables.declarations;
        let applications = program
            .roots
            .data_definitions
            .iter()
            .filter_map(|declaration| {
                declaration.cleanup_selection.as_ref().map(|selection| {
                    (
                        declaration.symbol,
                        declaration.type_parameters,
                        selection.clone(),
                    )
                })
            })
            .chain(
                program
                    .roots
                    .domain_definitions
                    .iter()
                    .flat_map(|declaration| {
                        declaration
                            .cleanup_selection
                            .iter()
                            .chain(declaration.access_policy.iter())
                            .map(move |selection| {
                                (
                                    declaration.symbol,
                                    declaration.type_parameters,
                                    selection.clone(),
                                )
                            })
                    }),
            )
            .collect::<Vec<_>>();
        for (owner, parameters, selection) in applications {
            let scope = MachineScope {
                symbol: owner,
                lexical_requirements: crate::resolution::names::scopes::LexicalRequirements::none(),
                attached_machines: &attached_machines,
                binder_roles: &binder_roles,
                resolution_indexes: &program.resolution_indexes,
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
            crate::resolution::names::expressions::assign_static_arguments_type_symbols(
                symbols,
                &scope,
                &[],
                SymbolHandle::invalid(),
                &mut program.tables.bodies.expressions,
                &mut declarations.child_type_references,
                std::slice::from_ref(&selection),
            );
        }
        let mut resolve_trait_arguments = |owner, parameters, target, arguments| {
            let scope = MachineScope {
                symbol: owner,
                lexical_requirements: crate::resolution::names::scopes::LexicalRequirements::none(),
                attached_machines: &attached_machines,
                binder_roles: &binder_roles,
                resolution_indexes: &program.resolution_indexes,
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
        for conformance in program.roots.conformances.iter() {
            resolve_trait_arguments(
                conformance.symbol,
                conformance.type_parameters,
                conformance.trait_symbol,
                conformance.arguments,
            );
        }
        for declaration in program.roots.traits.iter() {
            let parents = declarations
                .trait_requirements
                .span_or_empty(declaration.requires);
            for parent in parents.iter().chain(declaration.refines.iter()) {
                resolve_trait_arguments(
                    declaration.symbol,
                    declaration.type_parameters,
                    parent.symbol,
                    parent.arguments,
                );
            }
        }
        program
            .roots
            .const_declarations
            .for_each_mut(|declaration| {
                let scope = MachineScope {
                    symbol: declaration.symbol,
                    lexical_requirements:
                        crate::resolution::names::scopes::LexicalRequirements::none(),
                    attached_machines: &attached_machines,
                    binder_roles: &binder_roles,
                    resolution_indexes: &program.resolution_indexes,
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
                if let Some(declared_type) = &mut declaration.declared_type {
                    assign_type_value_expression_symbols(
                        symbols,
                        &scope,
                        &[],
                        SymbolHandle::invalid(),
                        &mut program.tables.bodies.expressions,
                        &mut declarations.child_type_references,
                        declared_type,
                    );
                }
            });
        let mut resolve_declaration_type = |owner, formals, reference: &mut TypeReference| {
            let parameters = declarations.data_type_parameters.span_or_empty(formals);
            let scope = MachineScope {
                symbol: owner,
                lexical_requirements: crate::resolution::names::scopes::LexicalRequirements::none(),
                attached_machines: &attached_machines,
                binder_roles: &binder_roles,
                resolution_indexes: &program.resolution_indexes,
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
        let mut alias_expansions = Vec::new();
        for alias in program.roots.type_aliases.iter() {
            let mut expansion = alias.expansion.clone();
            resolve_declaration_type(alias.symbol, alias.type_parameters, &mut expansion);
            alias_expansions.push(expansion);
        }
        program.roots.domain_definitions.for_each_mut(|domain| {
            resolve_declaration_type(
                domain.symbol,
                domain.type_parameters,
                &mut domain.target_type,
            );
        });
        let mut alias_expansions = alias_expansions.into_iter();
        program.roots.type_aliases.for_each_mut(|alias| {
            alias.expansion = alias_expansions.next().expect("unchanged alias roster");
        });
        let mut field_updates = Vec::new();
        let mut payload_updates = Vec::new();
        for definition in program.roots.data_definitions.iter() {
            let members = declarations.data_members.span_or_empty(definition.members);
            let mut scope = MachineScope {
                symbol: definition.symbol,
                lexical_requirements: crate::resolution::names::scopes::LexicalRequirements::none(),
                attached_machines: &attached_machines,
                binder_roles: &binder_roles,
                resolution_indexes: &program.resolution_indexes,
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
    pub(in crate::resolution::names) fn assign_type_argument_value_expression_symbols(
        symbols: &SymbolTable,
        scope: &MachineScope<'_>,
        target: SymbolHandle,
        expressions: &mut ExpressionTable,
        child_types: &mut crate::source_resolved::types::TypeReferenceArena,
        arguments: arena::HandleSpan<TypeReference>,
    ) {
        for argument in arguments.handles() {
            let mut reference = child_types.get(argument).clone();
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
    pub(in crate::resolution::names) fn bind_binder_value_arguments(
        symbols: &SymbolTable,
        expressions: &mut ExpressionTable,
        declared: &dyn Fn(SymbolHandle) -> Option<Vec<crate::source_resolved::data::TypeParameter>>,
        child_types: &mut crate::source_resolved::types::TypeReferenceArena,
        binders: &[crate::source_resolved::data::TypeParameter],
        type_reference: &TypeReference,
    ) {
        let TypeReference::Generic(generic) = type_reference else {
            return;
        };
        if crate::resolution::names::mathematical::bind_sort_level(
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
                &parameters,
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
            let nested = child_types.get(handle).clone();
            bind_binder_value_arguments(
                symbols,
                expressions,
                declared,
                child_types,
                binders,
                &nested,
            );
        }
    }

    /// The selected declaration determines each non-type argument slot's role:
    /// values read through `value_lookup`, while callable and implementation
    /// slots read matching binders or declarations without letting types hide them.
    pub(in crate::resolution::names) fn bind_named_slot_arguments(
        symbols: &SymbolTable,
        scope_symbol: SymbolHandle,
        local_type_parameters: &[crate::source_resolved::data::TypeParameter],
        parameters: &[crate::source_resolved::data::TypeParameter],
        child_types: &mut crate::source_resolved::types::TypeReferenceArena,
        arguments: arena::HandleSpan<TypeReference>,
        value_lookup: impl Fn(&DiagnosticName) -> Option<SymbolHandle>,
    ) {
        use crate::resolution::names::scopes::BinderRole;
        for (formal, actual) in parameters.iter().zip(arguments.handles()) {
            let TypeReference::Named { symbol, name, .. } = child_types.get_mut(actual) else {
                continue;
            };
            match BinderRole::of(&formal.kind) {
                BinderRole::Value => {
                    if let Some(selected) = value_lookup(name) {
                        *symbol = selected;
                    }
                }
                role @ (BinderRole::Callable | BinderRole::Implementation) => {
                    let selected = resolve_non_value_slot_argument(
                        symbols,
                        scope_symbol,
                        local_type_parameters,
                        role,
                        name,
                    );
                    if selected.is_valid() {
                        *symbol = selected;
                    }
                }
                BinderRole::Type | BinderRole::Declaration => {}
            }
        }
    }

    pub(in crate::resolution::names) fn resolve_non_value_slot_argument(
        symbols: &SymbolTable,
        scope_symbol: SymbolHandle,
        local_type_parameters: &[crate::source_resolved::data::TypeParameter],
        role: crate::resolution::names::scopes::BinderRole,
        name: &DiagnosticName,
    ) -> SymbolHandle {
        use crate::resolution::names::scopes::BinderRole;
        use crate::source_resolved::data::TypeParameterKind;
        let members = name
            .as_str()
            .split("::")
            .map(|member| DiagnosticName::from_str(member, name.source_span()))
            .collect::<Vec<_>>();
        if let [single] = members.as_slice()
            && let Some(binder) = local_type_parameters.iter().rev().find(|parameter| {
                parameter.name.as_str() == single.as_str()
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
            })
        {
            return binder.symbol;
        }
        crate::resolution::names::targets::resolve_static_machine_argument_symbol(
            symbols,
            scope_symbol,
            &members,
            role,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::resolution::names) fn assign_type_value_expression_symbols(
        symbols: &SymbolTable,
        machine: &MachineScope<'_>,
        parameters: &[StateParameter],
        state_symbol: SymbolHandle,
        expressions: &mut ExpressionTable,
        child_types: &mut crate::source_resolved::types::TypeReferenceArena,
        type_reference: &mut TypeReference,
    ) {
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
        if crate::resolution::names::mathematical::bind_sort_level(
            symbols,
            child_types,
            expressions,
            machine.type_parameters,
            type_reference,
        ) {
            return;
        }
        let mut child = |handle: Handle<TypeReference>| {
            let mut reference = child_types.get(handle).clone();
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
                    && let Some(selected) =
                        resolve_index_subject(symbols, machine, parameters, name)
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
                crate::resolution::constants::bind_receiving_application(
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
                        if let TypeReference::Named { symbol, name, .. } =
                            child_types.get_mut(argument)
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
                        .iter()
                        .find(|data| data.symbol == owner)
                        .map(|data| data.type_parameters),
                    SymbolKind::Trait => machine
                        .traits
                        .iter()
                        .find(|declaration| declaration.symbol == owner)
                        .map(|declaration| declaration.type_parameters),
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
                for constraint in machine
                    .type_constraints
                    .span_or_empty(constrained.constraints)
                {
                    match constraint {
                        TypeConstraint::Domain(domain) => {
                            for handle in domain.arguments.handles() {
                                let mut reference = child_types.get(handle).clone();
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
                        TypeConstraint::Named(_) | TypeConstraint::ArithmeticDomain(_) => {}
                    }
                }
            }
            TypeReference::ConstExpression(expression) => {
                if !expression.supplied_operand_owner.is_valid()
                    && !expression.lexical_owner.is_valid()
                {
                    expression.lexical_owner = machine.symbol;
                }
                crate::resolution::names::expressions::assign_expression_with_declaration_references(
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
                definition_references,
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
                let mut references = declaration_references.to_vec();
                references.extend_from_slice(definition_references);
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
            TypeReference::Named { .. } | TypeReference::Callable { .. } | TypeReference::Unit => {}
        }
    }

    /*
        A cast or static argument can refer to constraints in the program's
        type table. Bind its type names and value expressions before replacing
        the child reference.
    */
    pub(in crate::resolution::names) fn reassign_type_reference_symbols_and_values(
        symbols: &SymbolTable,
        machine: &MachineScope<'_>,
        parameters: &[StateParameter],
        state_symbol: SymbolHandle,
        expressions: &mut ExpressionTable,
        child_types: &mut crate::source_resolved::types::TypeReferenceArena,
        handle: Handle<TypeReference>,
    ) {
        let mut type_reference = child_types.get(handle).clone();
        crate::resolution::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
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
        Re-assign symbols on a cloned child type reference, then write it back —
        the tail every symbol-only reassign site repeats.
    */
    pub(in crate::resolution::names) fn reassign_type_reference_symbols(
        symbols: &SymbolTable,
        child_types: &mut crate::source_resolved::types::TypeReferenceArena,
        type_constraints: &Arena<TypeConstraint>,
        local_type_parameters: &[crate::source_resolved::data::TypeParameter],
        handle: Handle<TypeReference>,
    ) {
        let mut type_reference = child_types.get(handle).clone();
        crate::resolution::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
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
    pub(in crate::resolution::names) fn assign_domain_index_values(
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
        let crate::resolution::names::DomainMembership::Unique(domain) =
            crate::resolution::names::membership_domain_lookup(
                symbols,
                domain_name.as_str(),
                domain_name.source_span(),
            )
        else {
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
                crate::resolution::names::scopes::BinderRole::Value => {
                    let selected = if declaration_references.contains(&name.source_span()) {
                        Some(
                            crate::resolution::names::lookup::top_level_symbol_for_source(
                                symbols,
                                SymbolKind::Const,
                                name,
                            ),
                        )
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
                role @ (crate::resolution::names::scopes::BinderRole::Callable
                | crate::resolution::names::scopes::BinderRole::Implementation) => {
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
                    if selected.is_valid() {
                        *symbol = selected;
                    }
                }
                crate::resolution::names::scopes::BinderRole::Type
                | crate::resolution::names::scopes::BinderRole::Declaration => {}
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
        let members = name
            .as_str()
            .split("::")
            .map(|member| DiagnosticName::from_str(member, name.source_span()))
            .collect::<Vec<_>>();
        let (head_name, suffix) = members.split_first()?;
        let (_, declared) = crate::resolution::names::paths::resolve_state_scoped_members(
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
                crate::resolution::names::paths::resolve_path_members_from_head(
                    symbols, lexical, suffix,
                )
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
                crate::resolution::names::paths::resolve_path_members_from_head(
                    symbols, declared, suffix,
                )
                .last()
                .copied()
                .unwrap_or_else(SymbolHandle::invalid),
            );
        }
        let selected = crate::resolution::names::targets::resolve_static_machine_argument_symbol(
            symbols,
            machine.symbol,
            &members,
            crate::resolution::names::scopes::BinderRole::Value,
        );
        (selected.is_valid()
            && matches!(
                symbols.get(selected).kind,
                SymbolKind::Const | SymbolKind::Variant
            ))
        .then_some(selected)
    }

    #[cfg(test)]
    mod subject_binding_tests {
        /* Alias arguments bind source subjects under the same frontier as data. */

        use super::*;
        use crate::resolution::names::scopes::{LexicalRequirements, attached_machines};
        use crate::source_resolved::{
            SymbolResolvedTrees,
            data::{DataDefinition, DataDefinitionStorage, TypeParameter, TypeParameterKind},
            statement::{LocalData, LocalDataStorage, Statement},
            type_aliases::TypeAliasDefinition,
            types::{GenericTypeReference, GenericTypeReferenceStorage},
        };
        use crate::source_symbols::SymbolTableBuilder;
        use source_text::SourceSpan;
        use symbols::SymbolNameRef;

        fn name(value: &str) -> DiagnosticName {
            DiagnosticName::from_str(value, SourceSpan::default())
        }

        fn named(symbol: SymbolHandle, value: &str) -> TypeReference {
            TypeReference::Named {
                supplied_operand_owner: Default::default(),
                symbol,
                name: name(value),
            }
        }

        #[test]
        fn alias_subjects_use_exact_headers_roles_and_lexical_frontiers() {
            for (data, copies, other_alias) in [
                (true, 1, false),
                (false, 0, false),
                (false, 1, false),
                (false, 2, false),
                (false, 1, true),
            ] {
                let mut builder = SymbolTableBuilder::default();
                let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
                let roots = builder.insert_children(
                    root,
                    crate::source_symbols::builtin_type_symbols()
                        .into_iter()
                        .chain([
                            (SymbolKind::Data, SymbolNameRef::Static("Record")),
                            (SymbolKind::TypeAlias, SymbolNameRef::Static("Alias")),
                            (SymbolKind::Module, SymbolNameRef::Static("other")),
                            (SymbolKind::Const, SymbolNameRef::Static("index")),
                        ]),
                );
                let u64_symbol = roots.handle_at(symbols::BuiltinTypeAtom::U64.ordinal() as u32);
                let record = roots.handle_at(symbols::BUILTIN_TYPE_COUNT as u32);
                let alias = roots.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 1);
                let other = roots.handle_at(symbols::BUILTIN_TYPE_COUNT as u32 + 2);
                let descendants = builder.insert_children(
                    other,
                    [
                        (SymbolKind::TypeAlias, SymbolNameRef::Static("Alias")),
                        (SymbolKind::Machine, SymbolNameRef::Static("owner")),
                    ],
                );
                let absent_alias = descendants.handle_at(0);
                let owner = descendants.handle_at(1);
                let state = builder
                    .insert_children(owner, [(SymbolKind::State, SymbolNameRef::Static("entry"))])
                    .start();
                let subjects = builder.insert_children(
                    state,
                    [
                        (SymbolKind::Parameter, SymbolNameRef::Static("index")),
                        (SymbolKind::Local, SymbolNameRef::Static("index")),
                    ],
                );
                let parameter = subjects.handle_at(0);
                let local = subjects.handle_at(1);
                let mut header_symbols = Vec::new();
                for declaration in [record, alias] {
                    header_symbols.push(builder.insert_children(
                        declaration,
                        [
                            (
                                SymbolKind::TypeParameter,
                                SymbolNameRef::Static("ValueSlot"),
                            ),
                            (
                                SymbolKind::TypeParameter,
                                SymbolNameRef::Static("ConstSlot"),
                            ),
                            (SymbolKind::TypeParameter, SymbolNameRef::Static("TypeSlot")),
                        ],
                    ));
                }
                let symbols = builder.finish();
                let mut program = SymbolResolvedTrees {
                    symbols: symbols.clone(),
                    ..Default::default()
                };
                let carrier = named(u64_symbol, "u64");
                let mut spans = Vec::new();
                for symbols in header_symbols {
                    spans.push(
                        program
                            .tables
                            .declarations
                            .data_type_parameters
                            .insert_many([
                                TypeParameter {
                                    symbol: symbols.handle_at(0),
                                    name: name("ValueSlot"),
                                    kind: TypeParameterKind::Value {
                                        type_reference: carrier.clone(),
                                    },
                                    ..Default::default()
                                },
                                TypeParameter {
                                    symbol: symbols.handle_at(1),
                                    name: name("ConstSlot"),
                                    kind: TypeParameterKind::Const {
                                        type_reference: carrier.clone(),
                                    },
                                    ..Default::default()
                                },
                                TypeParameter {
                                    symbol: symbols.handle_at(2),
                                    name: name("TypeSlot"),
                                    ..Default::default()
                                },
                            ]),
                    );
                }
                program.roots.data_definitions.push(DataDefinition {
                    symbol: record,
                    name: name("Record"),
                    storage: DataDefinitionStorage {
                        type_parameters: spans[0],
                        ..Default::default()
                    },
                    ..Default::default()
                });
                for _ in 0..copies {
                    program.roots.type_aliases.push(TypeAliasDefinition {
                        symbol: alias,
                        name: name("Alias"),
                        type_parameters: spans[1],
                        ..Default::default()
                    });
                }
                let attached = attached_machines(&program);
                let binder_roles =
                    crate::resolution::names::scopes::BinderRoles::of(&program, &symbols);
                let parameter = StateParameter {
                    symbol: parameter,
                    name: name("index"),
                    type_reference: carrier.clone(),
                    ..Default::default()
                };
                let prior = [Statement::LocalData(LocalData {
                    symbol: local,
                    name: name("index"),
                    storage: LocalDataStorage {
                        type_reference: carrier.clone(),
                        ..Default::default()
                    },
                })];
                for has_prior in [false, true] {
                    let arguments = program
                        .tables
                        .declarations
                        .child_type_references
                        .insert_many([
                            named(SymbolHandle::invalid(), "index"),
                            named(SymbolHandle::invalid(), "index"),
                            named(SymbolHandle::invalid(), "index"),
                        ]);
                    let target = if data {
                        record
                    } else if other_alias {
                        absent_alias
                    } else {
                        alias
                    };
                    let mut application = TypeReference::Generic(GenericTypeReference {
                        storage: GenericTypeReferenceStorage {
                            base_symbol: target,
                            base_name: name(if data { "Record" } else { "Alias" }),
                            arguments,
                            ..Default::default()
                        },
                    });
                    let scope = MachineScope {
                        symbol: owner,
                        lexical_requirements: LexicalRequirements::none(),
                        attached_machines: &attached,
                        binder_roles: &binder_roles,
                        resolution_indexes: &program.resolution_indexes,
                        type_parameters: &[],
                        attached_data_symbol: SymbolHandle::invalid(),
                        inherited_data_members: None,
                        owned_data: &[],
                        prior_statements: if has_prior { &prior } else { &[] },
                        contract_result_data: SymbolHandle::invalid(),
                        data_definitions: &program.roots.data_definitions,
                        type_aliases: &program.roots.type_aliases,
                        conformances: &program.roots.conformances,
                        traits: &program.roots.traits,
                        operand_owners: &program.tables.types.operand_lifetime_owners,
                        data_members: &program.tables.declarations.data_members,
                        data_type_parameters: &program.tables.declarations.data_type_parameters,
                        data_payload_fields: &program.tables.declarations.data_payload_fields,
                        type_constraints: &program.tables.types.constraints,
                    };
                    assign_type_value_expression_symbols(
                        &symbols,
                        &scope,
                        std::slice::from_ref(&parameter),
                        state,
                        &mut program.tables.bodies.expressions,
                        &mut program.tables.declarations.child_type_references,
                        &mut application,
                    );
                    let expected = if data || (copies == 1 && !other_alias) {
                        if has_prior { local } else { parameter.symbol }
                    } else {
                        SymbolHandle::invalid()
                    };
                    for (ordinal, expected) in [expected, expected, SymbolHandle::invalid()]
                        .into_iter()
                        .enumerate()
                    {
                        assert!(
                            matches!(program.tables.declarations.child_type_references.get(arguments.handle_at(ordinal as u32)),
                    TypeReference::Named { symbol, .. } if *symbol == expected)
                        );
                    }
                }
            }
        }
    }
}

pub(in crate::resolution::names) use value_expressions::{
    assign_declaration_type_value_expression_symbols, assign_domain_index_values,
    assign_type_argument_value_expression_symbols, assign_type_value_expression_symbols,
    bind_binder_value_arguments, bind_named_slot_arguments, reassign_type_reference_symbols,
    reassign_type_reference_symbols_and_values, resolve_non_value_slot_argument,
};

pub(in crate::resolution::names) use assignment::{
    assign_generic_application_origin_symbols,
    assign_machine_declaration_identity_argument_symbols,
    assign_proposition_family_argument_symbols, assign_trait_bound_slot_argument_symbols,
    assign_trait_implementation_argument_symbols,
    assign_type_reference_argument_symbols_with_constraints,
    assign_type_reference_symbol_with_locals_and_constraints, assign_type_reference_symbols,
    assign_type_reference_with_definitions, introduces_type, resolve_value_in_type_symbol,
};
pub(in crate::resolution::names) use queries::call_target_for_type_reference;

pub(crate) use assignment::{
    assign_nominal_machine_requirement_arguments, bind_service_application_arguments,
};
