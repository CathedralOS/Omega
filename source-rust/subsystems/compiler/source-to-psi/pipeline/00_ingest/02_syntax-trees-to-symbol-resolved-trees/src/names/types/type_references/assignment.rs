use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::{JoinedPath, SymbolTable};
use crate::tables::resolved_declarations;
use arena::{Handle, HandleSpan, RetainedArena as Arena};
use symbols::{SymbolHandle, SymbolKind};

use crate::names::lookup::{
    diagnostic_path_source_span, top_level_symbol_for_source, top_level_type_symbol_for_source,
};
use crate::names::scopes::evidence_type_parameters;
use crate::names::targets::resolve_free_machine_entry_state_symbol;
use crate::source_resolved::data::DataMember;
use crate::source_resolved::data::TypeParameter;
use crate::source_resolved::data::TypeParameterKind;
use crate::source_resolved::expression::StaticMachineArgument;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::proposition::PropositionBinderKind;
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
pub(in crate::names) fn assign_generic_application_origin_symbols(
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

const SLOT_FLAG_IMPLEMENTATION: u8 = 1 << 0;
const SLOT_FLAG_PROPOSITION: u8 = 1 << 1;
const SLOT_FLAG_MACHINE_IDENTITY: u8 = 1 << 2;

/*
    Packed per-trait parameter slot bitmasks in one flat sorted table:
    eliminates three separate `Vec<(SymbolHandle, Vec<bool>)>` allocations and
    replaces O(T) linear scans with O(log T) binary search.
*/
struct TraitParameterSlotTable {
    traits: Vec<(SymbolHandle, u32, u32)>,
    flags: Vec<u8>,
}

impl TraitParameterSlotTable {
    fn of(program: &SymbolResolvedTrees, symbols: &SymbolTable) -> Self {
        let mut traits = Vec::with_capacity(program.roots.traits.len());
        let mut flags = Vec::new();
        for trait_definition in program.roots.traits.iter() {
            if !trait_definition.symbol.is_valid() {
                continue;
            }
            let parameters = resolved_declarations(program)
                .data_type_parameters
                .span_or_empty(trait_definition.type_parameters);
            let start = flags.len() as u32;
            for parameter in parameters {
                let mut mask = 0u8;
                if crate::names::scopes::BinderRole::of(symbols, &parameter.kind)
                    == crate::names::scopes::BinderRole::Implementation
                {
                    mask |= SLOT_FLAG_IMPLEMENTATION;
                }
                if matches!(parameter.kind, TypeParameterKind::Proposition { .. }) {
                    mask |= SLOT_FLAG_PROPOSITION;
                }
                if matches!(
                    parameter.kind,
                    TypeParameterKind::Machine { .. } | TypeParameterKind::Proof { .. }
                ) {
                    mask |= SLOT_FLAG_MACHINE_IDENTITY;
                }
                flags.push(mask);
            }
            let end = flags.len() as u32;
            if start < end {
                traits.push((trait_definition.symbol, start, end));
            }
        }
        traits.sort_by_key(|(symbol, _, _)| symbol.arena_index());
        Self { traits, flags }
    }

    fn slots_for(&self, trait_symbol: SymbolHandle) -> Option<&[u8]> {
        if !trait_symbol.is_valid() {
            return None;
        }
        let position = self
            .traits
            .binary_search_by_key(&trait_symbol.arena_index(), |(symbol, _, _)| {
                symbol.arena_index()
            })
            .ok()?;
        let (symbol, start, end) = self.traits[position];
        (symbol == trait_symbol).then(|| &self.flags[start as usize..end as usize])
    }
}

fn assign_packed_trait_slot_arguments(
    symbols: &SymbolTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    local_type_parameters: &[TypeParameter],
    trait_symbol: SymbolHandle,
    arguments: HandleSpan<TypeReference>,
    slot_table: &TraitParameterSlotTable,
    active_mask: u8,
) {
    let Some(slots) = slot_table.slots_for(trait_symbol) else {
        return;
    };
    for (argument, &flags) in child_type_references
        .span_mut_or_empty(arguments)
        .iter_mut()
        .zip(slots)
    {
        let matched = flags & active_mask;
        if matched == 0 {
            continue;
        }
        if (matched & SLOT_FLAG_IMPLEMENTATION) != 0 {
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
        if (matched & SLOT_FLAG_PROPOSITION) != 0 {
            if let TypeReference::Generic(generic) = argument {
                let storage = &mut generic.storage;
                if !storage.base_symbol.is_valid() {
                    storage.base_symbol = crate::names::lookup::top_level_symbol_for_source(
                        symbols,
                        SymbolKind::MathematicalDefinition,
                        &storage.base_name,
                    );
                }
            } else if let TypeReference::Named { symbol, name, .. } = argument {
                let local = local_type_parameters
                    .iter()
                    .find(|parameter| parameter.name.as_str() == name.as_str())
                    .map(|parameter| parameter.symbol)
                    .unwrap_or_else(SymbolHandle::invalid);
                *symbol = if local.is_valid() {
                    local
                } else {
                    crate::names::lookup::top_level_symbol_for_source(
                        symbols,
                        SymbolKind::MathematicalDefinition,
                        name,
                    )
                };
            }
        }
        if (matched & SLOT_FLAG_MACHINE_IDENTITY) != 0
            && let TypeReference::Named { symbol, name, .. } = argument
        {
            let local = local_type_parameters
                .iter()
                .find(|parameter| parameter.name.as_str() == name.as_str())
                .map(|parameter| parameter.symbol)
                .unwrap_or_else(SymbolHandle::invalid);
            if local.is_valid() {
                *symbol = local;
            } else {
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
    }
}

/*
    Resolve nominal bound arguments in the same lexical declaration scopes as
    signatures and bodies. A symbol's parent is not a capture ownership proof.
*/
pub(crate) fn assign_nominal_machine_requirement_arguments(
    program: &mut SymbolResolvedTrees,
) -> Result<(), Vec<diagnostics::Diagnostic>> {
    use crate::names::scopes::{DeclarationTypeScopes, declaration_type_scope};
    use crate::source_resolved::data::{
        MachineParameterContract, TypeParameter, TypeParameterKind,
    };
    struct ArgumentScope {
        trait_definition: SymbolHandle,
        arguments: HandleSpan<TypeReference>,
        parameters: Vec<TypeParameter>,
    }
    fn has_machine_or_proof_parameter(parameters: &[TypeParameter]) -> bool {
        parameters.iter().any(|parameter| {
            matches!(
                parameter.kind,
                TypeParameterKind::Machine { .. } | TypeParameterKind::Proof { .. }
            )
        })
    }
    fn collect(
        program: &SymbolResolvedTrees,
        parameters: &[TypeParameter],
        inherited: &[TypeParameter],
        scopes: &mut Vec<ArgumentScope>,
    ) {
        if !has_machine_or_proof_parameter(parameters) {
            return;
        }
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
        let machine_parameters = program.machine_type_parameters(machine);
        if !has_machine_or_proof_parameter(machine_parameters) {
            continue;
        }
        let attached = program
            .data_definitions
            .by_symbol(machine.attached_data_symbol)
            .map_or(&[][..], |data| {
                program.data_type_parameters(data.type_parameters)
            });
        let mut inherited = declaration_type_scope(captures.parameters(machine.symbol), attached);
        inherited.extend(evidence_type_parameters(&machine.conformance_bounds));
        collect(program, machine_parameters, &inherited, &mut scopes);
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
    if scopes.is_empty() {
        return Ok(());
    }
    let slot_table = TraitParameterSlotTable::of(program, &program.symbols);
    let all_slots = SLOT_FLAG_IMPLEMENTATION | SLOT_FLAG_PROPOSITION | SLOT_FLAG_MACHINE_IDENTITY;
    for scope in scopes {
        assign_type_reference_argument_symbols_with_constraints(
            &program.symbols,
            &mut program.tables.declarations.child_type_references,
            &program.tables.types.constraints,
            &scope.parameters,
            scope.arguments,
        );
        assign_packed_trait_slot_arguments(
            &program.symbols,
            &mut program.tables.declarations.child_type_references,
            &scope.parameters,
            scope.trait_definition,
            scope.arguments,
            &slot_table,
            all_slots,
        );
    }
    Ok(())
}

fn lookup_cleanup_machine(
    cleanup_entries: &[(SymbolHandle, SymbolHandle)],
    entry: SymbolHandle,
) -> Option<SymbolHandle> {
    let position = cleanup_entries
        .binary_search_by_key(&entry.arena_index(), |(candidate, _)| {
            candidate.arena_index()
        })
        .ok()?;
    let (candidate, machine) = cleanup_entries[position];
    (candidate == entry).then_some(machine)
}

pub(in crate::names) fn assign_type_reference_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
    openings: &mut crate::names::runtime_callable_types::CallableOpenings,
) {
    let needs_cleanup_entries = program
        .data_definitions
        .iter()
        .any(|data| data.cleanup_selection.is_some())
        || program
            .domain_definitions
            .iter()
            .any(|domain| domain.cleanup_selection.is_some());
    let mut cleanup_entries = if needs_cleanup_entries {
        program
            .machines
            .iter()
            .filter_map(|machine| {
                let entry = program.machine_state_handles(machine.states).first()?;
                Some((program.machine_state(*entry).symbol, machine.symbol))
            })
            .collect::<Vec<_>>()
    } else {
        Vec::new()
    };
    cleanup_entries.sort_by_key(|(entry, _)| entry.arena_index());
    let slot_table = TraitParameterSlotTable::of(program, symbols);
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
                crate::names::targets::assign_static_argument_symbols(
                    symbols,
                    declaration_symbol,
                    &type_parameters,
                    selection,
                    false,
                );
                if let Some(machine) = lookup_cleanup_machine(&cleanup_entries, selection.symbol) {
                    selection.symbol = machine;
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
                        &[SymbolKind::MathematicalDefinition],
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
                            &[SymbolKind::MathematicalDefinition],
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
                    assign_packed_trait_slot_arguments(
                        symbols,
                        child_type_references,
                        &type_parameters,
                        selection.trait_symbol,
                        selection.trait_arguments,
                        &slot_table,
                        SLOT_FLAG_PROPOSITION | SLOT_FLAG_MACHINE_IDENTITY,
                    );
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
                            && symbols.fixed_core_declaration_for_symbol(application.base_symbol)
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

    let wire_field_handles: Vec<_> = program
        .tables
        .declarations
        .wire_members
        .iter()
        .filter_map(|(handle, member)| matches!(member, WireMember::Field(_)).then_some(handle))
        .collect();
    for handle in wire_field_handles {
        let WireMember::Field(field) = program.tables.declarations.wire_members.get_mut(handle)
        else {
            continue;
        };
        assign_type_reference_symbol_with_locals_and_constraints(
            symbols,
            child_type_references,
            type_constraints,
            &[],
            &mut field.type_reference,
        );
    }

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
            crate::names::targets::assign_static_argument_symbols(
                symbols,
                domain.symbol,
                &type_parameters,
                selection,
                false,
            );
        }
        if let Some(selection) = &mut domain.cleanup_selection
            && let Some(machine) = lookup_cleanup_machine(&cleanup_entries, selection.symbol)
        {
            selection.symbol = machine;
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
    });

    let all_slots = SLOT_FLAG_IMPLEMENTATION | SLOT_FLAG_PROPOSITION | SLOT_FLAG_MACHINE_IDENTITY;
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
        assign_packed_trait_slot_arguments(
            symbols,
            child_type_references,
            &local_type_parameters,
            conformance.trait_symbol,
            conformance.arguments,
            &slot_table,
            all_slots,
        );
    });
}

/*
    Reclassify arguments in declaration-identity machine slots after the
    selected trait has supplied their categories. Type-reference parsing keeps
    `Trait::requirement` as one delimiter-safe named leaf; this pass binds that
    leaf to the exact State symbol without pretending it is a runtime type.
    Assign the implementation, proposition, and machine-identity slot symbols
    of one conformance-bound argument list: look up the bound trait in the slot
    tables, then delegate each kind to its argument walker.
*/
#[allow(clippy::too_many_arguments)]
pub(in crate::names) fn assign_trait_bound_slot_argument_symbols(
    symbols: &SymbolTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    local_type_parameters: &[TypeParameter],
    bound_trait_symbol: SymbolHandle,
    arguments: HandleSpan<TypeReference>,
    trait_implementation_slots: &[(SymbolHandle, Vec<bool>)],
    trait_proposition_slots: &[(SymbolHandle, Vec<bool>)],
    trait_machine_identity_slots: &[(SymbolHandle, Vec<bool>)],
) {
    assign_trait_implementation_argument_symbols(
        symbols,
        child_type_references,
        local_type_parameters,
        bound_trait_symbol,
        arguments,
        trait_implementation_slots,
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
    A trait's ordered binder slots classify its written arguments. Ordinary
    type lookup excludes code maps; only an implementation slot (either legacy
    `Impl satisfies Trait` or `const Impl: Trait`) can select one. Lexical
    binders shadow global declarations even when their kind is wrong, so
    checking diagnoses the selected binder rather than admitting a fallback.
*/
pub(in crate::names) fn assign_trait_implementation_argument_symbols(
    symbols: &SymbolTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    local_type_parameters: &[TypeParameter],
    trait_symbol: SymbolHandle,
    arguments: HandleSpan<TypeReference>,
    trait_implementation_slots: &[(SymbolHandle, Vec<bool>)],
) {
    if !trait_symbol.is_valid() {
        return;
    }
    let Some((_, implementation_slots)) = trait_implementation_slots
        .iter()
        .find(|(symbol, _)| *symbol == trait_symbol)
    else {
        return;
    };
    for (argument, &is_implementation) in child_type_references
        .span_mut_or_empty(arguments)
        .iter_mut()
        .zip(implementation_slots)
    {
        if !is_implementation {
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
            .unwrap_or_else(|| top_level_symbol_for_source(symbols, SymbolKind::Conformance, name));
    }
}

pub(in crate::names) fn assign_machine_declaration_identity_argument_symbols(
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

pub(in crate::names) fn assign_proposition_family_argument_symbols(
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
                storage.base_symbol = crate::names::lookup::top_level_symbol_for_source(
                    symbols,
                    SymbolKind::MathematicalDefinition,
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
            crate::names::lookup::top_level_symbol_for_source(
                symbols,
                SymbolKind::MathematicalDefinition,
                name,
            )
        };
    }
}

pub(in crate::names) fn assign_type_reference_symbol_with_locals_and_constraints(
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

pub(in crate::names) fn assign_type_reference_with_definitions(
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
                    let selected = crate::names::lookup::top_level_symbol_for_source(
                        symbols,
                        SymbolKind::Domain,
                        &domain.name,
                    );
                    crate::constants::bind_receiving_application(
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
                // An extent names a value: a supplied argument such as `N` in
                // `[u8; N]` after a callable alias expands is the const
                // binder `N`, as if written there, never a type of that name.
                if let TypeReference::Named { name, .. } = child_type_references.get(value) {
                    let binders = if definition_references.contains(&name.source_span()) {
                        &[][..]
                    } else {
                        local_type_parameters
                    };
                    let symbol = resolve_value_in_type_symbol(symbols, binders, name);
                    if symbol.is_valid() {
                        fixed_array.length = FixedArrayLength::ConstParameter {
                            symbol,
                            name: name.clone(),
                        };
                    }
                } else {
                    assign_type_reference_handle_symbol_with_context(
                        symbols,
                        child_type_references,
                        type_constraints,
                        local_type_parameters,
                        value,
                        definition_references,
                    );
                }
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
                crate::constants::bind_receiving_application(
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
            provenance,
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
            if provenance.definition_references.is_empty() {
                assign_type_reference_with_definitions(
                    symbols,
                    child_type_references,
                    type_constraints,
                    local_type_parameters,
                    expansion,
                    definition_references,
                );
            } else if definition_references.is_empty() {
                assign_type_reference_with_definitions(
                    symbols,
                    child_type_references,
                    type_constraints,
                    local_type_parameters,
                    expansion,
                    &provenance.definition_references,
                );
            } else {
                let mut references = Vec::with_capacity(
                    definition_references.len() + provenance.definition_references.len(),
                );
                references.extend_from_slice(definition_references);
                references.extend_from_slice(&provenance.definition_references);
                assign_type_reference_with_definitions(
                    symbols,
                    child_type_references,
                    type_constraints,
                    local_type_parameters,
                    expansion,
                    &references,
                );
            }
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

pub(in crate::names) fn assign_type_reference_argument_symbols_with_constraints(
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
    use crate::names::{runtime_callable_types, scopes};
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
    let slot_table = TraitParameterSlotTable::of(program, &program.symbols);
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
        assign_packed_trait_slot_arguments(
            &program.symbols,
            actuals,
            &local,
            target,
            arguments,
            &slot_table,
            SLOT_FLAG_IMPLEMENTATION,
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
            parameter.name.as_str() == name.as_str() && introduces_type(symbols, &parameter.kind)
        })
        .map(|parameter| parameter.symbol)
        .unwrap_or_else(|| top_level_type_symbol_for_source(symbols, name))
}

pub(in crate::names) fn introduces_type(symbols: &SymbolTable, kind: &TypeParameterKind) -> bool {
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
pub(in crate::names) fn resolve_value_in_type_symbol(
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
        .unwrap_or_else(|| {
            symbols
                .find_top_level_by_name_and_kinds_from_source(
                    name.as_str(),
                    &[
                        SymbolKind::Const,
                        SymbolKind::Conformance,
                        SymbolKind::Machine,
                    ],
                    name.source_span(),
                )
                .unwrap_or_else(SymbolHandle::invalid)
        })
}

pub(in crate::names) fn introduces_value(kind: &TypeParameterKind) -> bool {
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
