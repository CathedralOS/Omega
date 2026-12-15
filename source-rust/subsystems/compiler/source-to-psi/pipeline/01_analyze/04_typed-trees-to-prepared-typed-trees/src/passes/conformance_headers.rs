use crate::source_state::references::DeclarationSelection;
use crate::source_state::trait_definition::{
    AppliedTraitScope, Conformance, TraitApplicationEnvironment,
};
use crate::source_state::{TypedTrees, signature};
use symbols::SymbolHandle;

struct HeaderRequest {
    environment: TraitApplicationEnvironment,
    supplying_owner: SymbolHandle,
    required: SymbolHandle,
}

fn conformance_is_demanded(selection: &DeclarationSelection, conformance: &Conformance) -> bool {
    selection.contains(conformance.symbol)
        || conformance
            .rows
            .iter()
            .any(|row| selection.contains(row.realization_machine))
}

fn request_open_header(
    program: &TypedTrees,
    receiver: &AppliedTraitScope<'_>,
    required: &signature::StateSignature,
    requests: &mut Vec<HeaderRequest>,
) {
    if required.type_parameters.is_empty()
        && !receiver.keeps_declared_signatures(program)
        && program.require_receiving_trait_operands(receiver).is_ok()
        && program
            .closed_requirement_in_scope(receiver, required.symbol)
            .is_none()
    {
        requests.push(HeaderRequest {
            environment: receiver.environment(),
            supplying_owner: receiver.argument_owner,
            required: required.symbol,
        });
    }
}

fn collect_conformance_requests<'program>(
    program: &'program TypedTrees,
    conformance: &Conformance,
    root: &AppliedTraitScope<'program>,
    requests: &mut Vec<HeaderRequest>,
) {
    let keeps_declared = root.keeps_declared_signatures(program);
    let direct_only = root.declaration.refines.is_none() && root.declaration.requires.is_empty();
    if keeps_declared && direct_only {
        return;
    }
    for row in &conformance.rows {
        if keeps_declared && row.declaring_trait == root.declaration.symbol {
            continue;
        }
        // With no inherited scopes the root is the only possible receiver.
        // Borrow its substitutions instead of cloning them for each row.
        let inherited;
        let receiver = if direct_only {
            if row.declaring_trait != root.declaration.symbol {
                continue;
            }
            root
        } else {
            let Some(scope) = root.declaring_scope(program, row.declaring_trait) else {
                continue;
            };
            inherited = scope;
            &inherited
        };
        if let Some((owner, required)) = program.trait_machine_signature(row.requirement)
            && owner.symbol == receiver.declaration.symbol
        {
            request_open_header(program, receiver, required, requests);
        }
    }
}

/// Prepare closed requirement headers for a single concrete conformance right
/// after it is synthesized, so static-record operands referencing it during
/// specialization can immediately resolve its applied member signatures.
pub(crate) fn prepare_for_conformance(
    program: &mut TypedTrees,
    symbol: SymbolHandle,
) -> Result<(), &'static str> {
    let mut requests = Vec::new();
    if let Some(conformance) = program.conformance_by_symbol(symbol)
        && conformance.type_parameters.is_empty()
        && conformance.lifetime_parameters.is_empty()
        && !conformance.rows.is_empty()
        && let Some(root) = AppliedTraitScope::from_conformance(program, conformance)
    {
        collect_conformance_requests(program, conformance, &root, &mut requests);
    }
    instantiate_requests(program, requests)
}

fn refined_conformance_bounds<'program>(
    program: &'program TypedTrees,
    root: &AppliedTraitScope<'program>,
) -> impl Iterator<Item = AppliedTraitScope<'program>> {
    program
        .trait_type_parameters(root.declaration)
        .iter()
        .filter_map(move |parameter| root.bound_scope(program, parameter.symbol))
        .filter(|bound| bound.declaration.refines.is_some())
}

/// A concrete conformance supplies its required header even when no
/// source call enters the member. Close the same requirement as an
/// explicit call using the row's declaring (possibly inherited) scope.
pub(crate) fn prepare(
    program: &mut TypedTrees,
    demanded: Option<&DeclarationSelection>,
    original_machines: usize,
    original_conformances: usize,
) -> Result<(), String> {
    let mut requests = Vec::new();
    let mut roots = Vec::new();
    for (position, conformance) in program.conformances().iter().enumerate() {
        if position < original_conformances
            && demanded.is_some_and(|selection| !conformance_is_demanded(selection, conformance))
        {
            continue;
        }
        let Some(root) = AppliedTraitScope::from_conformance(program, conformance) else {
            continue;
        };
        if conformance.type_parameters.is_empty()
            && conformance.lifetime_parameters.is_empty()
            && !conformance.rows.is_empty()
        {
            collect_conformance_requests(program, conformance, &root, &mut requests);
        }
        roots.extend(refined_conformance_bounds(program, &root));
    }
    for (position, machine) in program.machines().iter().enumerate() {
        if position < original_machines
            && demanded.is_some_and(|selection| !selection.contains(machine.symbol))
        {
            continue;
        }
        for edge in program.machine_trait_conformances(machine) {
            if edge.arguments.is_empty() && edge.trait_lifetime_arguments.is_empty() {
                continue;
            }
            if let Some((owner, required)) =
                program.trait_machine_signature(edge.requirement_symbol)
                && owner.symbol == edge.symbol
                && let Some(receiver) =
                    AppliedTraitScope::from_machine_conformance(program, machine, edge)
            {
                request_open_header(program, &receiver, required, &mut requests);
            }
        }
        for formal in program.machine_type_parameters(machine) {
            if let crate::source_state::data::TypeParameterKind::Const { type_reference } =
                formal.kind
                && let Some(bound) = program
                    .static_record_schema(type_reference, program.symbols.get(formal.symbol).parent)
                && bound.declaration.refines.is_some()
            {
                roots.push(bound);
            }
        }
    }
    for receipt in program.machine_specializations.iter() {
        for (_, bound) in program.refined_record_arguments(receipt)? {
            roots.push(bound);
        }
    }
    if !roots.is_empty() {
        for bound in &roots {
            bound.try_visit(program, &mut |scope| {
                for required in program.trait_machine_signatures(scope.declaration) {
                    if scope.refines_requirement(program, required)
                        && required.type_parameters.is_empty()
                        && program.require_receiving_trait_operands(scope).is_ok()
                        && program
                            .closed_requirement_in_scope(scope, required.symbol)
                            .is_none()
                    {
                        requests.push(HeaderRequest {
                            environment: scope.environment(),
                            supplying_owner: scope.argument_owner,
                            required: required.symbol,
                        });
                    }
                }
                Ok(())
            })?;
        }
        let signatures = program.applied_callable_signature_requests(roots);
        signatures.apply(program)?;
    }
    instantiate_requests(program, requests).map_err(String::from)
}

fn instantiate_requests(
    program: &mut TypedTrees,
    requests: Vec<HeaderRequest>,
) -> Result<(), &'static str> {
    if requests.is_empty() {
        return Ok(());
    }
    for HeaderRequest {
        environment,
        supplying_owner,
        required,
    } in requests
    {
        let receiver = environment
            .scope(program)
            .ok_or("conformance lost its declaring receiver")?;
        if program
            .closed_requirement_in_scope(&receiver, required)
            .is_some()
        {
            continue;
        }
        let name = program
            .trait_machine_signature(required)
            .map(|(_, signature)| signature.name.clone())
            .unwrap_or_else(|| {
                crate::source_state::name::Identifier::generated(program.symbols.name(required))
            });
        let operands = program.materialize_trait_application_arguments(&environment)?;
        let application =
            program
                .expression_table
                .retain_static_machine_application(required, name, &[]);
        let row = program
            .expression_table
            .static_machine_application_mut(application);
        row.lexical_owner = supplying_owner;
        row.binding_declaration = required;
        program
            .expression_table
            .set_static_machine_application_lifetimes(application, required, &[]);
        program.instantiate_requirement_application(
            &environment,
            required,
            &operands,
            application,
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::trait_definition::{ConformanceRow, ConformanceRowSource};
    use crate::source_state::{
        data::TypeParameter, trait_definition::TraitDefinition, types::TypeReferenceNode,
    };
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn refined_bounds_follow_parameter_order_and_keep_the_receiving_owner() {
        use crate::source_state::machine::GenericConformanceBound;
        use crate::source_state::trait_definition::TraitRequirement;

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            [
                (SymbolKind::Trait, SymbolNameRef::Static("Transfer")),
                (SymbolKind::Trait, SymbolNameRef::Static("Stream")),
                (SymbolKind::Trait, SymbolNameRef::Static("Readable")),
                (SymbolKind::Trait, SymbolNameRef::Static("Writable")),
                (
                    SymbolKind::Conformance,
                    SymbolNameRef::Static("UnitTransfer"),
                ),
            ],
        );
        let transfer = declarations.start();
        let stream = declarations.handle_at(1);
        let readable = declarations.handle_at(2);
        let writable = declarations.handle_at(3);
        let owner = declarations.handle_at(4);
        let parameters = symbols.insert_children(
            transfer,
            [
                (SymbolKind::TypeParameter, SymbolNameRef::Static("Source")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("Buffer")),
                (
                    SymbolKind::TypeParameter,
                    SymbolNameRef::Static("Destination"),
                ),
            ],
        );
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        program.push_trait_definition(TraitDefinition {
            symbol: stream,
            ..Default::default()
        });
        for symbol in [readable, writable] {
            program.push_trait_definition(TraitDefinition {
                symbol,
                refines: Some(TraitRequirement {
                    symbol: stream,
                    ..Default::default()
                }),
                ..Default::default()
            });
        }
        let type_parameters = program
            .data_type_parameters
            .insert_many([0, 1, 2].map(|position| TypeParameter {
                symbol: parameters.handle_at(position),
                ..Default::default()
            }));
        let bound = |position, trait_symbol| GenericConformanceBound {
            binder: parameters.handle_at(position),
            binder_name: Default::default(),
            trait_symbol,
            trait_name: Default::default(),
            lifetime_arguments: Vec::new(),
            arguments: Vec::new(),
        };
        program.push_trait_definition(TraitDefinition {
            symbol: transfer,
            type_parameters,
            conformance_bounds: vec![bound(2, writable), bound(1, stream), bound(0, readable)],
            ..Default::default()
        });
        let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let conformance = Conformance {
            symbol: owner,
            trait_symbol: transfer,
            arguments: program
                .type_reference_table
                .insert_type_reference_handles([unit; 3]),
            ..Default::default()
        };
        let receiver = AppliedTraitScope::from_conformance(&program, &conformance).unwrap();
        let bounds = refined_conformance_bounds(&program, &receiver)
            .map(|scope| (scope.declaration.symbol, scope.argument_owner));
        assert!(bounds.eq([(readable, owner), (writable, owner)]));
    }

    #[test]
    fn direct_header_keeps_the_receiving_owner_and_substitutions() {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            [
                (SymbolKind::Trait, SymbolNameRef::Static("Transform")),
                (
                    SymbolKind::Conformance,
                    SymbolNameRef::Static("UnitTransform"),
                ),
            ],
        );
        let declaring_trait = declarations.handle_at(0);
        let owner = declarations.handle_at(1);
        let members = symbols.insert_children(
            declaring_trait,
            [
                (SymbolKind::TypeParameter, SymbolNameRef::Static("Item")),
                (SymbolKind::Machine, SymbolNameRef::Static("transform")),
            ],
        );
        let requirement = members.handle_at(1);
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let type_parameters = program.data_type_parameters.insert_many([TypeParameter {
            symbol: members.start(),
            ..Default::default()
        }]);
        let machines = program
            .trait_machine_signatures
            .insert_many([signature::StateSignature {
                symbol: requirement,
                ..Default::default()
            }]);
        program.push_trait_definition(TraitDefinition {
            symbol: declaring_trait,
            type_parameters,
            machines,
            ..Default::default()
        });
        let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let arguments = program
            .type_reference_table
            .insert_type_reference_handles([unit]);
        let conformance = Conformance {
            symbol: owner,
            trait_symbol: declaring_trait,
            arguments,
            rows: vec![ConformanceRow {
                declaring_trait,
                requirement,
                declaring_trait_name: Default::default(),
                requirement_name: Default::default(),
                realization_machine: Default::default(),
                realization_state: Default::default(),
                realization_name: Default::default(),
                source: ConformanceRowSource::Reference,
            }],
            ..Default::default()
        };
        let scope = AppliedTraitScope::from_conformance(&program, &conformance).unwrap();
        let mut requests = Vec::new();
        collect_conformance_requests(&program, &conformance, &scope, &mut requests);
        assert_eq!(requests.len(), 1);
        let request = &requests[0];
        assert_eq!(request.supplying_owner, owner);
        assert_eq!(request.required, requirement);
        assert_eq!(
            request.environment.scope(&program).unwrap().substitutions,
            [(members.start(), unit)]
        );
    }

    #[test]
    fn conformance_demand_tracks_the_owner_or_any_realization_by_full_handle() {
        let owner = SymbolHandle::from_parts(65, 4);
        let realization = SymbolHandle::from_parts(129, 7);
        let conformance = Conformance {
            symbol: owner,
            rows: vec![ConformanceRow {
                declaring_trait: SymbolHandle::from_parts(2, 1),
                declaring_trait_name: Default::default(),
                requirement: SymbolHandle::from_parts(3, 1),
                requirement_name: Default::default(),
                realization_machine: realization,
                realization_state: Default::default(),
                realization_name: Default::default(),
                source: ConformanceRowSource::Reference,
            }],
            ..Default::default()
        };
        let selected = |symbols| {
            conformance_is_demanded(&DeclarationSelection::from_symbols(symbols), &conformance)
        };
        assert!(selected([owner]));
        assert!(selected([realization]));
        assert!(!selected([SymbolHandle::from_parts(129, 6)]));
        let excluded = DeclarationSelection::from_symbols([owner, realization]);
        assert!(!conformance_is_demanded(
            &DeclarationSelection::all().excluding(&excluded),
            &conformance
        ));
    }
}
