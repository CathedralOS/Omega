/*
    Callable parameter types originate at exact selected static-argument uses.

    Declaration inference reads ordinary resolved calls, never current callers'
    implementations. A finite work list propagates complete originating types
    through forwarding binders. Every call remains in the ordinary body checker:
    its substituted argument contract must satisfy that published bound. Authored
    bounds are never rewritten, and an origin-free cycle publishes nothing.
*/

use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::data::{MachineParameterContract, TypeParameter, TypeParameterKind};
use crate::source_resolved::expression::{ExpressionNode, StaticMachineArgument};
use crate::source_resolved::statement::Statement;
use crate::source_resolved::types::{FixedArrayLength, TypeReference};
use arena::{Handle, HandleSpan};
use diagnostics::Diagnostic;
use source_text::SourceSpan;
use symbols::{SymbolHandle, SymbolKind};

pub(crate) fn pending(parameter: &TypeParameter) -> bool {
    matches!(
        parameter.kind,
        TypeParameterKind::Machine {
            contract: MachineParameterContract::Inferred
        }
    )
}

struct Use {
    receiving: Handle<TypeParameter>,
    forwarded: Handle<TypeParameter>,
    arguments: Vec<(SymbolHandle, TypeReference)>,
    selections: Vec<(SymbolHandle, Option<SymbolHandle>)>,
    source: SourceSpan,
}

#[derive(Clone)]
struct StructuralOrigin {
    parameter: Handle<TypeParameter>,
    arguments: Vec<(SymbolHandle, TypeReference)>,
    selections: Vec<(SymbolHandle, SymbolHandle)>,
}

struct Parameters {
    by_symbol: Vec<Option<(SymbolHandle, Handle<TypeParameter>)>>,
    inferred: Vec<bool>,
}

impl Parameters {
    fn new(program: &SymbolResolvedTrees) -> Self {
        let param_count = program.tables.declarations.data_type_parameters.len();
        let mut by_symbol = Vec::with_capacity(param_count + 1);
        // Handles are one-based physical slots; Arena::len counts live rows.
        // Grow from actual handles so retired slots cannot alias dense ordinals.
        let mut inferred = Vec::with_capacity(param_count + 1);
        for (handle, parameter) in program.tables.declarations.data_type_parameters.iter() {
            let slot = handle.arena_index() as usize;
            if inferred.len() <= slot {
                inferred.resize(slot + 1, false);
            }
            if !parameter.symbol.is_valid() {
                continue;
            }
            let index = parameter.symbol.arena_index() as usize;
            if by_symbol.len() <= index {
                by_symbol.resize(index + 1, None);
            }
            by_symbol[index] = Some((parameter.symbol, handle));
            inferred[slot] = pending(parameter);
        }
        Self {
            by_symbol,
            inferred,
        }
    }

    fn parameter(&self, symbol: SymbolHandle) -> Option<Handle<TypeParameter>> {
        self.by_symbol
            .get(symbol.arena_index() as usize)
            .copied()
            .flatten()
            .filter(|(selected, _)| *selected == symbol)
            .map(|(_, handle)| handle)
    }

    fn inferred(&self, symbol: SymbolHandle) -> Option<Handle<TypeParameter>> {
        let handle = self.parameter(symbol)?;
        self.inferred[handle.arena_index() as usize].then_some(handle)
    }
}

pub(crate) fn infer(
    program: &mut SymbolResolvedTrees,
    pending_parameters: &[Handle<TypeParameter>],
) -> Result<(), Vec<Diagnostic>> {
    // This lowering-owned inventory gates work, not the declaration catalog.
    // Synthesis before lowering goes through the same parameter allocator;
    // resolution-local copies occur while its source entry is still pending.
    // Enumerate all current rows below so copied pending contracts cannot escape
    // the unresolved-contract refusal. Published/retained bases have completed
    // this phase before becoming another resolution's declaration inputs.
    if pending_parameters.is_empty() {
        return Ok(());
    }
    let parameters = Parameters::new(program);
    let mut uses = Vec::new();
    for (_, expression) in program.tables.bodies.expressions.iter_expressions() {
        if let ExpressionNode::Call(call) = expression
            && !call.machine_arguments.is_empty()
        {
            collect_use(
                program,
                &parameters,
                call.target_symbol,
                &call.machine_arguments,
                call.target.source_span(),
                &mut uses,
            )
            .map_err(|error| vec![error])?;
        }
    }
    for (_, statement) in program.tables.declarations.state_statements.iter() {
        if let Statement::Call(call) = statement
            && !call.machine_arguments.is_empty()
        {
            collect_use(
                program,
                &parameters,
                call.target_symbol,
                &call.machine_arguments,
                call.target.source_span(),
                &mut uses,
            )
            .map_err(|error| vec![error])?;
        }
    }

    let mut diagnostics = Vec::new();
    if !uses.is_empty() {
        let mut dependents = vec![Vec::new(); parameters.inferred.len()];
        let mut ready = Vec::new();
        let mut pending_visit = Vec::new();
        let mut pending_seen = arena::HandleSet::new();
        let mut pending_out = Vec::new();
        for (index, usage) in uses.iter().enumerate() {
            collect_pending_contract_parameters(
                program,
                usage.receiving,
                &mut pending_visit,
                &mut pending_seen,
                &mut pending_out,
            );
            if pending_out.is_empty() {
                ready.push(index);
            } else {
                for &source in &pending_out {
                    dependents[source.arena_index() as usize].push(index);
                }
            }
        }
        // The use graph names the original declaration rows. Complete copies may
        // append nested parameters, but cannot introduce another inference demand.
        let mut structural_origins = vec![None; parameters.inferred.len()];
        let mut cursor = 0;
        while cursor < ready.len() {
            let usage = &uses[ready[cursor]];
            cursor += 1;
            if has_pending_contract_parameter(
                program,
                usage.receiving,
                &mut pending_visit,
                &mut pending_seen,
            ) {
                continue;
            }
            let receiving = program
                .tables
                .declarations
                .data_type_parameters
                .get(usage.receiving);
            let TypeParameterKind::Machine { contract } = &receiving.kind else {
                return Err(vec![error(
                    usage.source,
                    "a forwarded callable requires a callable parameter type at its selected use",
                )]);
            };
            if matches!(contract, MachineParameterContract::Structural(_)) {
                match infer_structural(program, &parameters, usage, &mut structural_origins) {
                    Ok(true) => {
                        ready
                            .extend_from_slice(&dependents[usage.forwarded.arena_index() as usize]);
                    }
                    Ok(false) => {}
                    Err(reason) => diagnostics.push(reason),
                }
                continue;
            }
            let MachineParameterContract::Nominal {
                trait_definition,
                requirement,
                trait_arguments,
                ..
            } = contract
            else {
                let message = match contract {
                    MachineParameterContract::RequirementIdentity => {
                        "a CallableInfo identity is not an originating callable parameter type"
                    }
                    _ => "a forwarded callable use lost its originating parameter type",
                };
                return Err(vec![error(usage.source, message)]);
            };
            let (trait_definition, requirement, trait_arguments) =
                (*trait_definition, *requirement, *trait_arguments);
            let destination = program
                .tables
                .declarations
                .data_type_parameters
                .get(usage.forwarded);
            if !pending(destination) {
                let TypeParameterKind::Machine {
                    contract:
                        MachineParameterContract::Nominal {
                            trait_definition: previous_trait,
                            requirement: previous_requirement,
                            trait_arguments: previous_arguments,
                            ..
                        },
                } = &destination.kind
                else {
                    return Err(vec![error(
                        usage.source,
                        "an inferred callable lost its published nominal route",
                    )]);
                };
                if *previous_trait != trait_definition || *previous_requirement != requirement {
                    diagnostics.push(error(
                        usage.source,
                        format!(
                            "inferred callable parameter `{}` has uses requiring different nominal requirement types `{}` and `{}`; one parameter carries one nominal route",
                            destination.name,
                            program.symbols.display_path(*previous_requirement, "::"),
                            program.symbols.display_path(requirement, "::"),
                        ),
                    ));
                    continue;
                }
                let previous_arguments = *previous_arguments;
                let compared_arguments = if usage.arguments.is_empty() {
                    trait_arguments
                } else {
                    program.copy_type_arguments(trait_arguments, &usage.arguments)
                };
                match same_type_arguments(
                    program,
                    previous_arguments,
                    compared_arguments,
                    usage.source,
                ) {
                    Ok(true) => {}
                    Ok(false) => {
                        let destination_name = &program
                            .tables
                            .declarations
                            .data_type_parameters
                            .get(usage.forwarded)
                            .name;
                        diagnostics.push(error(
                            usage.source,
                            format!(
                                "inferred callable parameter `{}` has conflicting substituted nominal arguments for `{}`: published [{}], required by this use [{}]",
                                destination_name,
                                program.symbols.display_path(requirement, "::"),
                                argument_names(program, previous_arguments),
                                argument_names(program, compared_arguments),
                            ),
                        ));
                    }
                    Err(reason) => diagnostics.push(reason),
                }
                continue;
            }
            let authored_path = match &program
                .tables
                .declarations
                .data_type_parameters
                .get(usage.receiving)
                .kind
            {
                TypeParameterKind::Machine {
                    contract: MachineParameterContract::Nominal { authored_path, .. },
                } => authored_path.clone(),
                _ => unreachable!("matched Nominal above"),
            };
            let trait_arguments = program.copy_type_arguments(trait_arguments, &usage.arguments);
            program
                .tables
                .declarations
                .data_type_parameters
                .get_mut(usage.forwarded)
                .kind = TypeParameterKind::Machine {
                contract: MachineParameterContract::Nominal {
                    trait_definition,
                    requirement,
                    authored_path,
                    trait_arguments,
                },
            };
            ready.extend_from_slice(&dependents[usage.forwarded.arena_index() as usize]);
        }
    }
    diagnostics.extend(program.tables.declarations.data_type_parameters.iter()
        .filter(|(_, parameter)| pending(parameter))
        .map(|(_, parameter)| error(parameter.name.source_span(), format!(
            "inferred callable parameter `{}` has no exact originating callable type; bare calls and forwarding cycles cannot supply one",
            parameter.name
        ))));
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

fn collect_pending_contract_parameters(
    program: &SymbolResolvedTrees,
    parameter: Handle<TypeParameter>,
    visit: &mut Vec<Handle<TypeParameter>>,
    seen: &mut arena::HandleSet<TypeParameter>,
    pending: &mut Vec<Handle<TypeParameter>>,
) {
    pending.clear();
    match &program
        .tables
        .declarations
        .data_type_parameters
        .get(parameter)
        .kind
    {
        TypeParameterKind::Machine {
            contract: MachineParameterContract::Inferred,
        } => {
            pending.push(parameter);
            return;
        }
        TypeParameterKind::Machine {
            contract: MachineParameterContract::Structural(signature),
        } => {
            if signature.type_parameters.is_empty() {
                return;
            }
        }
        _ => return,
    }
    visit.clear();
    seen.clear();
    visit.push(parameter);
    while let Some(handle) = visit.pop() {
        if !seen.insert(handle) {
            continue;
        }
        match &program
            .tables
            .declarations
            .data_type_parameters
            .get(handle)
            .kind
        {
            TypeParameterKind::Machine {
                contract: MachineParameterContract::Inferred,
            } => pending.push(handle),
            TypeParameterKind::Machine {
                contract: MachineParameterContract::Structural(signature),
            } => visit.extend(signature.type_parameters.handles()),
            _ => {}
        }
    }
}

fn has_pending_contract_parameter(
    program: &SymbolResolvedTrees,
    parameter: Handle<TypeParameter>,
    visit: &mut Vec<Handle<TypeParameter>>,
    seen: &mut arena::HandleSet<TypeParameter>,
) -> bool {
    match &program
        .tables
        .declarations
        .data_type_parameters
        .get(parameter)
        .kind
    {
        TypeParameterKind::Machine {
            contract: MachineParameterContract::Inferred,
        } => return true,
        TypeParameterKind::Machine {
            contract: MachineParameterContract::Structural(signature),
        } => {
            if signature.type_parameters.is_empty() {
                return false;
            }
        }
        _ => return false,
    }
    visit.clear();
    seen.clear();
    visit.push(parameter);
    while let Some(handle) = visit.pop() {
        if !seen.insert(handle) {
            continue;
        }
        match &program
            .tables
            .declarations
            .data_type_parameters
            .get(handle)
            .kind
        {
            TypeParameterKind::Machine {
                contract: MachineParameterContract::Inferred,
            } => return true,
            TypeParameterKind::Machine {
                contract: MachineParameterContract::Structural(signature),
            } => visit.extend(signature.type_parameters.handles()),
            _ => {}
        }
    }
    false
}

fn infer_structural(
    program: &mut SymbolResolvedTrees,
    parameters: &Parameters,
    usage: &Use,
    origins: &mut [Option<StructuralOrigin>],
) -> Result<bool, Diagnostic> {
    let selections = usage
        .selections
        .iter()
        .map(|&(formal, actual)| match actual {
            Some(symbol) => Ok((formal, symbol)),
            None => Err(error(
                usage.source,
                "inferred structural callable types with applied static selections are not implemented",
            )),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let origin = match origins[usage.receiving.arena_index() as usize].clone() {
        Some(origin) => StructuralOrigin {
            parameter: origin.parameter,
            arguments: origin
                .arguments
                .iter()
                .map(|(formal, actual)| {
                    let copied =
                        program.copy_type_reference_with_arguments(actual, &usage.arguments);
                    (*formal, copied)
                })
                .collect(),
            selections: origin
                .selections
                .iter()
                .map(|(formal, actual)| {
                    (
                        *formal,
                        selections
                            .iter()
                            .find(|(parameter, _)| parameter == actual)
                            .map_or(*actual, |(_, supplied)| *supplied),
                    )
                })
                .collect(),
        },
        None => StructuralOrigin {
            parameter: usage.receiving,
            arguments: usage.arguments.clone(),
            selections,
        },
    };
    let destination = program
        .tables
        .declarations
        .data_type_parameters
        .get(usage.forwarded);
    if !pending(destination) {
        let destination_name = destination.name.clone();
        let TypeParameterKind::Machine {
            contract: MachineParameterContract::Structural(existing),
        } = &destination.kind
        else {
            return Err(error(
                usage.source,
                format!(
                    "inferred callable parameter `{}` cannot combine a nominal requirement with a structural callable constraint",
                    destination_name
                ),
            ));
        };
        if let Some(previous) = &origins[usage.forwarded.arena_index() as usize]
            && previous.parameter == origin.parameter
            && previous
                .arguments
                .iter()
                .map(|(formal, _)| formal)
                .eq(origin.arguments.iter().map(|(formal, _)| formal))
            && previous.selections == origin.selections
            && same_type_refs_in_binders(
                program,
                previous.arguments.iter().map(|(_, actual)| actual),
                origin.arguments.iter().map(|(_, actual)| actual),
                &[],
                &[],
                usage.source,
            )?
        {
            return Ok(false);
        }
        let existing = existing.clone();
        let TypeParameterKind::Machine {
            contract: MachineParameterContract::Structural(incoming),
        } = &program
            .tables
            .declarations
            .data_type_parameters
            .get(origin.parameter)
            .kind
        else {
            return Err(error(
                usage.source,
                "an inferred structural callable lost its originating contract",
            ));
        };
        let incoming = incoming.clone();
        if has_enclosing_lifetime_parameters(program, parameters, incoming.symbol) {
            return Err(error(
                usage.source,
                "inference of structural callable types with an enclosing lifetime telescope is not implemented",
            ));
        }
        let (combined, changed) = combine_structural_signatures(
            program,
            &destination_name,
            existing,
            &incoming,
            &origin.arguments,
            &origin.selections,
            usage.source,
        )?;
        if changed {
            program
                .tables
                .declarations
                .data_type_parameters
                .get_mut(usage.forwarded)
                .kind = TypeParameterKind::Machine {
                contract: MachineParameterContract::Structural(combined),
            };
            // A combined signature no longer tracks one single source parameter;
            // downstream forwarding reads the combined signature directly.
            origins[usage.forwarded.arena_index() as usize] = None;
        }
        return Ok(changed);
    }
    let (destination_symbol, destination_name) = (destination.symbol, destination.name.clone());
    let TypeParameterKind::Machine {
        contract: MachineParameterContract::Structural(signature),
    } = &program
        .tables
        .declarations
        .data_type_parameters
        .get(origin.parameter)
        .kind
    else {
        return Err(error(
            usage.source,
            "an inferred structural callable lost its originating contract",
        ));
    };
    let signature = signature.clone();
    if has_enclosing_lifetime_parameters(program, parameters, signature.symbol) {
        return Err(error(
            usage.source,
            "inference of structural callable types with an enclosing lifetime telescope is not implemented",
        ));
    }
    let mut signature = program.copy_callable_signature(
        &signature,
        destination_symbol,
        &origin.arguments,
        &origin.selections,
    );
    signature.name = destination_name;
    program
        .tables
        .declarations
        .data_type_parameters
        .get_mut(usage.forwarded)
        .kind = TypeParameterKind::Machine {
        contract: MachineParameterContract::Structural(Box::new(signature)),
    };
    origins[usage.forwarded.arena_index() as usize] = Some(origin);
    Ok(true)
}

fn combine_structural_signatures(
    program: &mut SymbolResolvedTrees,
    destination_name: &crate::source_resolved::name::DiagnosticName,
    mut combined: Box<crate::source_resolved::signature::StateSignature>,
    incoming: &crate::source_resolved::signature::StateSignature,
    type_arguments: &[(SymbolHandle, TypeReference)],
    selections: &[(SymbolHandle, SymbolHandle)],
    source: SourceSpan,
) -> Result<(Box<crate::source_resolved::signature::StateSignature>, bool), Diagnostic> {
    use crate::source_resolved::signature::SignatureContractKind;
    use language_core::{CrashAxis, CrashClauseBound, ReachAxis};

    let incompatible_shape = || {
        error(
            source,
            format!(
                "inferred callable parameter `{destination_name}` has uses with incompatible structural callable shapes"
            ),
        )
    };
    if combined.lifetime_parameters.len() != incoming.lifetime_parameters.len()
        || combined.type_parameters.count() != incoming.type_parameters.count()
        || combined.parameters.count() != incoming.parameters.count()
    {
        return Err(incompatible_shape());
    }
    let target_param_symbols: Vec<SymbolHandle> = {
        let existing_params = program.state_parameters(combined.parameters);
        let incoming_params = program.state_parameters(incoming.parameters);
        for (left, right) in existing_params.iter().zip(incoming_params.iter()) {
            if left.is_const != right.is_const
                || left.is_mutable != right.is_mutable
                || left.relevance != right.relevance
            {
                return Err(incompatible_shape());
            }
        }
        existing_params.iter().map(|param| param.symbol).collect()
    };
    let (incoming_param_types, incoming_return, incoming_contracts) = program
        .copy_callable_contracts_into(
            incoming,
            combined.symbol,
            &target_param_symbols,
            type_arguments,
            selections,
        );
    {
        let existing_params = program.state_parameters(combined.parameters);
        if !same_type_refs_in_binders(
            program,
            existing_params.iter().map(|param| &param.type_reference),
            incoming_param_types.iter(),
            &[],
            &[],
            source,
        )? {
            return Err(incompatible_shape());
        }
    }
    match (&combined.return_type, &incoming_return) {
        (None, None) => {}
        (Some(left), Some(right)) => {
            if !same_type_refs_in_binders(
                program,
                std::iter::once(left),
                std::iter::once(right),
                &[],
                &[],
                source,
            )? {
                return Err(incompatible_shape());
            }
        }
        _ => return Err(incompatible_shape()),
    }

    let mut changed = false;

    if !combined.terminates_guarantee && incoming.terminates_guarantee {
        combined.terminates_guarantee = true;
        changed = true;
    }
    if combined.suspends && !incoming.suspends {
        combined.suspends = false;
        changed = true;
    }
    if combined.blocks && !incoming.blocks {
        combined.blocks = false;
        changed = true;
    }
    let meet_modality = |left: language_core::OperationalModality,
                         right: language_core::OperationalModality|
     -> Result<language_core::OperationalModality, Diagnostic> {
        use language_core::OperationalModality;
        match (left, right) {
            (OperationalModality::May, other) | (other, OperationalModality::May) => Ok(other),
            (OperationalModality::Never, OperationalModality::Never) => {
                Ok(OperationalModality::Never)
            }
            (OperationalModality::Must, OperationalModality::Must) => Ok(OperationalModality::Must),
            (OperationalModality::Never, OperationalModality::Must)
            | (OperationalModality::Must, OperationalModality::Never) => Err(error(
                source,
                format!(
                    "inferred callable parameter `{destination_name}` has uses with incompatible operational modalities"
                ),
            )),
        }
    };
    let next_suspend = meet_modality(combined.suspend_modality, incoming.suspend_modality)?;
    if next_suspend != combined.suspend_modality {
        combined.suspend_modality = next_suspend;
        changed = true;
    }
    let next_block = meet_modality(combined.block_modality, incoming.block_modality)?;
    if next_block != combined.block_modality {
        combined.block_modality = next_block;
        changed = true;
    }
    let next_stack = match (
        combined.admitted_same_stack_bytes,
        incoming.admitted_same_stack_bytes,
    ) {
        (0, right) => right,
        (left, 0) => left,
        (left, right) => left.min(right),
    };
    if next_stack != combined.admitted_same_stack_bytes {
        combined.admitted_same_stack_bytes = next_stack;
        changed = true;
    }

    match (
        combined.contract_axes.reaches,
        incoming.contract_axes.reaches,
    ) {
        (ReachAxis::Open, ReachAxis::Open) | (ReachAxis::Closed, ReachAxis::Open) => {}
        (ReachAxis::Open, ReachAxis::Closed) => {
            combined.contract_axes.reaches = ReachAxis::Closed;
            combined.service_reach_row = incoming.service_reach_row;
            combined.service_reach_is_installation_bound =
                incoming.service_reach_is_installation_bound;
            changed = true;
        }
        (ReachAxis::Closed, ReachAxis::Closed) => {
            let shrunk_common = {
                let left_services = program
                    .service_reach_rows
                    .services(combined.service_reach_row);
                let right_services = program
                    .service_reach_rows
                    .services(incoming.service_reach_row);
                if left_services
                    .iter()
                    .all(|service| right_services.contains(service))
                {
                    None
                } else {
                    Some(
                        left_services
                            .iter()
                            .copied()
                            .filter(|service| right_services.contains(service))
                            .collect::<Vec<_>>(),
                    )
                }
            };
            if let Some(common) = shrunk_common {
                combined.service_reach_row = program.service_reach_rows.intern(common);
                changed = true;
            }
            let next_bound = combined.service_reach_is_installation_bound
                && incoming.service_reach_is_installation_bound;
            if next_bound != combined.service_reach_is_installation_bound {
                combined.service_reach_is_installation_bound = next_bound;
                changed = true;
            }
        }
    }

    let merged_contracts = if combined.contracts.is_empty() && incoming_contracts.is_empty() {
        if let (CrashAxis::Open, CrashAxis::Closed(bound)) = (
            combined.contract_axes.crashes,
            incoming.contract_axes.crashes,
        ) {
            combined.contract_axes.crashes = CrashAxis::Closed(bound);
            changed = true;
        }
        None
    } else {
        let existing_contracts = program.signature_contracts(combined.contracts);
        let mut merged_refs: Vec<&crate::source_resolved::signature::SignatureContract> =
            Vec::with_capacity(existing_contracts.len() + incoming_contracts.len());

        // Preconditions: a selection must accept every caller's precondition.
        // An unconstrained use weakens `requires` to empty.
        let existing_requires: Vec<_> = existing_contracts
            .iter()
            .filter(|contract| matches!(contract.kind, SignatureContractKind::Requires))
            .collect();
        let incoming_requires: Vec<_> = incoming_contracts
            .iter()
            .filter(|contract| matches!(contract.kind, SignatureContractKind::Requires))
            .collect();
        match (existing_requires.is_empty(), incoming_requires.is_empty()) {
            (true, _) => {}
            (false, true) => {
                changed = true;
            }
            (false, false) => {
                let same_requires = existing_requires.len() == incoming_requires.len()
                    && existing_requires.iter().zip(incoming_requires.iter()).all(
                        |(left, right)| {
                            program.proof_facts(left.facts) == program.proof_facts(right.facts)
                        },
                    );
                if !same_requires {
                    return Err(error(
                        source,
                        format!(
                            "inferred callable parameter `{destination_name}` has uses with different structural preconditions"
                        ),
                    ));
                }
                merged_refs.extend(existing_requires);
            }
        }

        // Postconditions: a selection must guarantee every use's ensures clauses.
        let existing_ensures: Vec<_> = existing_contracts
            .iter()
            .filter(|contract| {
                matches!(
                    contract.kind,
                    SignatureContractKind::Ensures
                        | SignatureContractKind::EnsuresForResultCase { .. }
                )
            })
            .collect();
        merged_refs.extend(existing_ensures.iter().copied());
        for contract in incoming_contracts.iter().filter(|contract| {
            matches!(
                contract.kind,
                SignatureContractKind::Ensures | SignatureContractKind::EnsuresForResultCase { .. }
            )
        }) {
            let already_present = existing_ensures.iter().any(|prior| {
                prior.kind == contract.kind
                    && program.proof_facts(prior.facts) == program.proof_facts(contract.facts)
            });
            if !already_present {
                merged_refs.push(contract);
                changed = true;
            }
        }

        // Crashes: Open meets Closed as Closed; Closed meets Closed as intersection.
        let existing_crashes: Vec<_> = existing_contracts
            .iter()
            .filter(|contract| matches!(contract.kind, SignatureContractKind::Crashes { .. }))
            .collect();
        let incoming_crashes: Vec<_> = incoming_contracts
            .iter()
            .filter(|contract| matches!(contract.kind, SignatureContractKind::Crashes { .. }))
            .collect();
        match (
            combined.contract_axes.crashes,
            incoming.contract_axes.crashes,
        ) {
            (CrashAxis::Open, CrashAxis::Open) => {}
            (CrashAxis::Closed(_), CrashAxis::Open) => {
                merged_refs.extend(existing_crashes);
            }
            (CrashAxis::Open, CrashAxis::Closed(bound)) => {
                combined.contract_axes.crashes = CrashAxis::Closed(bound);
                merged_refs.extend(incoming_crashes);
                changed = true;
            }
            (CrashAxis::Closed(_), CrashAxis::Closed(_)) => {
                let kept: Vec<_> = existing_crashes
                    .iter()
                    .copied()
                    .filter(|left| incoming_crashes.iter().any(|right| right.kind == left.kind))
                    .collect();
                let next_axis = if kept.is_empty() {
                    CrashAxis::Closed(CrashClauseBound::None)
                } else {
                    CrashAxis::Closed(CrashClauseBound::Routes)
                };
                if kept.len() != existing_crashes.len()
                    || next_axis != combined.contract_axes.crashes
                {
                    combined.contract_axes.crashes = next_axis;
                    changed = true;
                }
                merged_refs.extend(kept);
            }
        }

        changed.then(|| merged_refs.into_iter().cloned().collect::<Vec<_>>())
    };

    if let Some(merged_contracts) = merged_contracts {
        combined.contracts = program
            .tables
            .declarations
            .signature_contracts
            .insert_many(merged_contracts);
    }
    Ok((combined, changed))
}

// This resolved use records type/selection actuals, not invocation-lifetime
// substitutions. Keep an enclosing lifetime telescope explicit until ordinary
// typed application elaboration can supply its exact region correspondence.
// Lifetimes bound by the copied signature itself remain local to that type.
fn has_enclosing_lifetime_parameters(
    program: &SymbolResolvedTrees,
    parameters: &Parameters,
    symbol: SymbolHandle,
) -> bool {
    let mut owner = program.symbols.get(symbol).parent;
    while owner.is_valid() {
        let declaration = program.symbols.get(owner);
        let has_lifetimes = match declaration.kind {
            SymbolKind::Machine => program
                .machine(owner)
                .is_some_and(|machine| !machine.lifetime_parameters.is_empty()),
            SymbolKind::Data => program
                .data_definition_by_symbol(owner)
                .is_some_and(|data| !data.lifetime_parameters.is_empty()),
            SymbolKind::Trait => program
                .trait_definition(owner)
                .is_some_and(|definition| !definition.lifetime_parameters.is_empty()),
            SymbolKind::Conformance => program
                .conformances
                .iter()
                .find(|definition| definition.symbol == owner)
                .is_some_and(|definition| !definition.lifetime_parameters.is_empty()),
            SymbolKind::MachineParameter => parameters
                .parameter(owner)
                .and_then(|parameter| {
                    match &program
                        .tables
                        .declarations
                        .data_type_parameters
                        .get(parameter)
                        .kind
                    {
                        TypeParameterKind::Machine { contract } => contract.structural(),
                        _ => None,
                    }
                })
                .is_some_and(|signature| !signature.lifetime_parameters.is_empty()),
            _ => false,
        };
        if has_lifetimes {
            return true;
        }
        owner = declaration.parent;
    }
    false
}

fn collect_use(
    program: &SymbolResolvedTrees,
    parameters: &Parameters,
    target: SymbolHandle,
    arguments: &[StaticMachineArgument],
    source: SourceSpan,
    uses: &mut Vec<Use>,
) -> Result<(), Diagnostic> {
    let mut inferred_count = 0usize;
    for argument in arguments {
        if parameters.inferred(argument.symbol).is_some() {
            inferred_count += 1;
        }
    }
    if inferred_count == 0 {
        return Ok(());
    }
    let selected = target.is_valid().then(|| program.symbols.get(target));
    let owner = selected
        .filter(|symbol| symbol.kind == SymbolKind::State)
        .map_or(target, |symbol| symbol.parent);
    let telescope = program
        .machine(owner)
        .map(|machine| machine.type_parameters)
        .or_else(|| {
            parameters.parameter(target).and_then(|handle| {
                let TypeParameterKind::Machine { contract } = &program
                    .tables
                    .declarations
                    .data_type_parameters
                    .get(handle)
                    .kind
                else {
                    return None;
                };
                program
                    .machine_parameter_contract_view(contract)
                    .map(|view| view.signature().type_parameters)
            })
        })
        .ok_or_else(|| {
            error(
                source,
                "an inferred callable use requires an exact selected callee telescope",
            )
        })?;
    let formals = program.data_type_parameters(telescope);
    if formals.len() != arguments.len() {
        return Err(error(
            source,
            "an inferred callable use requires the selected callee's complete static argument tuple",
        ));
    }
    let mut substitutions = Vec::new();
    let mut selections = Vec::new();
    for (formal, actual) in formals.iter().zip(arguments) {
        match formal.kind {
            TypeParameterKind::SomeType => {
                return Err(error(
                    source,
                    "a callable cannot accept a per-value type witness as a static argument",
                ));
            }
            TypeParameterKind::Type => {
                substitutions.push((formal.symbol, argument_type(program, actual, source)?))
            }
            TypeParameterKind::Proof { .. } => {
                return Err(error(
                    source,
                    "logical evidence cannot infer an executable callable selection",
                ));
            }
            TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. } => {
                if actual.symbol.is_valid()
                    && actual.application.is_none()
                    && actual.evidence_projection.is_none()
                    && !actual.type_reference.is_valid()
                    && actual.const_literal.is_none()
                {
                    selections.push((formal.symbol, Some(actual.symbol)));
                } else {
                    return Err(error(
                        source,
                        "inferred callable types with value-parameter substitutions are not implemented",
                    ));
                }
            }
            TypeParameterKind::Machine { .. }
            | TypeParameterKind::Implementation
            | TypeParameterKind::Proposition { .. } => {
                let simple_symbol = (actual.symbol.is_valid()
                    && actual.application.is_none()
                    && actual.evidence_projection.is_none()
                    && !actual.type_reference.is_valid())
                .then_some(actual.symbol);
                selections.push((formal.symbol, simple_symbol));
            }
        }
    }
    let mut remaining = inferred_count;
    for (formal, actual) in formals.iter().zip(arguments) {
        let Some(forwarded) = parameters.inferred(actual.symbol) else {
            continue;
        };
        if actual.application.is_some()
            || actual.evidence_projection.is_some()
            || actual.type_reference.is_valid()
        {
            return Err(error(
                source,
                "callable type inference requires a forwarded parameter identity, not an applied selection",
            ));
        }
        let receiving = parameters.parameter(formal.symbol).ok_or_else(|| {
            error(
                source,
                "an inferred callable use lost its exact receiving parameter",
            )
        })?;
        remaining -= 1;
        let (use_arguments, use_selections) = if remaining == 0 {
            (
                std::mem::take(&mut substitutions),
                std::mem::take(&mut selections),
            )
        } else {
            (substitutions.clone(), selections.clone())
        };
        uses.push(Use {
            receiving,
            forwarded,
            arguments: use_arguments,
            selections: use_selections,
            source,
        });
    }
    Ok(())
}

fn argument_type(
    program: &SymbolResolvedTrees,
    argument: &StaticMachineArgument,
    source: SourceSpan,
) -> Result<TypeReference, Diagnostic> {
    if argument.type_reference.is_valid() {
        let reference = program
            .tables
            .declarations
            .child_type_references
            .get(argument.type_reference);
        match reference {
            TypeReference::Named { symbol, .. } if !symbol.is_valid() => {
                return Err(error(
                    source,
                    "an inferred callable type argument has no exact selected declaration",
                ));
            }
            TypeReference::ConstExpression(_) => {
                return Err(error(
                    source,
                    "substituting a constant expression into an inferred callable contract is not implemented",
                ));
            }
            _ => return Ok(reference.clone()),
        }
    }
    if argument.application.is_none()
        && argument.const_literal.is_none()
        && argument.evidence_projection.is_none()
        && argument.symbol.is_valid()
        && let Some(name) = argument.path.last()
    {
        return Ok(TypeReference::Named {
            symbol: argument.symbol,
            name: name.clone(),
            supplied_operand_owner: Default::default(),
        });
    }
    Err(error(
        source,
        "substituting this static operand into an inferred nominal callable type is not implemented",
    ))
}

fn error(source: SourceSpan, message: impl Into<String>) -> Diagnostic {
    Diagnostic::error(message)
        .with_source_span(source)
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::CallableTypeInvalid)
}

fn same_lifetime_name(left: &str, right: &str) -> bool {
    left == right
}

fn same_optional_lifetime(left: Option<&str>, right: Option<&str>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(left_name), Some(right_name)) => same_lifetime_name(left_name, right_name),
        _ => false,
    }
}

/*
    Compare the selected type graph, ignoring copied arena coordinates and
    diagnostic spellings. Unelaborated domain/value/lifetime forms need their
    typed identity owner; this early nominal inference route refuses them instead
    of publishing whichever use happened to be visited first.
*/
fn same_type_arguments(
    program: &SymbolResolvedTrees,
    left: HandleSpan<TypeReference>,
    right: HandleSpan<TypeReference>,
    source: SourceSpan,
) -> Result<bool, Diagnostic> {
    same_type_refs_in_binders(
        program,
        program.child_type_references(left).iter(),
        program.child_type_references(right).iter(),
        &[],
        &[],
        source,
    )
}

/// Types in separate declarations can name corresponding local binders.
/// Only their declared positions correspond. Free nominal symbols keep their identity.
pub(super) fn same_type_refs_in_binders<'a>(
    program: &'a SymbolResolvedTrees,
    left: impl ExactSizeIterator<Item = &'a TypeReference>,
    right: impl ExactSizeIterator<Item = &'a TypeReference>,
    left_binders: &[TypeParameter],
    right_binders: &[TypeParameter],
    source: SourceSpan,
) -> Result<bool, Diagnostic> {
    if left.len() != right.len()
        || left_binders.len() != right_binders.len()
        || left_binders
            .iter()
            .zip(right_binders)
            .any(|(required, supplied)| {
                std::mem::discriminant(&required.kind) != std::mem::discriminant(&supplied.kind)
            })
    {
        return Ok(false);
    }
    if left.len() == 0 {
        return Ok(true);
    }
    let mut pending: Vec<(&'a TypeReference, &'a TypeReference)> = left.zip(right).collect();
    fn span<'a>(
        pending: &mut Vec<(&'a TypeReference, &'a TypeReference)>,
        program: &'a SymbolResolvedTrees,
        left: HandleSpan<TypeReference>,
        right: HandleSpan<TypeReference>,
    ) -> bool {
        let left = program.child_type_references(left);
        let right = program.child_type_references(right);
        if left.len() != right.len() {
            return false;
        }
        pending.extend(left.iter().zip(right.iter()));
        true
    }
    let owner = |reference: &TypeReference| -> Result<Option<SymbolHandle>, Diagnostic> {
        let owner = reference.supplied_operand_owner();
        if !owner.is_valid() {
            return Ok(None);
        }
        let declaration = program
            .tables
            .types
            .operand_lifetime_owners
            .get(owner)
            .declaration;
        if !declaration.is_valid() {
            return Err(error(
                source,
                "an inferred nominal type operand lost its supplied lifetime owner",
            ));
        }
        Ok(Some(declaration))
    };
    while let Some((mut left, mut right)) = pending.pop() {
        loop {
            if owner(left)? != owner(right)? {
                return Err(error(
                    source,
                    "comparing distinct supplied lifetime contexts during callable type inference is not implemented",
                ));
            }
            if let TypeReference::AliasUse { expansion, .. } = left {
                left = expansion;
                continue;
            }
            if let TypeReference::AliasUse { expansion, .. } = right {
                right = expansion;
                continue;
            }
            break;
        }
        match (left, right) {
            (
                TypeReference::Named { symbol: left, .. },
                TypeReference::Named { symbol: right, .. },
            ) => {
                if !left.is_valid() || !right.is_valid() {
                    return Err(error(
                        source,
                        "an inferred nominal type argument has no exact selected declaration",
                    ));
                }
                if left != right
                    && !left_binders
                        .iter()
                        .zip(right_binders)
                        .any(|(required, supplied)| {
                            required.symbol == *left && supplied.symbol == *right
                        })
                {
                    return Ok(false);
                }
            }
            (TypeReference::Unit, TypeReference::Unit) => {}
            (TypeReference::Generic(left), TypeReference::Generic(right)) => {
                if !left.base_symbol.is_valid() || !right.base_symbol.is_valid() {
                    return Err(error(
                        source,
                        "an inferred nominal type application has no exact selected declaration",
                    ));
                }
                if left.lifetime_arguments.len() != right.lifetime_arguments.len()
                    || !left
                        .lifetime_arguments
                        .iter()
                        .zip(right.lifetime_arguments.iter())
                        .all(|(left_lifetime, right_lifetime)| {
                            same_lifetime_name(left_lifetime.as_str(), right_lifetime.as_str())
                        })
                {
                    return Ok(false);
                }
                if left.base_symbol != right.base_symbol
                    || !span(&mut pending, program, left.arguments, right.arguments)
                {
                    return Ok(false);
                }
            }
            (TypeReference::Slice(left), TypeReference::Slice(right)) => pending.push((
                program
                    .tables
                    .declarations
                    .child_type_references
                    .get(left.element_type),
                program
                    .tables
                    .declarations
                    .child_type_references
                    .get(right.element_type),
            )),
            (TypeReference::Reference(left), TypeReference::Reference(right)) => {
                if left.access != right.access
                    || !same_optional_lifetime(left.lifetime.as_deref(), right.lifetime.as_deref())
                {
                    return Ok(false);
                }
                pending.push((
                    program
                        .tables
                        .declarations
                        .child_type_references
                        .get(left.referee),
                    program
                        .tables
                        .declarations
                        .child_type_references
                        .get(right.referee),
                ));
            }
            (TypeReference::FixedArray(left), TypeReference::FixedArray(right)) => {
                match (&left.length, &right.length) {
                    (
                        FixedArrayLength::Literal(left_length),
                        FixedArrayLength::Literal(right_length),
                    ) => {
                        if left_length != right_length {
                            return Ok(false);
                        }
                    }
                    (
                        FixedArrayLength::ConstParameter {
                            symbol: left_symbol,
                            ..
                        },
                        FixedArrayLength::ConstParameter {
                            symbol: right_symbol,
                            ..
                        },
                    ) => {
                        if !left_symbol.is_valid() || !right_symbol.is_valid() {
                            return Err(error(
                                source,
                                "an inferred array extent parameter has no exact selected declaration",
                            ));
                        }
                        if left_symbol != right_symbol
                            && !left_binders.iter().zip(right_binders).any(
                                |(required, supplied)| {
                                    required.symbol == *left_symbol
                                        && supplied.symbol == *right_symbol
                                },
                            )
                        {
                            return Ok(false);
                        }
                    }
                    (
                        FixedArrayLength::ConstCall {
                            machine: left_machine,
                            ..
                        },
                        FixedArrayLength::ConstCall {
                            machine: right_machine,
                            ..
                        },
                    ) => {
                        if !left_machine.is_valid() || !right_machine.is_valid() {
                            return Err(error(
                                source,
                                "an inferred array extent call has no exact selected declaration",
                            ));
                        }
                        if left_machine != right_machine {
                            return Ok(false);
                        }
                    }
                    (FixedArrayLength::Expression(_), _) | (_, FixedArrayLength::Expression(_)) => {
                        return Err(error(
                            source,
                            "comparing dependent extents during callable type inference is not implemented",
                        ));
                    }
                    _ => return Ok(false),
                }
                pending.push((
                    program
                        .tables
                        .declarations
                        .child_type_references
                        .get(left.element_type),
                    program
                        .tables
                        .declarations
                        .child_type_references
                        .get(right.element_type),
                ));
            }
            (TypeReference::Constrained(_) | TypeReference::ConstExpression(_), _)
            | (_, TypeReference::Constrained(_) | TypeReference::ConstExpression(_)) => {
                return Err(error(
                    source,
                    "comparing this deferred type operand during callable type inference is not implemented",
                ));
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

fn argument_names(program: &SymbolResolvedTrees, arguments: HandleSpan<TypeReference>) -> String {
    program
        .child_type_references(arguments)
        .iter()
        .map(|argument| match argument {
            TypeReference::Named { symbol, .. } => program.symbols.display_path(*symbol, "::"),
            TypeReference::Unit => "()".to_owned(),
            _ => "<compound type>".to_owned(),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    fn resolve_source(
        text: &str,
    ) -> Result<crate::source_resolved::SymbolResolvedTrees, Vec<diagnostics::Diagnostic>> {
        let mut sources = crate::source_inputs::SourceMap::default();
        let source = sources
            .add("callable_inference/test.omg".into(), text.into())
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
        crate::resolver::resolve_complete(crate::ResolutionRequest {
            syntax,
            sources: Some(Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
    }

    #[test]
    fn inferred_callable_accepts_compound_type_substitution_and_rejects_conflict() {
        let positive = r#"
trait ReadSlice<Element> {
    machine read(input: @[Element]) -> u64;
}

machine consume<Element, const reader: ReadSlice<Element>::read>(input: @[Element]) -> u64 {
    reader(input)
}

machine forward_bytes<const reader: machine>(input: @[@[u8]]) -> u64 {
    let first: u64 = consume::<@[u8], reader>(input);
    let second: u64 = consume::<@[u8], reader>(input);
    first
}
"#;
        assert!(
            resolve_source(positive).is_ok(),
            "identical compound type arguments should infer cleanly"
        );

        let negative = r#"
trait ReadSlice<Element> {
    machine read(input: @[Element]) -> u64;
}

machine consume<Element, const reader: ReadSlice<Element>::read>(input: @[Element]) -> u64 {
    reader(input)
}

machine forward_conflict<const reader: machine>(bytes: @[@[u8]], words: @[@[u16]]) -> u64 {
    let first: u64 = consume::<@[u8], reader>(bytes);
    let second: u64 = consume::<@[u16], reader>(words);
    first
}
"#;
        let diagnostics =
            resolve_source(negative).expect_err("conflicting compound types must fail");
        assert!(
            diagnostics.iter().any(|diagnostic| {
                diagnostic
                    .message
                    .contains("conflicting substituted nominal arguments")
            }),
            "expected conflicting substituted nominal arguments, got: {diagnostics:?}"
        );
    }

    #[test]
    fn inferred_callable_accepts_forwarded_const_extent_and_rejects_conflict() {
        let positive = r#"
data ArrayHandler<const COUNT: u64> = machine(items: @[u8; COUNT]) -> u64;

machine consume_array<const COUNT: u64, const handler: ArrayHandler<COUNT>>(items: @[u8; COUNT]) -> u64 {
    handler(items)
}

machine forward_array<const SIZE: u64, const handler: machine>(items: @[u8; SIZE]) -> u64 {
    let first: u64 = consume_array::<SIZE, handler>(items);
    let second: u64 = consume_array::<SIZE, handler>(items);
    first
}
"#;
        assert!(
            resolve_source(positive).is_ok(),
            "matching forwarded const extent should infer cleanly"
        );

        let negative = r#"
data ArrayHandler<const COUNT: u64> = machine(items: @[u8; COUNT]) -> u64;

machine consume_array<const COUNT: u64, const handler: ArrayHandler<COUNT>>(items: @[u8; COUNT]) -> u64 {
    handler(items)
}

machine forward_array_conflict<const FIRST: u64, const SECOND: u64, const handler: machine>(
    left: @[u8; FIRST],
    right: @[u8; SECOND]
) -> u64 {
    let first: u64 = consume_array::<FIRST, handler>(left);
    let second: u64 = consume_array::<SECOND, handler>(right);
    first
}
"#;
        let diagnostics =
            resolve_source(negative).expect_err("conflicting const extents must fail");
        assert!(
            diagnostics.iter().any(|diagnostic| {
                diagnostic
                    .message
                    .contains("incompatible structural callable shapes")
            }),
            "expected incompatible structural callable shapes, got: {diagnostics:?}"
        );
    }
}
