//! Close each demanded member at the map arguments supplied by an explicit or lexical call.

use super::copy::{copied_symbol, copy_declarations};
use super::sites::Site;
use crate::source_state::references::StaticArgumentCall;
use crate::source_state::{
    CapturedMachineApplication, CapturedMachineDeclaration, CapturedMachineState,
    NamedConformanceCaptureIndex, TypedTrees,
};
use typed_trees::static_operand_binding::{Operand, Served, Stop, unserved};

pub(super) fn serve(
    program: &mut TypedTrees,
    holder: symbols::SymbolHandle,
    site: Site,
    captures: &mut NamedConformanceCaptureIndex,
    generated: &mut super::GeneratedMachines,
    index: &mut super::SpecializationIndex,
    holder_in_generic_conformance: bool,
) -> Served<bool> {
    let Some(call) = site.call(program) else {
        return Ok(false);
    };
    let receiver_symbol = match call {
        StaticArgumentCall::Expression(_, written) => program
            .expression_table
            .name_path_node(written.receiver)
            .map(|name| name.symbol),
        StaticArgumentCall::Statement(statement) => statement
            .receiver_symbol
            .is_valid()
            .then_some(statement.receiver_symbol),
    };
    let receiver_may_be_conformance = receiver_symbol.is_some_and(|symbol| {
        symbol.is_valid()
            && (!program.symbols.symbols().nodes().is_valid(symbol)
                || program.symbols.get(symbol).kind == symbols::SymbolKind::Conformance)
    });
    if !receiver_may_be_conformance && !holder_in_generic_conformance {
        return Ok(false);
    }
    // A named implementation over static record arguments is prepared at
    // the identity its application has now.
    let receiver = receiver_symbol.filter(|symbol| {
        receiver_may_be_conformance && program.conformance_by_symbol(*symbol).is_some()
    });
    if let Some(receiver) = receiver {
        program
            .prepare_static_record_implementation_signatures(Some(receiver))
            .map_err(unserved)?;
    }
    let Some(call) = site.call(program) else {
        return Ok(false);
    };
    let is_open = if let StaticArgumentCall::Expression(_, written) = call
        && written.static_requirement_dispatch.is_none()
        && written.requirement_application.is_valid()
        && receiver.is_some()
    {
        let qualifier = written.requirement_application;
        let application = written.authored_machine_application;
        if !program
            .expression_table
            .static_machine_application_is_valid(application)
        {
            return Err(unserved("named application lost its supplying call"));
        }
        let supplier = program
            .expression_table
            .static_machine_application(application)
            .lexical_owner;
        program
            .prepare_applied_callable_signatures_for_application(supplier, qualifier)
            .map_err(unserved)?;
        index.mark_closed_requirements_dirty();
        !crate::source_state::domain::index_argument_is_closed_with_substitutions(
            program,
            qualifier,
            &[],
        )
    } else {
        false
    };
    let call = site
        .call(program)
        .ok_or(Stop::Defect("map call lost its source occurrence"))?;
    let Some(member) = program
        .source_conformance_call_member(holder, call)
        .map_err(unserved)?
    else {
        return Ok(false);
    };
    if member.implementation.type_parameters.is_empty() {
        return Ok(false);
    }
    let declared = member.row.realization_machine;
    if !member.row.source.owns_realization() {
        return Err(unserved(
            "selected implementation does not own its executable body",
        ));
    }
    // The generic caller retains this validated public entry. Its executable
    // copy is visited with the substituted qualifier when a caller supplies types.
    if is_open {
        return Ok(true);
    }
    let selected = captures
        .get(program, holder, call)
        .map_err(|error| match error {
            crate::source_state::NamedCaptureError::Invalid(message) => Stop::Defect(message),
            crate::source_state::NamedCaptureError::Expanding => unserved(error.detail()),
        })?;
    let implementation_symbol = member.implementation.symbol;
    let handle = if let Some(handle) = selected {
        let group = program.captured_machine_applications.get(handle);
        if group.declaration(declared).map_err(Stop::Defect)?.is_none() {
            let binding_application = group.binding_application();
            let parameters = program
                .conformance_type_parameters(
                    program
                        .conformance_by_symbol(implementation_symbol)
                        .ok_or(Stop::Defect("selected implementation lost its conformance"))?,
                )
                .to_vec();
            let declarations = copy_member(program, declared, &parameters, binding_application)?;
            index.mark_closed_requirements_dirty();
            program
                .captured_machine_applications
                .get_mut(handle)
                .declarations
                .extend(declarations);
        }
        handle
    } else if let StaticArgumentCall::Expression(expression, written) = call
        && written.requirement_application.is_valid()
    {
        let parameters = program
            .conformance_type_parameters(member.implementation)
            .to_vec();
        let call = written.clone();
        let application = program
            .prepare_named_conformance_application(&call)
            .map_err(unserved)?
            .ok_or(unserved(
                "selected implementation has no retained callable application",
            ))?;
        let declarations = copy_member(
            program,
            declared,
            &parameters,
            application.callable_application,
        )?;
        index.mark_closed_requirements_dirty();
        let handle = program
            .captured_machine_applications
            .insert(CapturedMachineApplication {
                declarations,
                supplying_application: call.authored_machine_application,
                supplying_call: expression,
                conformance_application: application,
                closed_members: Vec::new(),
            });
        captures.insert(program, handle).map_err(Stop::Defect)?;
        handle
    } else {
        // The source body is read at its symbolic map scope until a caller supplies a tuple.
        return Ok(false);
    };
    if specialize_own_arguments(program, site, declared, handle, generated)? {
        index.mark_closed_requirements_dirty();
        // The requirement's own parameters close at the same arguments, as
        // for a call to a closed implementation's member.
        super::serve(program, site, generated, index)?;
    }
    Ok(true)
}

/// A member with its own static parameters (`forward<const Count: u64>`)
/// keeps them in the implementation's copy. The call's own arguments
/// (`::<17u64>`) then close that copy as they close any generic machine.
fn specialize_own_arguments(
    program: &mut TypedTrees,
    site: Site,
    declared: symbols::SymbolHandle,
    handle: arena::Handle<CapturedMachineApplication>,
    generated: &mut super::GeneratedMachines,
) -> Served<bool> {
    let instance = program
        .captured_machine_applications
        .get(handle)
        .declaration(declared)
        .map_err(Stop::Defect)?
        .ok_or(Stop::Defect(
            "selected implementation lost its copied member",
        ))?
        .instance;
    let Some(machine) = program.machine_by_symbol(instance) else {
        return Err(Stop::Defect("copied member has no machine"));
    };
    if machine.type_parameters.is_empty() && machine.conformance_bounds.is_empty() {
        return Ok(false);
    }
    let parameters = program.machine_callable_parameters(machine);
    let Some(applied) = site.applied(program) else {
        return Err(unserved(
            "copied generic member call has no static application",
        ));
    };
    let arg_slice = program
        .expression_table
        .static_machine_application_arguments(applied.application);
    if arg_slice.len() != parameters.len() {
        return Err(unserved(
            "copied generic member call needs one argument for each own binder",
        ));
    }
    if program
        .captured_machine_applications
        .get(handle)
        .closed_member(applied.application, instance)
        .is_some()
    {
        return Ok(true);
    }
    let mut arguments = arg_slice.to_vec();
    // Close a separate application so the authored call keeps its requirement,
    // receiver and arguments for the named-call checks that read it.
    let source = program
        .expression_table
        .static_machine_application(applied.application);
    let (lexical_owner, target) = (source.lexical_owner, source.target.clone());
    let closing = program
        .expression_table
        .retain_static_machine_application(instance, target, &arguments);
    program
        .expression_table
        .static_machine_application_mut(closing)
        .lexical_owner = lexical_owner;
    let Some((closed, _)) = super::specialize_application(
        program,
        instance,
        &parameters,
        closing,
        &mut arguments,
        generated,
    )?
    else {
        return Err(unserved("copied generic member call is still open"));
    };
    program
        .captured_machine_applications
        .get_mut(handle)
        .closed_members
        .push(crate::source_state::CapturedMemberClosure {
            application: applied.application,
            closing,
            instance,
            closed,
        });
    Ok(true)
}

/// Selecting an implementation supplies all of its owned rows. Use the same
/// body copy and argument substitution as a source call to a named member.
pub(super) fn prepare_selected(
    program: &mut TypedTrees,
    selection: crate::SelectedProvider,
) -> Served<()> {
    let Some(handle) = selection.application else {
        return Ok(());
    };
    if !program.product_operand_applications.is_valid(handle) {
        return Err(unserved(
            "selected provider has a stale implementation application",
        ));
    }
    let operand = program.product_operand_applications.get(handle);
    if operand.declaration != selection.declaration {
        return Err(unserved(
            "selected provider application belongs to another declaration",
        ));
    }
    if operand.implementation.is_some() {
        return Ok(());
    }
    let supplier = operand.supplying_application;
    let owner = operand.owner;
    let record = program.prepare_selected_provider_capture(handle)?;
    let record = prepare_conformance_capture_bodies(program, owner, supplier, record)?;
    program
        .product_operand_applications
        .get_mut(handle)
        .implementation = Some(record);
    Ok(())
}

/// Prepare every closed applied generic implementation passed as an argument to
/// an implementation binder in a trait parent edge or conformance header.
pub(super) fn prepare_applied_implementation_arguments(
    program: &mut TypedTrees,
) -> Result<(), Vec<diagnostics::Diagnostic>> {
    if !program.conformances().iter().any(|conformance| {
        !conformance.type_parameters.is_empty() && conformance.lifetime_parameters.is_empty()
    }) {
        return Ok(());
    }
    let mut targets = Vec::new();
    for trait_def in program.traits() {
        let owner = trait_def.symbol;
        for parent in program
            .trait_requirements(trait_def)
            .iter()
            .chain(trait_def.refines.iter())
        {
            if parent.arguments.is_empty() {
                continue;
            }
            let Some(parent_def) = program.trait_definition_by_symbol(parent.symbol) else {
                continue;
            };
            collect_applied_implementation_targets(
                program,
                owner,
                parent_def,
                program
                    .type_reference_table
                    .type_reference_handles(parent.arguments),
                &mut targets,
            );
        }
    }
    for conformance in program.conformances() {
        if conformance.arguments.is_empty() {
            continue;
        }
        let owner = conformance.symbol;
        let Some(trait_def) = program.trait_definition_by_symbol(conformance.trait_symbol) else {
            continue;
        };
        collect_applied_implementation_targets(
            program,
            owner,
            trait_def,
            program
                .type_reference_table
                .type_reference_handles(conformance.arguments),
            &mut targets,
        );
    }

    for (owner, declaration, argument_ref) in targets {
        if let Err(stop) =
            prepare_one_applied_implementation_argument(program, owner, declaration, argument_ref)
        {
            let span = program
                .symbols
                .symbol_source_span(owner)
                .unwrap_or_default();
            super::report_static_request(program, owner, stop, span, false)?;
        }
    }
    Ok(())
}

fn collect_applied_implementation_targets(
    program: &TypedTrees,
    owner: symbols::SymbolHandle,
    declaring_trait: &crate::source_state::trait_definition::TraitDefinition,
    arguments: &[crate::source_state::types::TypeReferenceHandle],
    targets: &mut Vec<(
        symbols::SymbolHandle,
        symbols::SymbolHandle,
        crate::source_state::types::TypeReferenceHandle,
    )>,
) {
    use crate::source_state::data::TypeParameterKind;
    use crate::source_state::types::TypeReferenceNode;

    let parameters = program.trait_type_parameters(declaring_trait);
    for (parameter, &argument) in parameters.iter().zip(arguments.iter()) {
        // Check cheap node and parameter-kind filters before static_record_schema
        // or recursive argument-closure scans.
        let TypeReferenceNode::Generic {
            base_symbol,
            lifetime_arguments,
            ..
        } = program.type_reference_table.type_reference(argument)
        else {
            continue;
        };
        if !lifetime_arguments.is_empty() {
            continue;
        }
        let const_schema_type = match &parameter.kind {
            TypeParameterKind::Implementation => None,
            TypeParameterKind::Const { type_reference } => Some(*type_reference),
            _ => continue,
        };
        if !base_symbol.is_valid()
            || program.symbols.get(*base_symbol).kind != symbols::SymbolKind::Conformance
            || program.conformance_by_symbol(*base_symbol).is_none()
        {
            continue;
        }
        if let Some(type_reference) = const_schema_type
            && program
                .static_record_schema(type_reference, declaring_trait.symbol)
                .is_none()
        {
            continue;
        }
        if crate::source_state::domain::index_argument_is_closed_with_substitutions(
            program,
            argument,
            &[],
        ) {
            targets.push((owner, *base_symbol, argument));
        }
    }
}

fn prepare_one_applied_implementation_argument(
    program: &mut TypedTrees,
    owner: symbols::SymbolHandle,
    declaration: symbols::SymbolHandle,
    argument_ref: crate::source_state::types::TypeReferenceHandle,
) -> Served<()> {
    use crate::source_state::types::TypeReferenceNode;

    let TypeReferenceNode::Generic { arguments, .. } =
        program.type_reference_table.type_reference(argument_ref)
    else {
        return Ok(());
    };
    let type_arg_handles = program
        .type_reference_table
        .type_reference_handles(*arguments)
        .to_vec();
    let static_arg = program
        .static_operand_from_type_reference(argument_ref)
        .map_err(unserved)?;
    let definition = program
        .conformance_by_symbol(declaration)
        .ok_or_else(|| unserved("applied implementation lost its declaration"))?;
    let scope_env =
        crate::source_state::trait_definition::AppliedTraitScope::from_conformance_application(
            program,
            definition,
            crate::source_state::trait_definition::TraitApplicationArguments {
                lexical_owner: owner,
                enclosing_data_applications: &[],
                arguments: &type_arg_handles,
                lifetimes: &[],
            },
        )
        .ok_or_else(|| unserved("applied implementation has no complete trait scope"))?
        .environment();
    let scope = scope_env.retain(program).map_err(unserved)?;
    let record =
        program.prepare_conformance_argument_capture(declaration, owner, scope, &static_arg)?;
    prepare_conformance_capture_bodies(
        program,
        owner,
        crate::source_state::static_applications::StaticMachineApplicationHandle::invalid(),
        record,
    )?;
    Ok(())
}

fn prepare_conformance_capture_bodies(
    program: &mut TypedTrees,
    owner: symbols::SymbolHandle,
    supplier: crate::source_state::static_applications::StaticMachineApplicationHandle,
    record: crate::source_state::ClosedConformanceApplication,
) -> Served<crate::source_state::ClosedConformanceApplication> {
    let existing = {
        let mut matching = program
            .captured_machine_applications
            .iter()
            .filter(|(_, capture)| {
                capture.conformance_application.declaration == record.declaration
                    && capture.conformance_application.identity_encoding == record.identity_encoding
                    && program
                        .expression_table
                        .static_machine_application(capture.binding_application())
                        .lexical_owner
                        == owner
            })
            .map(|(handle, _)| handle);
        let first = matching.next();
        if matching.next().is_some() {
            return Err(unserved("selected provider has ambiguous prepared bodies"));
        }
        first
    };
    let group = existing.unwrap_or_else(|| {
        program
            .captured_machine_applications
            .insert(CapturedMachineApplication {
                declarations: Vec::new(),
                supplying_application: supplier,
                supplying_call: Default::default(),
                conformance_application: record,
                closed_members: Vec::new(),
            })
    });
    let capture = program.captured_machine_applications.get(group);
    let binding = capture.binding_application();
    let record = capture.conformance_application.clone();
    let provider = program
        .conformance_by_symbol(record.declaration)
        .ok_or_else(|| unserved("selected provider lost its declared members"))?;
    let mut missing = Vec::new();
    for row in &provider.rows {
        if row.source.owns_realization()
            && capture
                .declaration(row.realization_machine)
                .map_err(Stop::Defect)?
                .is_none()
        {
            missing.push(row.realization_machine);
        }
    }
    if missing.is_empty() {
        return Ok(record);
    }
    let parameters = program.conformance_type_parameters(provider).to_vec();
    if missing.len() > 1
        && !missing.windows(2).all(|pair| {
            (pair[0].arena_index(), pair[0].generation())
                < (pair[1].arena_index(), pair[1].generation())
        })
    {
        missing.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
        missing.dedup();
    }
    for member in missing {
        let declarations = copy_member(program, member, &parameters, binding)?;
        program
            .captured_machine_applications
            .get_mut(group)
            .declarations
            .extend(declarations);
    }
    Ok(record)
}

fn copy_member(
    program: &mut TypedTrees,
    declared: symbols::SymbolHandle,
    parameters: &[crate::source_state::data::TypeParameter],
    binding: crate::source_state::static_applications::StaticMachineApplicationHandle,
) -> Served<Vec<CapturedMachineDeclaration>> {
    // A member's own static parameters stay on its copy; a call's own
    // arguments close that copy (`specialize_own_arguments`).
    if program.machine_by_symbol(declared).is_none() {
        return Err(Stop::Defect("selected implementation lost its machine"));
    }
    let supplier = program
        .expression_table
        .static_machine_application(binding)
        .lexical_owner;
    let arg_slice = program
        .expression_table
        .static_machine_application_arguments(binding);
    if arg_slice.len() != parameters.len() {
        return Err(unserved(
            "selected implementation argument count differs from its parameters",
        ));
    }
    let operands = if parameters.is_empty() {
        Vec::new()
    } else {
        let arguments = arg_slice.to_vec();
        let mut operands = Vec::with_capacity(parameters.len());
        for (parameter, argument) in parameters.iter().zip(&arguments) {
            let operand = Operand::read_after(program, parameter, argument, supplier, &operands)?;
            if operand.is_open(program) {
                return Err(unserved(
                    "selected implementation still has an open argument",
                ));
            }
            operands.push(operand);
        }
        Operand::require_nominal_callbacks(program, parameters, &operands, supplier)?;
        operands
    };
    let copied = copy_declarations(program, declared, &operands)?;
    let mut declarations = Vec::with_capacity(copied.originals.len());
    for (source, state) in &copied.originals {
        let normalized_template_identity = program
            .machine_callable_identity_text(source)
            .ok_or(unserved("captured declaration has no callable identity"))?;
        let parameters = program
            .machine_type_parameters(source)
            .iter()
            .map(|parameter| parameter.symbol)
            .chain(source.conformance_bounds.iter().map(|bound| bound.binder))
            .map(|parameter| Ok((parameter, copied_symbol(&copied.symbols, parameter)?)))
            .collect::<Served<Vec<_>>>()?;
        declarations.push(CapturedMachineDeclaration {
            template: source.symbol,
            instance: copied_symbol(&copied.symbols, source.symbol)?,
            normalized_template_identity,
            states: program
                .captured_machine_states
                .insert_many([CapturedMachineState {
                    template: state.symbol,
                    instance: copied_symbol(&copied.symbols, state.symbol)?,
                }]),
            parameters,
        });
    }
    Ok(declarations)
}
