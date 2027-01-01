use super::super::DeclaredBoundaryMethodExt;
// Boundary trait method registration, returned-view lifetime tracking, generic boundary-method specialization, and sealed-intrinsic execution mapping.

use super::*;

#[derive(Clone, Copy)]
pub(in crate::side_table_lowering) struct BoundaryTraitMethodOwner {
    pub(in crate::side_table_lowering) handle: syntax_trees::item::ItemHandle,
    pub(in crate::side_table_lowering) has_overloads: bool,
    pub(in crate::side_table_lowering) installed_protocol:
        Option<Option<terminal_check_tables::program::BuildProtocolOperation>>,
}

#[derive(Default)]
pub(in crate::side_table_lowering) struct BoundaryTraitMethodOptions<'a> {
    pub(in crate::side_table_lowering) signatures: Option<&'a arena::IdTable<MachineId, Signature>>,
    pub(in crate::side_table_lowering) type_args: &'a [u32],
    pub(in crate::side_table_lowering) request: Option<(SymbolId, BuildRequestOperation)>,
    pub(in crate::side_table_lowering) description:
        Option<language_core::build_operations::BuildOperation>,
    pub(in crate::side_table_lowering) owner_trait: Option<BoundaryTraitMethodOwner>,
}

pub(in crate::side_table_lowering) fn register_boundary_trait_method(
    context: &mut SideTableContext<'_>,
    bootstrap_machine: MachineId,
    trait_name: &str,
    method_name: &str,
    signature_handle: syntax_trees::item::StateSignatureHandle,
    options: BoundaryTraitMethodOptions<'_>,
) -> Option<semantic_vocabulary::BoundaryMachineId> {
    let BoundaryTraitMethodOptions {
        signatures,
        type_args,
        request,
        description,
        owner_trait,
    } = options;
    use language_core::bundled_files::BuildCompanionFile;
    use terminal_check_tables::program::{
        BuildProtocolOperation, TerminalBuildFilesystemOperation as Filesystem,
    };
    let state_signature = context.syntax.items.state_signature(signature_handle);
    let source = state_signature.name.source_span().source_id;
    let companion = context
        .resolved
        .build_companions
        .iter()
        .find_map(|&(owner, file)| (owner == source).then_some(file));
    let request = match (companion, trait_name, method_name) {
        (Some(BuildCompanionFile::SandboxStreams), "SandboxOutput", "write") => Some((
            context.resolved.boundary_member(signature_handle)?,
            BuildRequestOperation::SandboxWrite,
        )),
        (Some(BuildCompanionFile::BuildProgram), "Launcher", "launch_program") => Some((
            context.resolved.boundary_member(signature_handle)?,
            BuildRequestOperation::LaunchProgram,
        )),
        (Some(BuildCompanionFile::SandboxDatagram), "Datagram", "send") => Some((
            context.resolved.boundary_member(signature_handle)?,
            BuildRequestOperation::SendDatagram,
        )),
        (Some(BuildCompanionFile::SandboxDatagram), "DatagramReplies", "receive") => Some((
            context.resolved.boundary_member(signature_handle)?,
            BuildRequestOperation::ReceiveDatagram,
        )),
        _ => request,
    };
    let filesystem = match (companion, trait_name) {
        (
            Some(BuildCompanionFile::BuildFilesystem | BuildCompanionFile::SystemFilesystem),
            "Filesystem",
        ) => match method_name {
            "open" => Some(Filesystem::OpenFile),
            "read" => Some(Filesystem::ReadFile),
            "close" => Some(Filesystem::CloseFile),
            "read_all" => Some(Filesystem::ReadAll),
            "write_all" => Some(Filesystem::WriteAll),
            "create_dir" => Some(Filesystem::CreateDirectory),
            _ => None,
        },
        (Some(BuildCompanionFile::BuildFilesystem), "MemoryFilesystemOperations") => {
            match method_name {
                "create" => Some(Filesystem::MemoryCreate),
                "write" => Some(Filesystem::MemoryWrite),
                "read" => Some(Filesystem::MemoryRead),
                "into_view" => Some(Filesystem::MemoryIntoView),
                "borrow_view" => Some(Filesystem::MemoryBorrowView),
                "borrow_mutable_view" => Some(Filesystem::MemoryBorrowMutableView),
                "directory_view" => Some(Filesystem::DirectoryView),
                _ => None,
            }
        }
        _ => None,
    };
    let parameter_handles: Vec<syntax_trees::item::StateParameterHandle> = context
        .syntax
        .items
        .state_parameters(state_signature.parameters)
        .to_vec();
    let ret_ref = state_signature.return_type;
    let reaches_span = state_signature.service_reaches;
    let invokes_span = state_signature.invokes;
    let service_reach_is_installation_bound = state_signature.service_reach_is_installation_bound;
    let suspends = state_signature.suspends;
    let blocks = state_signature.blocks;
    let terminates_guarantee = state_signature.terminates_guarantee;
    let mut parameters = Vec::with_capacity(parameter_handles.len());
    let mut erased = Vec::new();
    let mut borrowed = Vec::new();
    for parameter_handle in parameter_handles {
        let param = context.syntax.items.state_parameter(parameter_handle);
        let raw_type = context.type_reference_type(param.type_reference)?;
        let raw_type = substitute_generic_param_type(context, raw_type, type_args);
        let Ok(Some(mut value_type)) = context.lower_parameter_carrier(
            bootstrap_machine,
            param.type_reference,
            raw_type,
            type_args,
        ) else {
            return None;
        };
        if let crate::body::ValueType::Scalar(_, ref mut qualification) = value_type
            && qualification.policy.is_none()
            && let Some(policy) = context.policy_for_type_reference(param.type_reference)
        {
            qualification.policy = Some(policy);
        }
        let position = parameters.len();
        if param.relevance == language_core::BindingRelevance::Erased {
            erased.push(position);
        }
        let (access, is_slice_ref) =
            if let syntax_trees::types::TypeReferenceNode::Reference {
                access, referee, ..
            } = context
                .syntax
                .type_references
                .type_reference(param.type_reference)
            {
                let is_slice = matches!(
                    context.syntax.type_references.type_reference(*referee),
                    syntax_trees::types::TypeReferenceNode::Slice { .. }
                );
                (Some(*access), is_slice)
            } else {
                (context.reference_access(raw_type), false)
            };
        if let Some(access) = access {
            let (referent, home) = if is_slice_ref {
                (BorrowedReferent::Slice, None)
            } else {
                let home = match value_type {
                    crate::body::ValueType::Scalar(scalar, qualification) => {
                        if qualification.policy.is_some() {
                            context.intern_scalar_element_record(scalar, qualification);
                        }
                        Some(context.scalar_home_identity(scalar, qualification))
                    }
                    _ => None,
                };
                (BorrowedReferent::Value, home)
            };
            borrowed.push(Borrowed {
                position,
                proof_fields: std::sync::Arc::from(reference_observations(
                    context,
                    param.relevance,
                    access,
                    value_type,
                )?),
                access,
                referent,
                regions: Regions::NONE,
                home,
            });
        }
        parameters.push(value_type);
    }
    for type_param in context
        .syntax
        .items
        .type_parameters(state_signature.type_parameters)
        .to_vec()
    {
        let syntax_trees::item::TypeParameterKind::Value { type_reference } = type_param.kind
        else {
            continue;
        };
        let raw_type = context.type_reference_type(type_reference)?;
        if let Some(value_type) = context
            .lower_type_for_reference(bootstrap_machine, type_reference, raw_type, type_args)
            .ok()
            .flatten()
        {
            parameters.push(value_type);
        }
    }
    let result = if ret_ref.is_valid() {
        let declared = context.type_reference_type(ret_ref)?;
        let result_type = substitute_generic_param_type(context, declared, type_args);
        lower_signature_result(context, bootstrap_machine, ret_ref, result_type, type_args).ok()?
    } else {
        None
    };
    let known_installed_protocol = owner_trait.and_then(|owner| owner.installed_protocol);
    let resolved_owner: Option<(
        syntax_trees::item::ItemHandle,
        &syntax_trees::item::TraitDefinition,
        Option<bool>,
    )> = match owner_trait {
        Some(owner) => match context.syntax.items.item(owner.handle) {
            Item::Trait(trait_def) => Some((owner.handle, trait_def, Some(owner.has_overloads))),
            _ => None,
        },
        None => context.syntax.root_item_handles().iter().find_map(|&item| {
            let Item::Trait(trait_def) = context.syntax.items.item(item) else {
                return None;
            };
            context
                .syntax
                .items
                .state_signatures(trait_def.machines)
                .contains(&signature_handle)
                .then_some((item, trait_def, None))
        }),
    };
    let mut parameter_names: Vec<&str> = Vec::new();
    if let Some((_, trait_def, _)) = resolved_owner {
        parameter_names.extend(
            context
                .syntax
                .items
                .type_parameters(trait_def.type_parameters)
                .iter()
                .map(|param| param.name.as_str(context.syntax)),
        );
    }
    parameter_names.extend(
        context
            .syntax
            .items
            .type_parameters(state_signature.type_parameters)
            .iter()
            .map(|param| param.name.as_str(context.syntax)),
    );
    let reaches = Ceiling::Authored(context.lower_service_reaches_in_scope(
        reaches_span,
        &parameter_names,
        type_args,
    ));
    let entries = context.authored_invocations(invokes_span, state_signature.parameters)?;
    let invokes = Ceiling::Authored(entries.services);
    let mut signature = Signature {
        operational: OperationalCeilings {
            suspension: Some(suspends),
            blocking: Some(blocks),
            must_suspend: false,
            must_block: false,
            must_crash: false,
        },
        parameters: std::sync::Arc::from(parameters),
        erased: std::sync::Arc::from(erased),
        borrowed: std::sync::Arc::from(borrowed),
        result,
        membership_requires: std::sync::Arc::from([]),
        membership_ensures: std::sync::Arc::from([]),
        termination_premises: std::sync::Arc::from([]),
        content_ensures: std::sync::Arc::from([]),
        requires: std::sync::Arc::from([]),
        ensures: std::sync::Arc::from([]),
        crashes: CrashCeiling::DeclaredNone,
        reaches,
        invokes,
        termination: if terminates_guarantee {
            Termination::Promised
        } else {
            Termination::Silent
        },
        ranking: None,
    };
    context.last_boundary_delegation = None;
    let mut requires_text = (Vec::new(), Vec::new());
    if let Err(refusal) = super::super::contracts::lower_state_signature_contracts(
        context,
        super::super::contracts::StateSignatureContractTarget {
            signatures,
            type_param_names: &parameter_names,
            machine_id: bootstrap_machine,
            spec_type_args: type_args,
            state_sig_handle: signature_handle,
        },
        &mut signature,
        Some(&mut requires_text),
    ) {
        if refusal.reason == terminal_check_tables::RefusalReason::Violation
            && context.deferred_boundary_refusal.is_none()
        {
            context.deferred_boundary_refusal = Some(refusal);
        }
        return None;
    }
    let file_prefix = context.sources.and_then(|sources| {
        let source_id = context
            .syntax
            .items
            .state_signature(signature_handle)
            .name
            .source_span()
            .source_id;
        let file = sources.get(source_id)?;
        if file.origin.is_toolchain() {
            return None;
        }
        file.logical_filename().ok()
    });
    let overloaded_identity = resolved_owner.and_then(|(item, trait_def, known_overloads)| {
        if known_overloads == Some(false) {
            return None;
        }
        let overload_count = context
            .syntax
            .items
            .state_signatures(trait_def.machines)
            .iter()
            .filter(|&&other| {
                context
                    .syntax
                    .items
                    .state_signature(other)
                    .name
                    .as_str(context.syntax)
                    == method_name
            })
            .count();
        if overload_count <= 1 {
            return None;
        }
        let owner_sym = context.resolved.item_symbol(context.dense_index, item)?;
        let methods =
            super::super::DeclaredBoundaryMethod::for_trait(context.syntax, owner_sym, trait_def)
                .ok()?;
        methods
            .into_iter()
            .find(|method| {
                method.requirement.signature_index == signature_handle.arena_index()
                    && method.requirement.signature_generation == signature_handle.generation()
            })
            .map(|method| method.requirement_name)
    });
    let base_qualified = if companion == Some(BuildCompanionFile::BuildFilesystem) {
        format!("build::{trait_name}::{method_name}")
    } else if let Some(disambiguated) = overloaded_identity {
        disambiguated.as_ref().to_owned()
    } else {
        format!("{trait_name}::{method_name}")
    };
    let qualified = if type_args.is_empty()
        || !context
            .specialized_boundary_methods
            .iter()
            .any(|method| method.requirement.signature == signature_handle)
    {
        base_qualified
    } else {
        format!(
            "{base_qualified}#{}",
            context.specialized_boundary_methods.len() + 1
        )
    };
    let display_name = file_prefix
        .filter(|file_name| !file_name.is_empty())
        .map(|file_name| format!("{file_name}::{qualified}"));
    let boundary_id = if let Some((symbol, operation)) = request {
        let boundary = context.allocate_boundary(&qualified, signature, Default::default());
        context.build_requests.push((boundary, symbol, operation));
        boundary
    } else if let Some(operation) = description {
        let boundary = context.allocate_boundary(&qualified, signature, Default::default());
        context.description_boundaries.push((operation, boundary));
        boundary
    } else {
        context.register_boundary(0, None, qualified, signature, Default::default())
    };
    if let Some(row) = context.boundaries.rows.get_mut(boundary_id) {
        row.service_reach_is_installation_bound = service_reach_is_installation_bound;
    }
    if let Some((_, entry)) = context
        .resolved
        .system_entries
        .iter()
        .find(|(handle, _)| *handle == signature_handle)
    {
        context
            .boundaries
            .rows
            .get_mut(boundary_id)?
            .declaration
            .state = std::sync::Arc::from(entry.as_ref());
    } else if context.sources.is_some()
        && let Ok(nominal) = context.nominal_source(
            source,
            &format!("{trait_name}::{method_name}"),
            bootstrap_machine,
        )
        && let Some(row) = context.boundaries.rows.get_mut(boundary_id)
    {
        row.declaration.state = std::sync::Arc::from(nominal.identity(Some("entry")));
    }
    if !requires_text.1.is_empty() {
        context.set_boundary_requires(
            boundary_id,
            requires_text.0.into_iter().map(std::sync::Arc::from),
            requires_text.1,
        );
    }
    if let Some(display_name) = display_name {
        context
            .boundary_display_names
            .push((boundary_id, std::sync::Arc::from(display_name)));
    }
    let installed_protocol = match known_installed_protocol {
        Some(protocol) => protocol,
        None => {
            if context
                .resolved
                .build_prelude_members
                .iter()
                .any(|&(handle, _)| handle == signature_handle)
            {
                terminal_check_tables::program::BuildProtocolOperation::installed(
                    trait_name,
                    method_name,
                )
            } else {
                None
            }
        }
    };
    if let Some(operation) = installed_protocol {
        context.build_protocols.push((boundary_id, operation));
    } else if let Some(operation) = filesystem {
        context
            .build_protocols
            .push((boundary_id, BuildProtocolOperation::Filesystem(operation)));
    }
    let syntax = context.syntax;
    let lifetime_inputs = boundary_result_lifetime_inputs(
        syntax,
        syntax
            .items
            .state_parameters(syntax.items.state_signature(signature_handle).parameters),
        ret_ref,
    );
    let stored_element = (|| {
        use syntax_trees::types::TypeReferenceNode;
        use typed_trees::side_table::TypeKind;
        if !ret_ref.is_valid() {
            return None;
        }
        let declared = context.type_reference_type(ret_ref)?;
        let concrete = substitute_generic_param_type(context, declared, type_args);
        if declared == concrete
            || context.typed.type_pool.row(concrete)?.kind != TypeKind::Reference
        {
            return None;
        }
        let [handle] = syntax.items.state_parameters(state_signature.parameters) else {
            return None;
        };
        let formal = syntax.items.state_parameter(*handle);
        let TypeReferenceNode::Reference { referee, .. } =
            syntax.type_references.type_reference(formal.type_reference)
        else {
            return None;
        };
        let TypeReferenceNode::FixedArray { element_type, .. } =
            syntax.type_references.type_reference(*referee)
        else {
            return None;
        };
        (context.type_reference_type(*element_type)? == declared).then_some(vec![
            crate::declare::boundaries::BoundaryResultLifetimeInput {
                position: 0,
                referent: false,
                stored: true,
            },
        ])
    })();
    if let Some(boundary) = context.boundaries.rows.get_mut(boundary_id) {
        boundary.returns_stored_element = stored_element.is_some();
        let lifetime_inputs = stored_element.or(lifetime_inputs);
        boundary.kind = semantic_vocabulary::BoundaryRequirementKind::Trait;
        boundary.envelope.invocations = entries
            .parameters
            .into_iter()
            .map(crate::publication::reach::SourceInvocation::Parameter)
            .collect();
        boundary.result_lifetime_inputs = lifetime_inputs;
        // A host request and a component export must commit the same authored types.
        if description.is_none() {
            let signature = context.syntax.items.state_signature(signature_handle);
            if let Ok((parameters, result)) = super::super::native_services::declared_types(
                context.syntax,
                signature.parameters,
                ret_ref,
            ) {
                boundary
                    .declaration
                    .set_declared_types(parameters, result.unwrap_or_else(|| "unit".to_owned()));
            }
        }
        if matches!(boundary.signature.termination, Termination::Promised) {
            boundary.envelope.termination = terminal_psi::TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            };
        }
    }
    if let Some(evaluation) = context.last_boundary_delegation.take() {
        context
            .delegated_boundaries
            .push(super::super::contracts::DelegatedBoundaryRecord {
                boundary_id,
                evaluation,
            });
    }
    Some(boundary_id)
}

/// Lifetime names written anywhere in a declared type: reference lifetimes and
/// the lifetime arguments of data applications, through nested type arguments.
pub(in crate::side_table_lowering) fn written_lifetimes(
    syntax: &syntax_trees::SyntaxTrees,
    reference: syntax_trees::types::TypeReferenceHandle,
    lifetimes: &mut Vec<String>,
) {
    use syntax_trees::types::TypeReferenceNode;
    if !reference.is_valid() {
        return;
    }
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Reference {
            referee, lifetime, ..
        } => {
            if let Some(lifetime) = lifetime {
                lifetimes.push(lifetime.as_str(syntax).to_owned());
            }
            written_lifetimes(syntax, *referee, lifetimes);
        }
        TypeReferenceNode::Generic {
            lifetime_arguments,
            arguments,
            ..
        } => {
            lifetimes.extend(
                lifetime_arguments
                    .iter()
                    .map(|name| name.as_str(syntax).to_owned()),
            );
            for &argument in syntax.type_references.type_reference_handles(*arguments) {
                written_lifetimes(syntax, argument, lifetimes);
            }
        }
        TypeReferenceNode::Constrained { base_type, .. } => {
            written_lifetimes(syntax, *base_type, lifetimes);
        }
        TypeReferenceNode::FixedArray { element_type, .. }
        | TypeReferenceNode::Slice { element_type } => {
            written_lifetimes(syntax, *element_type, lifetimes);
        }
        TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::Named(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => {}
    }
}

/// The source formals a boundary result borrows from: every runtime formal
/// whose declared type carries a lifetime the result type names
/// (lifetimes.md, "Returned views"). `register<'source>(capacity: Capacity,
/// buffer: @'source Buffer) -> Pending<'source>` yields `[1]`, so the
/// returned `Pending` keeps the loan of `buffer` live. A result naming no
/// lifetime yields `None` and keeps its elided publication.
pub(super) fn boundary_result_lifetime_inputs(
    syntax: &syntax_trees::SyntaxTrees,
    parameters: &[syntax_trees::item::StateParameterHandle],
    return_type: syntax_trees::types::TypeReferenceHandle,
) -> Option<Vec<crate::declare::boundaries::BoundaryResultLifetimeInput>> {
    let mut result = Vec::new();
    written_lifetimes(syntax, return_type, &mut result);
    if result.is_empty() {
        return None;
    }
    let mut inputs = Vec::new();
    let mut carried = Vec::new();
    for (position, &handle) in parameters.iter().enumerate() {
        let parameter = syntax.items.state_parameter(handle);
        if parameter.relevance == language_core::BindingRelevance::Erased {
            continue;
        }
        let mut parameter_ref = parameter.type_reference;
        while parameter_ref.is_valid() {
            if let syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } =
                syntax.type_references.type_reference(parameter_ref)
            {
                parameter_ref = *base_type;
            } else {
                break;
            }
        }
        match syntax.type_references.type_reference(parameter_ref) {
            syntax_trees::types::TypeReferenceNode::Reference {
                referee, lifetime, ..
            } => {
                let referent = lifetime.as_ref().is_some_and(|name| {
                    let text = name.as_str(syntax);
                    result.iter().any(|existing| existing == text)
                });
                carried.clear();
                written_lifetimes(syntax, *referee, &mut carried);
                let stored = carried.iter().any(|name| result.contains(name));
                if referent || stored {
                    inputs.push(crate::declare::boundaries::BoundaryResultLifetimeInput {
                        position,
                        referent,
                        stored,
                    });
                }
            }
            _ => {
                carried.clear();
                written_lifetimes(syntax, parameter_ref, &mut carried);
                if carried.iter().any(|name| result.contains(name)) {
                    inputs.push(crate::declare::boundaries::BoundaryResultLifetimeInput {
                        position,
                        referent: false,
                        stored: true,
                    });
                }
            }
        }
    }
    Some(inputs)
}

pub(super) fn find_interned_const_u64(
    typed: &typed_trees::side_table::TypedSideTable,
    value: u64,
) -> Option<u32> {
    let low = value as u32;
    let high = (value >> 32) as u32;
    typed
        .type_pool
        .rows
        .iter()
        .enumerate()
        .find_map(|(row_index, row)| {
            (row.kind == typed_trees::side_table::TypeKind::ConstInteger
                && row.data_first == TypeId::U64.raw()
                && row.data_second == low
                && row.data_third == high)
                .then_some((row_index + 1) as u32)
        })
}

pub(super) fn unwrap_reference_type_id(
    typed: &typed_trees::side_table::TypedSideTable,
    mut type_id: TypeId,
) -> TypeId {
    while let Some(row) = typed.type_pool.row(type_id) {
        if row.kind == typed_trees::side_table::TypeKind::Reference
            && let Some(inner) = TypeId::new(row.data_first)
        {
            type_id = inner;
        } else {
            break;
        }
    }
    type_id
}

pub(super) fn type_contains_generic_param(
    typed: &typed_trees::side_table::TypedSideTable,
    ty: TypeId,
) -> bool {
    fn walk(typed: &typed_trees::side_table::TypedSideTable, ty: TypeId, depth: usize) -> bool {
        if depth >= 16 {
            return false;
        }
        let Some(row) = typed.type_pool.row(ty) else {
            return false;
        };
        match row.kind {
            typed_trees::side_table::TypeKind::GenericParam => true,
            typed_trees::side_table::TypeKind::GenericInstance => typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .iter()
                .any(|&arg| TypeId::new(arg).is_some_and(|arg_ty| walk(typed, arg_ty, depth + 1))),
            typed_trees::side_table::TypeKind::Reference
            | typed_trees::side_table::TypeKind::Slice
            | typed_trees::side_table::TypeKind::Array => {
                TypeId::new(row.data_first).is_some_and(|inner| walk(typed, inner, depth + 1))
            }
            _ => false,
        }
    }
    walk(typed, ty, 0)
}

pub(super) fn substitute_caller_generic_param(
    typed: &typed_trees::side_table::TypedSideTable,
    ty: TypeId,
    caller_spec_args: &[u32],
) -> TypeId {
    fn walk(
        typed: &typed_trees::side_table::TypedSideTable,
        ty: TypeId,
        caller_spec_args: &[u32],
        depth: usize,
    ) -> TypeId {
        if depth >= 16 || caller_spec_args.is_empty() {
            return ty;
        }
        let Some(row) = typed.type_pool.row(ty) else {
            return ty;
        };
        match row.kind {
            typed_trees::side_table::TypeKind::GenericParam => {
                if let Some(&raw_arg) = caller_spec_args.get(row.data_second as usize)
                    && let Some(concrete) = TypeId::new(raw_arg)
                {
                    return concrete;
                }
                ty
            }
            typed_trees::side_table::TypeKind::GenericInstance => {
                let raw_args = typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third);
                let mut changed = false;
                let mut substituted = Vec::with_capacity(raw_args.len());
                for &raw_arg in raw_args {
                    if let Some(arg_ty) = TypeId::new(raw_arg) {
                        let next = walk(typed, arg_ty, caller_spec_args, depth + 1);
                        if next != arg_ty {
                            changed = true;
                        }
                        substituted.push(next.raw());
                    } else {
                        substituted.push(raw_arg);
                    }
                }
                if !changed {
                    return ty;
                }
                typed
                    .type_pool
                    .rows
                    .iter()
                    .enumerate()
                    .find_map(|(row_index, candidate)| {
                        (candidate.kind == typed_trees::side_table::TypeKind::GenericInstance
                            && candidate.data_first == row.data_first
                            && typed
                                .type_pool
                                .arguments_slice(candidate.data_second, candidate.data_third)
                                == substituted.as_slice())
                        .then(|| TypeId::new((row_index + 1) as u32))
                        .flatten()
                    })
                    .unwrap_or(ty)
            }
            typed_trees::side_table::TypeKind::Reference => {
                let Some(inner) = TypeId::new(row.data_first) else {
                    return ty;
                };
                let next = walk(typed, inner, caller_spec_args, depth + 1);
                if next == inner {
                    return ty;
                }
                typed
                    .type_pool
                    .rows
                    .iter()
                    .enumerate()
                    .find_map(|(row_index, candidate)| {
                        (candidate.kind == typed_trees::side_table::TypeKind::Reference
                            && candidate.data_first == next.raw()
                            && candidate.data_second == row.data_second
                            && candidate.data_third == row.data_third)
                            .then(|| TypeId::new((row_index + 1) as u32))
                            .flatten()
                    })
                    .unwrap_or(ty)
            }
            typed_trees::side_table::TypeKind::Slice => {
                let Some(inner) = TypeId::new(row.data_first) else {
                    return ty;
                };
                let next = walk(typed, inner, caller_spec_args, depth + 1);
                if next == inner {
                    return ty;
                }
                typed
                    .type_pool
                    .rows
                    .iter()
                    .enumerate()
                    .find_map(|(row_index, candidate)| {
                        (candidate.kind == typed_trees::side_table::TypeKind::Slice
                            && candidate.data_first == next.raw())
                        .then(|| TypeId::new((row_index + 1) as u32))
                        .flatten()
                    })
                    .unwrap_or(ty)
            }
            _ => ty,
        }
    }
    walk(typed, ty, caller_spec_args, 0)
}

pub(super) fn register_specialized_generic_boundary_methods(
    context: &mut SideTableContext<'_>,
    signatures: &arena::IdTable<MachineId, Signature>,
    bootstrap_machine: MachineId,
    root_items: &[ItemHandle],
    in_scope: impl Fn(source_text::SourceId) -> bool,
    matching_slots_by_source: &mut arena::FlatFnvMap<MachineSource, Vec<u32>>,
    files_with_generic_calls: &mut Option<arena::FlatFnvMap<usize, ()>>,
) {
    let mut generic_methods: Vec<(
        symbol_resolved_trees::side_table::SymbolId,
        String,
        String,
        syntax_trees::item::StateSignatureHandle,
        usize,
    )> = Vec::new();
    for &item_handle in root_items {
        let Item::Trait(trait_def) = context.syntax.items.item(item_handle) else {
            continue;
        };
        if !trait_def.is_boundary || !in_scope(trait_def.name.source_span().source_id) {
            continue;
        }
        let trait_name = trait_def.name.as_str(context.syntax).to_owned();
        let Some(owner) = context
            .resolved
            .item_symbol(context.dense_index, item_handle)
        else {
            continue;
        };
        let trait_param_count = context
            .syntax
            .items
            .type_parameters(trait_def.type_parameters)
            .len();
        for &sig_handle in context.syntax.items.state_signatures(trait_def.machines) {
            let state_signature = context.syntax.items.state_signature(sig_handle);
            let method_param_count = context
                .syntax
                .items
                .type_parameters(state_signature.type_parameters)
                .len();
            let total_parameters = trait_param_count + method_param_count;
            if total_parameters == 0 {
                continue;
            }
            generic_methods.push((
                owner,
                trait_name.clone(),
                state_signature.name.as_str(context.syntax).to_owned(),
                sig_handle,
                total_parameters,
            ));
        }
    }
    if generic_methods.is_empty() {
        return;
    }

    let mut generic_method_by_symbol: arena::FlatFnvMap<u32, usize> =
        arena::FlatFnvMap::with_capacity(generic_methods.len());
    for (index, &(_, _, _, sig_handle, _)) in generic_methods.iter().enumerate() {
        if let Some(member) = context.resolved.boundary_member(sig_handle) {
            generic_method_by_symbol.insert(member.raw(), index);
        }
    }
    if generic_method_by_symbol.is_empty() {
        return;
    }
    let call_targets_generic_method =
        |slot: u32, call_handle: syntax_trees::expression::ExpressionHandle| -> Option<usize> {
            let syntax_trees::expression::ExpressionNode::Call(call) =
                context.syntax.expressions.expression(call_handle)
            else {
                return None;
            };
            let member = context
                .typed
                .call_target_for_expression(slot)
                .and_then(SymbolId::new)
                .or_else(|| {
                    context
                        .resolved
                        .expression_symbol(context.dense_index, call_handle)
                })
                .or_else(|| {
                    context
                        .resolved
                        .expression_symbol(context.dense_index, call.callee)
                })?;
            generic_method_by_symbol.get(member.raw()).copied()
        };

    // Stage 04 records calls in the caller's local expression coordinates.
    // Index only live applications, in source order and then specialization
    // order, so distinct callers cannot lend each other type arguments.
    let mut callers: Vec<(u32, super::super::context::BoundaryCallSiteScope)> = Vec::new();
    let mut live = vec![false; context.prepared.specialization_count()];
    for spec in context.machine_plans.iter().filter_map(|plan| plan.spec_id) {
        live[spec.zero_based_index()] = true;
    }
    if live.is_empty() {
        // Monomorphic inputs with no specialization table use global slots.
        for (handle, node) in context.syntax.expressions.iter_expressions() {
            if matches!(node, syntax_trees::expression::ExpressionNode::Call(_))
                && let Some(slot) = context.dense_index.expression_slot(handle)
                && call_targets_generic_method(slot, handle).is_some()
            {
                callers.push((
                    slot,
                    super::super::context::BoundaryCallSiteScope::Unspecialized,
                ));
            }
        }
    } else {
        use prepared_source::side_table::PreparedCallTarget;
        for site in &context.prepared.closed_calls {
            if !matches!(
                site.target,
                PreparedCallTarget::Boundary { .. } | PreparedCallTarget::Provider { .. }
            ) || live.get(site.caller_spec.zero_based_index()) != Some(&true)
            {
                continue;
            }
            let Some(caller) = context.prepared.specialization(site.caller_spec) else {
                continue;
            };
            if site.local_expression_index < caller.body_expression_count
                && let Some(slot) = caller
                    .body_expression_base
                    .checked_add(site.local_expression_index)
                && let Some(handle) = context.dense_index.expressions.handle_at(slot as usize)
                && call_targets_generic_method(slot, handle).is_some()
            {
                callers.push((
                    slot,
                    super::super::context::BoundaryCallSiteScope::Spec(site.caller_spec),
                ));
            }
        }
    }
    // Deduplicate AST scans by `MachineSource` across fixed-point iterations:
    // thousands of specializations share the same generic machine AST, and only
    // calls targeting a generic boundary method need to be recorded.
    // Scan the global expression table once to find which source files even
    // contain a call targeting a generic boundary method.
    let files_with_generic_calls = files_with_generic_calls.get_or_insert_with(|| {
        let mut files = arena::FlatFnvMap::new();
        for (expression_handle, node) in context.syntax.expressions.iter_expressions() {
            if matches!(node, syntax_trees::expression::ExpressionNode::Call(_))
                && let Some(slot) = context.dense_index.expression_slot(expression_handle)
                && call_targets_generic_method(slot, expression_handle).is_some()
            {
                let source_id = context
                    .syntax
                    .expressions
                    .source_span(expression_handle)
                    .source_id;
                files.insert(source_id.0, ());
            }
        }
        files
    });
    if !files_with_generic_calls.is_empty() {
        for plan in &context.machine_plans {
            if plan.state_index != 0 {
                continue;
            }
            let Some(machine_decl) = context.machine_decl(plan.source) else {
                continue;
            };
            let source_id = machine_decl.name.source_span().source_id;
            if !files_with_generic_calls.contains_key(source_id.0) {
                continue;
            }
            let scope = if let Some(synthetic_index) = plan.synthetic_spec {
                super::super::context::BoundaryCallSiteScope::SyntheticConformance(synthetic_index)
            } else if let Some(spec_id) = plan.spec_id {
                super::super::context::BoundaryCallSiteScope::Spec(spec_id)
            } else {
                super::super::context::BoundaryCallSiteScope::Unspecialized
            };
            let slots = if let Some(existing) = matching_slots_by_source.get(plan.source) {
                existing.as_slice()
            } else {
                let mut found = Vec::new();
                syntax_trees::visit::visit_machine_expressions(
                    context.syntax,
                    machine_decl,
                    None,
                    &|_| None,
                    &mut |expression_handle| {
                        if matches!(
                            context.syntax.expressions.expression(expression_handle),
                            syntax_trees::expression::ExpressionNode::Call(_)
                        ) && let Some(slot) =
                            context.dense_index.expression_slot(expression_handle)
                            && call_targets_generic_method(slot, expression_handle).is_some()
                        {
                            found.push(slot);
                        }
                    },
                );
                matching_slots_by_source.insert(plan.source, found);
                matching_slots_by_source
                    .get(plan.source)
                    .map_or(&[][..], Vec::as_slice)
            };
            for &slot in slots {
                callers.push((slot, scope));
            }
        }
    }
    callers.sort_unstable_by_key(|&(slot, scope)| {
        (
            slot,
            scope.sort_key(|spec_id| context.machine_for_spec(spec_id)),
        )
    });
    callers.dedup();

    let mut registered_specializations: Vec<(
        syntax_trees::item::StateSignatureHandle,
        Vec<u32>,
        Vec<syntax_trees::types::TypeReferenceHandle>,
        Vec<(usize, u64)>,
        semantic_vocabulary::BoundaryMachineId,
    )> = context
        .specialized_boundary_methods
        .iter()
        .map(|entry| {
            (
                entry.requirement.signature,
                entry.type_args.to_vec(),
                entry.type_arg_refs.to_vec(),
                entry.const_overrides.to_vec(),
                entry.boundary_id,
            )
        })
        .collect();

    for sites in callers.chunk_by(|first, second| first.0 == second.0) {
        let call_slot = sites[0].0;
        let Some(call_handle) = context
            .dense_index
            .expressions
            .handle_at(call_slot as usize)
        else {
            continue;
        };
        if !in_scope(
            context
                .syntax
                .expressions
                .source_span(call_handle)
                .source_id,
        ) {
            continue;
        }
        let syntax_trees::expression::ExpressionNode::Call(call) =
            context.syntax.expressions.expression(call_handle)
        else {
            continue;
        };
        let Some(member) = context
            .typed
            .call_target_for_expression(call_slot)
            .and_then(SymbolId::new)
            .or_else(|| {
                context
                    .resolved
                    .expression_symbol(context.dense_index, call_handle)
            })
            .or_else(|| {
                context
                    .resolved
                    .expression_symbol(context.dense_index, call.callee)
            })
        else {
            continue;
        };
        let Some(&method_index) = generic_method_by_symbol.get(member.raw()) else {
            continue;
        };
        let &(owner, ref trait_name, ref method_name, sig_handle, total_parameters) =
            &generic_methods[method_index];
        let call = call.clone();
        let argument_handles: Vec<syntax_trees::expression::ExpressionHandle> = context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        let parameter_handles: Vec<syntax_trees::item::StateParameterHandle> = context
            .syntax
            .items
            .state_parameters(context.syntax.items.state_signature(sig_handle).parameters)
            .to_vec();

        for &(_, scope) in sites {
            let spec_opt = scope.active_spec();
            let (caller_spec_args, caller_spec_arg_refs, caller_const_overrides): (
                Vec<u32>,
                Vec<syntax_trees::types::TypeReferenceHandle>,
                Vec<(usize, u64)>,
            ) = match scope {
                super::super::context::BoundaryCallSiteScope::Spec(spec_id) => (
                    context.prepared.specialization_type_args(spec_id).to_vec(),
                    context.spec_type_arg_refs_for(Some(spec_id)),
                    Vec::new(),
                ),
                super::super::context::BoundaryCallSiteScope::SyntheticConformance(
                    synthetic_index,
                ) => {
                    let synth = &context.synthetic_conformance_specs[synthetic_index];
                    (
                        synth.type_args.to_vec(),
                        synth.type_arg_refs.to_vec(),
                        synth.const_overrides.to_vec(),
                    )
                }
                super::super::context::BoundaryCallSiteScope::Unspecialized => {
                    (Vec::new(), Vec::new(), Vec::new())
                }
            };

            let caller_parameters: Vec<&syntax_trees::item::TypeParameter> = match scope {
                super::super::context::BoundaryCallSiteScope::Spec(spec_id) => context
                    .prepared
                    .specs
                    .get(spec_id.zero_based_index())
                    .and_then(|entry| {
                        context.machine_source_for_symbol(entry.declaration_symbol_id)
                    })
                    .map(|source| {
                        let mut parameters = Vec::new();
                        if let Some(conformance_item) = source.conformance()
                            && let Item::Conformance(conformance_def) =
                                context.syntax.items.item(conformance_item)
                        {
                            parameters.extend(
                                context
                                    .syntax
                                    .items
                                    .type_parameters(conformance_def.type_parameters)
                                    .iter(),
                            );
                        }
                        if let Some(declaration) = context.machine_decl(source) {
                            parameters.extend(
                                context
                                    .syntax
                                    .items
                                    .type_parameters(declaration.type_parameters)
                                    .iter(),
                            );
                        }
                        parameters
                    })
                    .unwrap_or_default(),
                super::super::context::BoundaryCallSiteScope::SyntheticConformance(
                    synthetic_index,
                ) => context
                    .machine_plans
                    .iter()
                    .find(|plan| {
                        plan.synthetic_spec == Some(synthetic_index) && plan.state_index == 0
                    })
                    .map(|plan| {
                        let mut parameters = Vec::new();
                        if let Some(conformance_item) = plan.source.conformance()
                            && let Item::Conformance(conformance_def) =
                                context.syntax.items.item(conformance_item)
                        {
                            parameters.extend(
                                context
                                    .syntax
                                    .items
                                    .type_parameters(conformance_def.type_parameters)
                                    .iter(),
                            );
                        }
                        if let Some(declaration) = context.machine_decl(plan.source) {
                            parameters.extend(
                                context
                                    .syntax
                                    .items
                                    .type_parameters(declaration.type_parameters)
                                    .iter(),
                            );
                        }
                        parameters
                    })
                    .unwrap_or_default(),
                super::super::context::BoundaryCallSiteScope::Unspecialized => Vec::new(),
            };

            let mut type_args: Vec<u32> = vec![0; total_parameters];
            let mut type_arg_refs: Vec<syntax_trees::types::TypeReferenceHandle> =
                vec![syntax_trees::types::TypeReferenceHandle::invalid(); total_parameters];
            let unwrap_alias_ref = |context: &SideTableContext<'_>,
                                    mut reference: syntax_trees::types::TypeReferenceHandle|
             -> syntax_trees::types::TypeReferenceHandle {
                for _ in 0..8 {
                    if !reference.is_valid() {
                        break;
                    }
                    if let syntax_trees::types::TypeReferenceNode::Named(_) =
                        context.syntax.type_references.type_reference(reference)
                        && let Some(symbol) =
                            context.resolved.type_symbol(context.dense_index, reference)
                        && let Some(item) = context.item_for_symbol(symbol.raw())
                        && let Item::TypeAlias(alias) = context.syntax.items.item(item)
                        && alias.type_parameters.is_empty()
                        && alias.expansion.is_valid()
                    {
                        reference = alias.expansion;
                        continue;
                    }
                    break;
                }
                reference
            };
            let receiver_arguments = if call.target_is_static
                && call.receiver.is_valid()
                && let syntax_trees::expression::ExpressionNode::TypeExpression(reference) =
                    context.syntax.expressions.expression(call.receiver)
                && let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
                    context.syntax.type_references.type_reference(*reference)
            {
                context
                    .syntax
                    .type_references
                    .type_reference_handles(*arguments)
            } else {
                &[]
            };
            if receiver_arguments.len() > total_parameters {
                continue;
            }
            for (position, &reference) in receiver_arguments.iter().enumerate() {
                if let Some(raw) = context.type_reference_type(reference) {
                    let concrete =
                        substitute_caller_generic_param(context.typed, raw, &caller_spec_args);
                    if context.typed.type_pool.kind(concrete)
                        != Some(typed_trees::side_table::TypeKind::GenericParam)
                    {
                        type_args[position] = concrete.raw();
                        if let Some(raw_row) = context.typed.type_pool.row(raw)
                            && raw_row.kind == typed_trees::side_table::TypeKind::GenericParam
                            && let Some(&forwarded) =
                                caller_spec_arg_refs.get(raw_row.data_second as usize)
                            && forwarded.is_valid()
                        {
                            type_arg_refs[position] = unwrap_alias_ref(context, forwarded);
                        } else {
                            let resolved_ref = unwrap_alias_ref(context, reference);
                            if context.type_reference_has_constrained_descendant(resolved_ref) {
                                type_arg_refs[position] = resolved_ref;
                            }
                        }
                        continue;
                    }
                }
                if let syntax_trees::types::TypeReferenceNode::Named(name) =
                    context.syntax.type_references.type_reference(reference)
                    && let Some(caller_idx) = caller_parameters.iter().position(|parameter| {
                        parameter.name.as_str(context.syntax) == name.as_str(context.syntax)
                    })
                    && let Some(&caller_raw) = caller_spec_args.get(caller_idx)
                    && let Some(cid) = TypeId::new(caller_raw)
                    && !matches!(
                        context.typed.type_pool.kind(cid),
                        Some(typed_trees::side_table::TypeKind::GenericParam)
                    )
                {
                    type_args[position] = cid.raw();
                    if let Some(&forwarded) = caller_spec_arg_refs.get(caller_idx)
                        && forwarded.is_valid()
                    {
                        type_arg_refs[position] = unwrap_alias_ref(context, forwarded);
                    }
                }
            }
            let mut const_overrides: Vec<(usize, u64)> = Vec::new();
            let mut satisfied_erased_const: Vec<bool> = vec![false; total_parameters];

            let mut explicit_static_arguments: Vec<
                syntax_trees::expression::StaticMachineArgument,
            > = Vec::new();
            if call.target_is_static
                && call.receiver.is_valid()
                && let syntax_trees::expression::ExpressionNode::Name {
                    application: Some(app),
                    ..
                } = context.syntax.expressions.expression(call.receiver)
            {
                explicit_static_arguments.extend(app.arguments.iter().cloned());
            }
            if !call.machine_arguments.is_empty() {
                explicit_static_arguments.extend(call.machine_arguments.iter().cloned());
            } else if call.callee.is_valid()
                && let syntax_trees::expression::ExpressionNode::Name {
                    application: Some(app),
                    ..
                } = context.syntax.expressions.expression(call.callee)
            {
                explicit_static_arguments.extend(app.arguments.iter().cloned());
            }

            let decode_caller_const = |caller_raw: u32| -> Option<u64> {
                if let Some(const_id) =
                    prepared_source::side_table::decode_spec_const_value(caller_raw)
                {
                    match context.prepared.const_value(const_id) {
                        Some(prepared_source::side_table::PreparedConstValue::Uint(
                            unsigned_value,
                        )) => Some(unsigned_value),
                        Some(prepared_source::side_table::PreparedConstValue::Int(
                            signed_value,
                        )) if signed_value >= 0 => Some(signed_value as u64),
                        _ => None,
                    }
                } else if let Some(cid) = TypeId::new(caller_raw)
                    && let Some(crow) = context.typed.type_pool.row(cid)
                    && crow.kind == typed_trees::side_table::TypeKind::ConstInteger
                {
                    Some(u64::from(crow.data_second) | (u64::from(crow.data_third) << 32))
                } else if (caller_raw & 0x4000_0000) == 0 {
                    Some(u64::from(caller_raw))
                } else {
                    None
                }
            };

            let method_type_parameters: Vec<(bool, bool, bool)> = context
                .syntax
                .items
                .type_parameters(
                    context
                        .syntax
                        .items
                        .state_signature(sig_handle)
                        .type_parameters,
                )
                .iter()
                .map(|tp| {
                    (
                        matches!(tp.kind, syntax_trees::item::TypeParameterKind::Const { .. }),
                        matches!(tp.kind, syntax_trees::item::TypeParameterKind::Value { .. }),
                        matches!(
                            tp.kind,
                            syntax_trees::item::TypeParameterKind::Machine { .. }
                        ),
                    )
                })
                .collect();

            // Runtime value parameters travel as trailing call arguments, not static type args.
            for (method_index, &(_, is_value_param, _)) in method_type_parameters.iter().enumerate()
            {
                let parameter_index = receiver_arguments.len() + method_index;
                if parameter_index < total_parameters && is_value_param {
                    satisfied_erased_const[parameter_index] = true;
                }
            }

            // 1. Collect explicit static arguments (`Mark::record::<T>`, `CText::length::<4>`,
            // `BoundedValue::bound::<Maximum>`, `CallbackApply::apply::<identity>`).
            for (method_index, static_argument) in explicit_static_arguments.iter().enumerate() {
                let parameter_index = receiver_arguments.len() + method_index;
                if parameter_index >= total_parameters {
                    break;
                }
                let (is_const_param, is_value_param, is_machine_param) = method_type_parameters
                    .get(method_index)
                    .copied()
                    .unwrap_or((false, false, false));
                if is_value_param {
                    satisfied_erased_const[parameter_index] = true;
                    continue;
                }
                // A forwarded case is owned by the caller specialization. The
                // unspecialized application can still point at its parameter.
                if is_const_param
                    && let Some(symbol) = context
                        .resolved
                        .static_argument_symbol(context.dense_index, static_argument)
                    && let Some(index) = caller_parameters.iter().position(|parameter| {
                        context
                            .resolved
                            .parameter_symbol(parameter.name.source_span())
                            == Some(symbol)
                    })
                    && let Some(&raw) = caller_spec_args.get(index)
                    && let (super::super::context::CanonicalGenericArg::Raw(case), _) =
                        context.canonicalize_generic_arg(raw, &[], 0)
                    && context.nullary_index_case(case).is_some()
                {
                    type_args[parameter_index] = case;
                    satisfied_erased_const[parameter_index] = true;
                    continue;
                }
                if !is_machine_param
                    && let Some(application) = context
                        .typed
                        .applied_call_argument(call_slot, method_index as u32)
                {
                    type_args[parameter_index] = application.raw();
                    satisfied_erased_const[parameter_index] = is_const_param;
                    continue;
                }
                if let Some(lit) = &static_argument.const_literal
                    && let Some(literal_value) = lit.value_u64()
                {
                    if let Some(const_ty) = find_interned_const_u64(context.typed, literal_value) {
                        type_args[parameter_index] = const_ty;
                    }
                    const_overrides.push((parameter_index, literal_value));
                    continue;
                }
                if static_argument.type_reference.is_valid()
                    && let Some(raw_ty) =
                        context.type_reference_type(static_argument.type_reference)
                {
                    if is_const_param
                        && let Some(row) = context.typed.type_pool.row(raw_ty)
                        && row.kind == typed_trees::side_table::TypeKind::GenericParam
                        && let Some(const_value) = caller_const_overrides
                            .iter()
                            .find(|&&(ci, _)| ci == row.data_second as usize)
                            .map(|&(_, override_value)| override_value)
                            .or_else(|| {
                                caller_spec_args
                                    .get(row.data_second as usize)
                                    .copied()
                                    .and_then(decode_caller_const)
                            })
                    {
                        if let Some(const_ty) = find_interned_const_u64(context.typed, const_value)
                        {
                            type_args[parameter_index] = const_ty;
                        }
                        const_overrides.push((parameter_index, const_value));
                        continue;
                    }
                    let concrete =
                        substitute_caller_generic_param(context.typed, raw_ty, &caller_spec_args);
                    if !matches!(
                        context.typed.type_pool.kind(concrete),
                        Some(typed_trees::side_table::TypeKind::GenericParam)
                    ) {
                        type_args[parameter_index] = concrete.raw();
                        if let Some(raw_row) = context.typed.type_pool.row(raw_ty)
                            && raw_row.kind == typed_trees::side_table::TypeKind::GenericParam
                            && let Some(&forwarded) =
                                caller_spec_arg_refs.get(raw_row.data_second as usize)
                            && forwarded.is_valid()
                        {
                            type_arg_refs[parameter_index] = unwrap_alias_ref(context, forwarded);
                        } else {
                            let resolved_ref =
                                unwrap_alias_ref(context, static_argument.type_reference);
                            if context.type_reference_has_constrained_descendant(resolved_ref) {
                                type_arg_refs[parameter_index] = resolved_ref;
                            }
                        }
                        continue;
                    }
                }
                if let Some(symbol) = context
                    .resolved
                    .static_argument_symbol(context.dense_index, static_argument)
                    && let Some(caller_idx) = caller_parameters.iter().position(|parameter| {
                        context
                            .resolved
                            .parameter_symbol(parameter.name.source_span())
                            == Some(symbol)
                    })
                    && let Some(&caller_raw) = caller_spec_args.get(caller_idx)
                {
                    if is_machine_param
                        && (prepared_source::side_table::decode_spec_callable(caller_raw).is_some()
                            || (caller_raw & 0x4000_0000) != 0)
                    {
                        type_args[parameter_index] = caller_raw;
                        satisfied_erased_const[parameter_index] = true;
                        continue;
                    }
                    if is_const_param {
                        if let Some(const_value) = caller_const_overrides
                            .iter()
                            .find(|&&(ci, _)| ci == caller_idx)
                            .map(|&(_, override_value)| override_value)
                            .or_else(|| decode_caller_const(caller_raw))
                        {
                            if let Some(const_ty) =
                                find_interned_const_u64(context.typed, const_value)
                            {
                                type_args[parameter_index] = const_ty;
                            }
                            const_overrides.push((parameter_index, const_value));
                            continue;
                        }
                        if prepared_source::side_table::decode_spec_callable(caller_raw).is_some()
                            || (caller_raw & 0x4000_0000) != 0
                        {
                            type_args[parameter_index] = caller_raw;
                            satisfied_erased_const[parameter_index] = true;
                            continue;
                        }
                    } else if let Some(cid) = TypeId::new(caller_raw)
                        && !matches!(
                            context.typed.type_pool.kind(cid),
                            Some(typed_trees::side_table::TypeKind::GenericParam)
                        )
                    {
                        type_args[parameter_index] = cid.raw();
                        if let Some(&forwarded) = caller_spec_arg_refs.get(caller_idx)
                            && forwarded.is_valid()
                        {
                            type_arg_refs[parameter_index] = unwrap_alias_ref(context, forwarded);
                        }
                        continue;
                    }
                }
                if !is_const_param
                    && let Some(symbol) = context
                        .resolved
                        .static_argument_symbol(context.dense_index, static_argument)
                    && let Some(item) = context.item_for_symbol(symbol.raw())
                    && let Item::TypeAlias(alias) = context.syntax.items.item(item)
                    && alias.type_parameters.is_empty()
                    && alias.expansion.is_valid()
                {
                    let resolved_ref = unwrap_alias_ref(context, alias.expansion);
                    if let Some(alias_ty) = context
                        .typed
                        .symbol_type(symbol.zero_based_index() as u32)
                        .or_else(|| context.type_reference_type(resolved_ref))
                    {
                        type_args[parameter_index] = alias_ty.raw();
                        if context.type_reference_has_constrained_descendant(resolved_ref) {
                            type_arg_refs[parameter_index] = resolved_ref;
                        }
                        continue;
                    }
                }
                if !is_const_param && let [name] = static_argument.path.as_ref() {
                    let mut declarations = root_items.iter().filter_map(|&handle| {
                        let Item::Data(data) = context.syntax.items.item(handle) else {
                            return None;
                        };
                        if data.name.as_str(context.syntax) != name.as_str(context.syntax)
                            || data.name.source_span().source_id != name.source_span().source_id
                            || !data.type_parameters.is_empty()
                        {
                            return None;
                        }
                        let symbol = context.resolved.item_symbol(context.dense_index, handle)?;
                        context.typed.symbol_type(symbol.zero_based_index() as u32)
                    });
                    if let Some(concrete) = declarations.next()
                        && declarations.next().is_none()
                    {
                        type_args[parameter_index] = concrete.raw();
                        continue;
                    }
                }
                if (is_const_param || is_machine_param)
                    && let Some(symbol) = context
                        .resolved
                        .static_argument_symbol(context.dense_index, static_argument)
                    && let Some(argument) =
                        prepared_source::side_table::encode_spec_symbol(symbol.raw())
                {
                    type_args[parameter_index] = argument;
                    satisfied_erased_const[parameter_index] = true;
                }
            }

            // 2. Infer omitted type/const arguments from call actuals (`CText::length(@value.bytes)`).
            for (&param_handle, &actual_expr) in
                parameter_handles.iter().zip(argument_handles.iter())
            {
                let param = context.syntax.items.state_parameter(param_handle);
                let Some(param_ty) = context.type_reference_type(param.type_reference) else {
                    continue;
                };
                let Some(raw_actual_ty) = context.effective_expression_type(spec_opt, actual_expr)
                else {
                    continue;
                };
                let actual_type = unwrap_reference_type_id(
                    context.typed,
                    substitute_caller_generic_param(
                        context.typed,
                        raw_actual_ty,
                        &caller_spec_args,
                    ),
                );
                let parameter_inner = unwrap_reference_type_id(context.typed, param_ty);
                let Some(param_row) = context.typed.type_pool.row(parameter_inner) else {
                    continue;
                };
                match param_row.kind {
                    typed_trees::side_table::TypeKind::GenericParam => {
                        let parameter_index = param_row.data_second as usize;
                        if parameter_index < total_parameters
                            && type_args[parameter_index] == 0
                            && !matches!(
                                context.typed.type_pool.kind(actual_type),
                                Some(typed_trees::side_table::TypeKind::GenericParam)
                            )
                        {
                            type_args[parameter_index] = actual_type.raw();
                        }
                    }
                    typed_trees::side_table::TypeKind::Array => {
                        if let Some(actual_row) = context.typed.type_pool.row(actual_type)
                            && actual_row.kind == typed_trees::side_table::TypeKind::Array
                        {
                            if let Some(p_elem) = TypeId::new(param_row.data_first)
                                && let Some(p_elem_row) = context.typed.type_pool.row(p_elem)
                                && p_elem_row.kind
                                    == typed_trees::side_table::TypeKind::GenericParam
                            {
                                let parameter_index = p_elem_row.data_second as usize;
                                if parameter_index < total_parameters
                                    && type_args[parameter_index] == 0
                                {
                                    type_args[parameter_index] = actual_row.data_first;
                                }
                            }
                            if let typed_trees::side_table::FixedArrayExtent::ConstParameter {
                                symbol_slot,
                            } = context.typed.type_pool.array_extent(parameter_inner)
                                && let typed_trees::side_table::FixedArrayExtent::Literal(len) =
                                    context.typed.type_pool.array_extent(actual_type)
                                && let Some(symbol) = SymbolId::new(symbol_slot)
                                && let Some(const_slot) = context.boundary_extent_index(
                                    sig_handle,
                                    symbol,
                                    total_parameters,
                                )
                                && type_args[const_slot] == 0
                                && !const_overrides.iter().any(|&(slot, _)| slot == const_slot)
                            {
                                if let Some(const_ty) = find_interned_const_u64(context.typed, len)
                                {
                                    type_args[const_slot] = const_ty;
                                }
                                const_overrides.push((const_slot, len));
                            }
                        }
                    }
                    typed_trees::side_table::TypeKind::Unit
                    | typed_trees::side_table::TypeKind::Bool
                    | typed_trees::side_table::TypeKind::Never
                    | typed_trees::side_table::TypeKind::Str
                    | typed_trees::side_table::TypeKind::Int
                    | typed_trees::side_table::TypeKind::Float
                    | typed_trees::side_table::TypeKind::UntypedInt
                    | typed_trees::side_table::TypeKind::UntypedFloat
                    | typed_trees::side_table::TypeKind::Data
                    | typed_trees::side_table::TypeKind::Reference
                    | typed_trees::side_table::TypeKind::Slice
                    | typed_trees::side_table::TypeKind::Tuple
                    | typed_trees::side_table::TypeKind::GenericInstance
                    | typed_trees::side_table::TypeKind::Machine
                    | typed_trees::side_table::TypeKind::MathematicalSort
                    | typed_trees::side_table::TypeKind::MathematicalInteger
                    | typed_trees::side_table::TypeKind::PolicyInteger
                    | typed_trees::side_table::TypeKind::ConstInteger
                    | typed_trees::side_table::TypeKind::ClassifiedScalar => {}
                }
            }

            // Fail closed: every generic parameter must be concretely resolved.
            let all_resolved = (0..total_parameters).all(|parameter_index| {
                type_args[parameter_index] != 0
                    || const_overrides.iter().any(|&(ci, _)| ci == parameter_index)
                    || satisfied_erased_const[parameter_index]
            });
            if !all_resolved {
                continue;
            }

            let boundary_id = if let Some(&(_, _, _, _, existing)) = registered_specializations
                .iter()
                .find(|(entry_sig, entry_args, entry_refs, entry_consts, _)| {
                    *entry_sig == sig_handle
                        && *entry_args == type_args
                        && *entry_refs == type_arg_refs
                        && *entry_consts == const_overrides
                }) {
                existing
            } else {
                context.active_const_overrides = const_overrides.clone();
                let prev_type_parameters = context.active_type_parameters.take();
                let prev_arg_refs = std::mem::replace(
                    &mut context.active_spec_type_arg_refs,
                    type_arg_refs.clone(),
                );
                context.boundary_method = Some(sig_handle);
                let lowered = register_boundary_trait_method(
                    context,
                    bootstrap_machine,
                    trait_name,
                    method_name,
                    sig_handle,
                    BoundaryTraitMethodOptions {
                        signatures: Some(signatures),
                        type_args: &type_args,
                        ..BoundaryTraitMethodOptions::default()
                    },
                );
                context.boundary_method = None;
                context.active_spec_type_arg_refs = prev_arg_refs;
                context.active_type_parameters = prev_type_parameters;
                context.active_const_overrides.clear();
                let Some(id) = lowered else {
                    continue;
                };
                let requirement = super::super::BoundaryRequirement {
                    owner,
                    signature: sig_handle,
                };
                let trait_param_count = context
                    .item_for_symbol(owner.raw())
                    .and_then(|item| match context.syntax.items.item(item) {
                        Item::Trait(trait_def) => Some(trait_def.type_parameters.len()),
                        _ => None,
                    })
                    .unwrap_or(0);
                let type_arg_domains: Vec<Vec<u32>> = type_arg_refs
                    .iter()
                    .map(|&arg_ref| {
                        let mut resolved_ref = arg_ref;
                        for _ in 0..16 {
                            if !resolved_ref.is_valid() {
                                break;
                            }
                            let syntax_trees::types::TypeReferenceNode::Named(_) =
                                context.syntax.type_references.type_reference(resolved_ref)
                            else {
                                break;
                            };
                            let Some(alias_sym) = context
                                .resolved
                                .type_symbol(context.dense_index, resolved_ref)
                            else {
                                break;
                            };
                            let Some(item_handle) = context.item_for_symbol(alias_sym.raw()) else {
                                break;
                            };
                            let Item::TypeAlias(alias) = context.syntax.items.item(item_handle)
                            else {
                                break;
                            };
                            if !alias.type_parameters.is_empty() || !alias.expansion.is_valid() {
                                break;
                            }
                            resolved_ref = alias.expansion;
                        }
                        let mut domains = Vec::new();
                        if resolved_ref.is_valid()
                            && let syntax_trees::types::TypeReferenceNode::Constrained {
                                constraints,
                                ..
                            } = context.syntax.type_references.type_reference(resolved_ref)
                        {
                            let count = context
                                .syntax
                                .type_references
                                .constraints(*constraints)
                                .len();
                            for constraint_index in 0..count {
                                if let Some(domain_sym) = context.resolved.constraint_domain(
                                    context.dense_index,
                                    resolved_ref,
                                    constraint_index,
                                ) {
                                    domains.push(domain_sym.raw());
                                }
                            }
                            domains.sort_unstable();
                            domains.dedup();
                        }
                        domains
                    })
                    .collect();
                let service_key = if trait_param_count > 0
                    && type_args.len() >= trait_param_count
                    && type_args[..trait_param_count].iter().all(|&arg| arg != 0)
                {
                    let canonical_args = type_args[..trait_param_count]
                        .iter()
                        .enumerate()
                        .map(|(ordinal, &arg)| {
                            let base = context.canonical_service_arg_from_type_id(arg, 0);
                            if let Some(domains) = type_arg_domains.get(ordinal)
                                && !domains.is_empty()
                            {
                                super::super::context::ServiceArgKey::Qualified(
                                    std::sync::Arc::new(base),
                                    std::sync::Arc::from(domains.as_slice()),
                                )
                            } else {
                                base
                            }
                        })
                        .collect();
                    super::super::context::ServiceKey::Applied(owner, canonical_args)
                } else {
                    super::super::context::ServiceKey::Declaration(owner)
                };
                let service = context.intern_service_key(service_key);
                if !context
                    .build_protocols
                    .iter()
                    .any(|(protocol_id, _)| *protocol_id == id)
                    && let Some(row) = context.boundaries.rows.get_mut(id)
                {
                    row.owning_service = Some(service);
                }
                context
                    .lowered_requirements
                    .push(super::super::LoweredRequirement {
                        constants: Vec::new(),
                        callbacks: Vec::new(),
                        service,
                        requirement: requirement.key(),
                        boundary: id,
                    });
                ensure_callback_inbound_boundaries(
                    context,
                    bootstrap_machine,
                    sig_handle,
                    CallbackDestination::NativeParameter,
                );
                context.specialized_boundary_methods.push(
                    super::super::context::SpecializedBoundaryMethod {
                        requirement,
                        boundary_id: id,
                        type_args: std::sync::Arc::from(type_args.as_slice()),
                        type_arg_refs: std::sync::Arc::from(type_arg_refs.as_slice()),
                        type_arg_domains: type_arg_domains
                            .into_iter()
                            .map(std::sync::Arc::from)
                            .collect(),
                        const_overrides: std::sync::Arc::from(const_overrides.as_slice()),
                    },
                );
                registered_specializations.push((
                    sig_handle,
                    type_args,
                    type_arg_refs,
                    const_overrides,
                    id,
                ));
                id
            };
            context.bind_call_site_boundary(scope, call_slot, boundary_id);
        }
    }
}

pub(super) enum CallbackDestination {
    NativeParameter,
    InstalledField,
}

/// Declare inbound requirements even when no Omega body calls them directly.
/// An installed handler occupies a layout field, not a runtime parameter.
/// Declaring a boundary here does not authorize hardware entry.
pub(super) fn ensure_callback_inbound_boundaries(
    context: &mut SideTableContext<'_>,
    bootstrap_machine: MachineId,
    registrar_signature: syntax_trees::item::StateSignatureHandle,
    destination: CallbackDestination,
) {
    let state_signature = context.syntax.items.state_signature(registrar_signature);
    let direct = matches!(destination, CallbackDestination::NativeParameter);
    if !direct {
        // Each inheriting receiver has its own entry plan. The shared
        // declaration alone cannot identify the installed ABI.
        let parameters = context
            .syntax
            .items
            .type_parameters(state_signature.type_parameters);
        for parameter in parameters {
            let syntax_trees::item::TypeParameterKind::Const { type_reference } = parameter.kind
            else {
                continue;
            };
            let Some(mut requirement) = context.callback_requirement(type_reference) else {
                continue;
            };
            if let Some(receiver) =
                context
                    .resolved
                    .inherited_receiver(type_reference)
                    .or_else(|| {
                        context
                            .resolved
                            .type_symbol(context.dense_index, type_reference)
                            .filter(|&symbol| context.trait_definition(symbol).is_some())
                    })
            {
                requirement.owner = receiver;
            }
            if context
                .lowered_requirements
                .iter()
                .any(|row| row.requirement == requirement.key())
            {
                continue;
            }
            let Some(definition) = context.trait_definition(requirement.owner) else {
                continue;
            };
            let Some(handle) = context.item_for_symbol(requirement.owner.raw()) else {
                continue;
            };
            let name = context
                .syntax
                .items
                .state_signature(requirement.signature)
                .name
                .as_str(context.syntax);
            let Some(boundary) = register_boundary_trait_method(
                context,
                bootstrap_machine,
                definition.name.as_str(context.syntax),
                name,
                requirement.signature,
                BoundaryTraitMethodOptions {
                    owner_trait: Some(BoundaryTraitMethodOwner {
                        handle,
                        has_overloads: false,
                        installed_protocol: None,
                    }),
                    ..Default::default()
                },
            ) else {
                continue;
            };
            let service = context.intern_service_key(
                super::super::context::ServiceKey::Declaration(requirement.owner),
            );
            if let Some(row) = context.boundaries.rows.get_mut(boundary) {
                row.owning_service = Some(service);
            }
            context
                .lowered_requirements
                .push(super::super::LoweredRequirement {
                    constants: Vec::new(),
                    callbacks: Vec::new(),
                    service,
                    requirement: requirement.key(),
                    boundary,
                });
        }
        return;
    }
    if direct && state_signature.native_callback_parameters.is_empty() {
        return;
    }
    let callback_binders: Vec<String> = state_signature
        .native_callback_parameters
        .iter()
        .map(|parameter| parameter.binder.as_str(context.syntax).to_owned())
        .collect();
    let inbound_members: Vec<SymbolId> = context
        .syntax
        .items
        .type_parameters(state_signature.type_parameters)
        .iter()
        .filter_map(|parameter| {
            let binder_name = parameter.name.as_str(context.syntax);
            if direct && !callback_binders.iter().any(|name| name == binder_name) {
                return None;
            }
            match parameter.kind {
                syntax_trees::item::TypeParameterKind::Const { type_reference } => context
                    .resolved
                    .type_symbol(context.dense_index, type_reference),
                syntax_trees::item::TypeParameterKind::Machine {
                    contract: Some(syntax_trees::item::MachineParameterContract::Nominal { .. }),
                } => {
                    let parameter_symbol = context
                        .resolved
                        .parameter_symbol(parameter.name.source_span())?;
                    context
                        .resolved
                        .nominal_contracts
                        .iter()
                        .find(|&&(candidate, _)| candidate == parameter_symbol)
                        .map(|&(_, target)| target)
                }
                _ => None,
            }
        })
        .collect();

    for member_symbol in inbound_members {
        if context.boundary_for_symbol(member_symbol.raw()).is_some() {
            continue;
        }
        let target_info = context
            .syntax
            .root_item_handles()
            .iter()
            .find_map(|&item_handle| {
                let Item::Trait(trait_def) = context.syntax.items.item(item_handle) else {
                    return None;
                };
                if !trait_def.is_boundary {
                    return None;
                }
                let owner_symbol = context
                    .resolved
                    .item_symbol(context.dense_index, item_handle)?;
                let signature_handle = context
                    .syntax
                    .items
                    .state_signatures(trait_def.machines)
                    .iter()
                    .copied()
                    .find(|&candidate| {
                        context.resolved.boundary_member(candidate) == Some(member_symbol)
                    })?;
                let trait_name = trait_def.name.as_str(context.syntax).to_owned();
                let method_name = context
                    .syntax
                    .items
                    .state_signature(signature_handle)
                    .name
                    .as_str(context.syntax)
                    .to_owned();
                Some((owner_symbol, trait_name, signature_handle, method_name))
            });
        let Some((owner_symbol, trait_name, signature_handle, method_name)) = target_info else {
            continue;
        };
        let Some(inbound_boundary) = register_boundary_trait_method(
            context,
            bootstrap_machine,
            &trait_name,
            &method_name,
            signature_handle,
            BoundaryTraitMethodOptions::default(),
        ) else {
            continue;
        };
        context.bind_boundary_member(member_symbol, inbound_boundary);
        let service = context
            .intern_service_key(super::super::context::ServiceKey::Declaration(owner_symbol));
        if let Some(row) = context.boundaries.rows.get_mut(inbound_boundary) {
            row.owning_service = Some(service);
        }
        context
            .lowered_requirements
            .push(super::super::LoweredRequirement {
                constants: Vec::new(),
                callbacks: Vec::new(),
                service,
                requirement: super::super::BoundaryRequirement {
                    owner: owner_symbol,
                    signature: signature_handle,
                }
                .key(),
                boundary: inbound_boundary,
            });
    }
}

pub(super) fn checked_boundary_execution_from_intrinsic(
    intrinsic: symbol_resolved_trees::side_table::SealedBoundaryIntrinsic,
    pinned_field: Option<(
        semantic_vocabulary::StructuralTypeId,
        semantic_vocabulary::StructuralFieldId,
    )>,
) -> Option<terminal_psi::CheckedBoundaryExecution> {
    use language_core::sealed_intrinsics::CoreResidentOperation;
    use symbol_resolved_trees::side_table::SealedBoundaryIntrinsic as Intrinsic;
    use terminal_psi::CheckedBoundaryExecution;

    Some(match intrinsic {
        Intrinsic::ActivationPrepare => CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::Prepare,
        ),
        Intrinsic::ActivationStepFixed => CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::StepFixed,
        ),
        Intrinsic::ActivationStepFixedProgress => CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::StepFixedProgress,
        ),
        Intrinsic::ActivationStepSplit => CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::StepSplit,
        ),
        Intrinsic::ActivationStepSplitProgress => CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::StepSplitProgress,
        ),
        Intrinsic::ActivationPark => CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::Park,
        ),
        Intrinsic::ActivationResume => CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::Resume,
        ),
        Intrinsic::ActivationParkShared => CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::ParkShared,
        ),
        Intrinsic::ActivationParkMutable => CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::ParkMutable,
        ),
        Intrinsic::ActivationOpenLease => CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::OpenLease,
        ),
        Intrinsic::ActivationLeaseGet => CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::LeaseGet,
        ),
        Intrinsic::ActivationLeaseGetMutable => CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable,
        ),
        Intrinsic::ActivationResumeLease => CheckedBoundaryExecution::OwnedActivation(
            language_core::sealed_intrinsics::ActivationOperation::ResumeLease,
        ),
        Intrinsic::CoreResidentInitialize => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::Initialize)
        }
        Intrinsic::CoreResidentInitializePinned => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::InitializePinned)
        }
        Intrinsic::CoreResidentMoveOut => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::MoveOut)
        }
        Intrinsic::CoreResidentDestroyTake => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::DestroyTake)
        }
        Intrinsic::CoreResidentBorrowShared => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::BorrowShared)
        }
        Intrinsic::CoreResidentBorrowMut => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::BorrowMut)
        }
        Intrinsic::CoreResidentBorrowPinnedMut => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::BorrowPinnedMut)
        }
        Intrinsic::CoreResidentPinnedAsRef => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::PinnedAsRef)
        }
        Intrinsic::CoreResidentPinnedFieldMut => {
            let (owner, field) = pinned_field?;
            CheckedBoundaryExecution::CoreResidentPinnedFieldMut { owner, field }
        }
        Intrinsic::CoreResidentStackBackingOpen => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::StackBackingOpen)
        }
        Intrinsic::CoreResidentStackBackingClose => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::StackBackingClose)
        }
        Intrinsic::CoreResidentBorrowSlice => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::BorrowSlice)
        }
        Intrinsic::CoreResidentBorrowSliceMut => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::BorrowSliceMut)
        }
        Intrinsic::CoreResidentAdoptZeroed => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::AdoptZeroed)
        }
        Intrinsic::CoreResidentZeroInitialize => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::ZeroInitialize)
        }
        Intrinsic::CoreResidentRetirePlain => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::RetirePlain)
        }
        Intrinsic::CoreResidentRelocate => {
            CheckedBoundaryExecution::CoreResident(CoreResidentOperation::Relocate)
        }
        Intrinsic::CoreEach(operation) => CheckedBoundaryExecution::CoreEach(operation),
        Intrinsic::LayoutTargetFacts => CheckedBoundaryExecution::LayoutTargetFacts,
        Intrinsic::StaticInterruptInstall => CheckedBoundaryExecution::StaticInterruptInstall,
        Intrinsic::StaticInterruptContext => CheckedBoundaryExecution::StaticInterruptContext,
        Intrinsic::StaticInterruptBeginCompletion => {
            CheckedBoundaryExecution::StaticInterruptBeginCompletion
        }
        Intrinsic::StaticInterruptFinishCompletion => {
            CheckedBoundaryExecution::StaticInterruptFinishCompletion
        }
        Intrinsic::StaticInterruptArrivalFrame => {
            CheckedBoundaryExecution::StaticInterruptArrivalFrame
        }
        Intrinsic::AccessView => CheckedBoundaryExecution::AccessView,
        Intrinsic::AlphaConsoleReadByte => CheckedBoundaryExecution::AlphaConsoleReadByte,
        Intrinsic::AlphaConsoleWriteByte => CheckedBoundaryExecution::AlphaConsoleWriteByte,
        Intrinsic::NumericPrimitive
        | Intrinsic::ActivationTryClaim
        | Intrinsic::ActivationClaimBytes
        | Intrinsic::ActivationClaimRelease
        | Intrinsic::NativeBorrowSharedAt
        | Intrinsic::NativeBorrowMutableAt
        | Intrinsic::NativeBorrowSharedSliceAt
        | Intrinsic::NativeBorrowMutableSliceAt
        | Intrinsic::NativeBorrowUpgrade => return None,
    })
}

// Recursively checks whether a record (or any nested field/variant/array element)
// is linear or owns a cleanup machine, so core resident retirement and zeroed
// adoption fail closed on types requiring explicit disposal.
pub(super) fn record_requires_explicit_disposal(
    context: &SideTableContext<'_>,
    record_id: semantic_vocabulary::StructuralTypeId,
    visiting: &mut Vec<semantic_vocabulary::StructuralTypeId>,
) -> bool {
    if visiting.contains(&record_id) {
        return false;
    }
    let Some(record) = context.records.get(record_id) else {
        return false;
    };
    if record.multiplicity == terminal_psi::StructuralMultiplicity::Linear
        || record.cleanup.is_some()
    {
        return true;
    }
    visiting.push(record_id);
    let needs_disposal = match &record.shape {
        crate::body::StorageShape::Record(fields) => fields.iter().any(|field| {
            matches!(field.value_type, crate::body::ValueType::Record(child, _, _) if record_requires_explicit_disposal(context, child, visiting))
        }),
        crate::body::StorageShape::Sum(cases) => cases.iter().any(|case| {
            case.fields.iter().any(|field| {
                matches!(field.value_type, crate::body::ValueType::Record(child, _, _) if record_requires_explicit_disposal(context, child, visiting))
            })
        }),
        crate::body::StorageShape::FixedArray { element, .. } => {
            record_requires_explicit_disposal(context, *element, visiting)
        }
        _ => false,
    };
    visiting.pop();
    needs_disposal
}
