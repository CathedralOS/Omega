//! Publish sealed activation applications once the selected workers have checked declarations.
use super::context::SideTableContext;
use application_identity::{
    conformance_identity::MachineApplicationCommitment,
    type_identity::{
        compiler_type_atom, compiler_type_identity,
        encoding::{atom, bare, byte_atom, compound},
        erase_schema_regions, rebind_schema_regions, schema_region,
        vocabulary::{ConstraintForm, IndexForm, Label, NameForm, OwnerForm, TypeForm},
    },
};
use language_core::{
    bundled_files::{BundledFile, core_revision},
    sealed_intrinsics::ActivationOperation,
};
use semantic_vocabulary::{BoundaryMachineId, MachineId, StructuralTypeId};
use terminal_psi::{
    BoundaryMachineResult, BoundaryParameterKind, CheckedBoundaryExecution,
    CheckedMachineSpecialization, ClosedReachArgument as Argument, NominalDeclarationIdentity,
    StructuralFieldType, StructuralTypeShape, TerminalActivationStorage as Storage,
    TerminalIdentityTableBuilder, TerminalModule,
};

fn toolchain_name(path: &str) -> String {
    compound(
        NameForm::Nominal,
        [bare(OwnerForm::Toolchain), atom(Label::Path, path)],
    )
}

fn core_owner(revision: &[u8; 32], path: &str) -> String {
    compound(
        NameForm::Nominal,
        [
            byte_atom(OwnerForm::ToolchainSource, revision),
            atom(Label::Path, path),
        ],
    )
}

fn named(name: &str) -> String {
    compound(TypeForm::Named, [atom(Label::Name, name)])
}

fn application(name: &str, arguments: impl IntoIterator<Item = String>) -> String {
    let owner = toolchain_name(name);
    compound(
        TypeForm::Generic,
        std::iter::once(atom(Label::Name, &owner)).chain(arguments),
    )
}

fn stored_type(identity: &str) -> String {
    compiler_type_atom(identity).map_or_else(
        || identity.to_owned(),
        |name| compound(TypeForm::Named, [atom(Label::Name, &name)]),
    )
}

fn storage(context: &SideTableContext<'_>, argument: u32) -> Option<Storage> {
    use syntax_trees::item::{DataMember, Item};
    let symbol = symbol_resolved_trees::side_table::SymbolId::new(
        prepared_source::side_table::decode_spec_symbol(argument)?,
    )?;
    let (owner, ordinal) = context.resolved.variant_owner(symbol)?;
    let syntax = context.syntax;
    let Item::Data(data) = syntax.items.item(context.item_for_symbol(owner.raw())?) else {
        return None;
    };
    if context
        .sources?
        .bundled_core_file(data.name.source_span().source_id)
        != Some(BundledFile::CoreTask)
        || data.name.as_str(syntax) != "ActivationStorage"
    {
        return None;
    }
    let variant = syntax
        .items
        .data_members(data.members)
        .iter()
        .filter_map(|member| match member {
            DataMember::Variant(variant) => Some(variant),
            _ => None,
        })
        .nth(ordinal as usize)?;
    if !syntax.items.data_payload_fields(variant.payload).is_empty() {
        return None;
    }
    match variant.name.as_str(syntax) {
        "Fixed" => Some(Storage::Fixed),
        "Split" => Some(Storage::Split),
        _ => None,
    }
}

fn lease_mode_name(context: &SideTableContext<'_>, argument: u32) -> Option<&'static str> {
    use syntax_trees::item::Item;
    use typed_trees::side_table::{TypeId, TypeKind};
    let ty = TypeId::new(argument)?;
    let row = context.typed.type_pool.row(ty)?;
    if row.kind != TypeKind::Data {
        return None;
    }
    let Item::Data(data) = context
        .syntax
        .items
        .item(context.item_for_symbol(row.data_first)?)
    else {
        return None;
    };
    if context
        .sources?
        .bundled_core_file(data.name.source_span().source_id)
        != Some(BundledFile::CoreReply)
    {
        return None;
    }
    match data.name.as_str(context.syntax) {
        "SharedLease" => Some("SharedLease"),
        "MutableLease" => Some("MutableLease"),
        _ => None,
    }
}

fn canonicalize_structural_identity(
    module: &mut TerminalModule,
    identities: &mut TerminalIdentityTableBuilder,
    id: StructuralTypeId,
) -> Result<String, &'static str> {
    let existing = module
        .structural_type(id)
        .ok_or("missing activation carrier")?
        .identity;
    let raw = identities
        .text(existing)
        .ok_or("missing activation carrier identity")?
        .to_owned();
    if erase_schema_regions(&raw).is_some() {
        return Ok(raw);
    }
    let wrapped = named(&raw);
    let interned = identities.intern(&wrapped);
    if let Some(record) = module
        .types
        .structural_types
        .iter_mut()
        .find(|record| record.id == id)
    {
        record.identity = interned;
    }
    Ok(wrapped)
}

fn identity_from_result(
    module: &mut TerminalModule,
    identities: &mut TerminalIdentityTableBuilder,
    result: &BoundaryMachineResult,
) -> Result<String, &'static str> {
    match result {
        BoundaryMachineResult::Unit => Ok(bare(TypeForm::Unit)),
        BoundaryMachineResult::Scalar(value) => {
            terminal_semantics::calls::owned_activation::scalar_identity(value.scalar_type)
                .ok_or("unsupported activation scalar reply")
        }
        BoundaryMachineResult::Structural(value) => {
            canonicalize_structural_identity(module, identities, value.structural_type)
        }
    }
}

fn identity_from_type_arg(
    context: &SideTableContext<'_>,
    module: &mut TerminalModule,
    identities: &mut TerminalIdentityTableBuilder,
    raw_arg: u32,
) -> Result<String, &'static str> {
    use semantic_vocabulary::ScalarType;
    use typed_trees::side_table::{TypeId, TypeKind};
    let type_id = TypeId::new(raw_arg).ok_or("activation type argument missing TypeId")?;
    let row = context
        .typed
        .type_pool
        .row(type_id)
        .ok_or("activation type argument missing type row")?;
    match row.kind {
        TypeKind::Unit => Ok(bare(TypeForm::Unit)),
        TypeKind::Bool => super::boundary_boolean_identity(&context.typed.type_pool, type_id)
            .ok_or("invalid activation Boolean type argument"),
        TypeKind::Int => {
            let integer = context
                .integer_type(type_id)
                .ok_or("unsupported activation integer type")?;
            terminal_semantics::calls::owned_activation::scalar_identity(ScalarType::Integer(
                integer,
            ))
            .ok_or("missing integer identity")
        }
        TypeKind::Float => match row.data_first {
            32 => Ok(compiler_type_identity("f32")),
            64 => Ok(compiler_type_identity("f64")),
            _ => Err("unsupported activation float type"),
        },
        _ => {
            let record_id = context
                .record_for_type(type_id)
                .or_else(|| {
                    (row.kind == TypeKind::Data)
                        .then(|| context.record_for_symbol(row.data_first))
                        .flatten()
                })
                .ok_or("activation structural type argument not lowered")?;
            canonicalize_structural_identity(module, identities, record_id)
        }
    }
}

fn publication_types(role: &str, reply: &str, region: usize) -> (String, String, String) {
    let carrier = named(&toolchain_name("Publication"));
    let family = "Publication::Issued";
    let source_domain = compound(
        ConstraintForm::DeclaredDomain,
        [
            atom(Label::Name, &toolchain_name(family)),
            named(&toolchain_name(role)),
            reply.to_owned(),
        ],
    );
    let declared = compound(
        TypeForm::Constrained,
        [
            compound(
                TypeForm::Generic,
                [
                    atom(Label::Name, &toolchain_name("Publication")),
                    schema_region(region),
                ],
            ),
            compound(
                ConstraintForm::DeclaredDomain,
                [atom(Label::Name, &source_domain)],
            ),
        ],
    );
    let owner = compound(
        Label::Declaration,
        [
            atom(Label::Path, family),
            compound(Label::Owner, [carrier.clone()]),
        ],
    );
    let issued = compound(
        TypeForm::Generic,
        [
            atom(Label::Name, &core_owner(&core_revision::REPLY, &owner)),
            named(&core_owner(&core_revision::REPLY, role)),
            reply.to_owned(),
        ],
    );
    (carrier, declared, issued)
}

fn lease_publication_types(
    role: &str,
    mode: &str,
    payload: &str,
    reply: &str,
    region: usize,
) -> (String, String, String) {
    let carrier = named(&toolchain_name("Publication"));
    let family = "Publication::Issued";
    let source_role = compound(
        TypeForm::Generic,
        [
            atom(Label::Name, &toolchain_name(role)),
            named(&toolchain_name(mode)),
            payload.to_owned(),
        ],
    );
    let source_domain = compound(
        ConstraintForm::DeclaredDomain,
        [
            atom(Label::Name, &toolchain_name(family)),
            source_role,
            reply.to_owned(),
        ],
    );
    let declared = compound(
        TypeForm::Constrained,
        [
            compound(
                TypeForm::Generic,
                [
                    atom(Label::Name, &toolchain_name("Publication")),
                    schema_region(region),
                ],
            ),
            compound(
                ConstraintForm::DeclaredDomain,
                [atom(Label::Name, &source_domain)],
            ),
        ],
    );
    let owner = compound(
        Label::Declaration,
        [
            atom(Label::Path, family),
            compound(Label::Owner, [carrier.clone()]),
        ],
    );
    let exact_role = compound(
        TypeForm::Generic,
        [
            atom(Label::Name, &core_owner(&core_revision::REPLY, role)),
            named(&core_owner(&core_revision::REPLY, mode)),
            payload.to_owned(),
        ],
    );
    let issued = compound(
        TypeForm::Generic,
        [
            atom(Label::Name, &core_owner(&core_revision::REPLY, &owner)),
            exact_role,
            reply.to_owned(),
        ],
    );
    (carrier, declared, issued)
}

fn stamp_publication(
    context: &SideTableContext<'_>,
    module: &mut TerminalModule,
    identities: &mut TerminalIdentityTableBuilder,
    carrier_id: StructuralTypeId,
    domain_id: semantic_vocabulary::StructuralDomainId,
    base: &str,
    issued: &str,
) -> Result<(), &'static str> {
    let base_id = identities.intern(base);
    let issued_id = identities.intern(issued);
    let record = module
        .types
        .structural_types
        .iter_mut()
        .find(|record| record.id == carrier_id)
        .ok_or("missing publication carrier")?;
    record.identity = base_id;

    // Collect lowered `new_reply_pair` / `new_lease_pair` machines from bundled `core/concurrency/reply.omg`.
    let sources = context
        .sources
        .ok_or("missing source table for reply issuer")?;
    let mut reply_custody_entry: Option<Vec<u8>> = None;
    let mut issuer_machines: Vec<(semantic_vocabulary::MachineId, &str)> = Vec::new();
    for plan in &context.machine_plans {
        let Some(decl) = context.machine_decl(plan.source) else {
            continue;
        };
        let source_id = decl.name.source_span().source_id;
        if sources.bundled_core_file(source_id) != Some(BundledFile::CoreReply) {
            continue;
        }
        // A pair issuer establishes both roles, but only for its closed
        // application. Other instantiations share the declaration name.
        if plan.state_index != 0 {
            continue;
        }
        let kind = decl.name.as_str(context.syntax);
        let matches_domain = match (kind, context.plan_type_args(plan)) {
            ("new_reply_pair", [argument]) => {
                let reply = identity_from_type_arg(context, module, identities, *argument)?;
                publication_types("RequestRole", &reply, 0).2 == issued
                    || publication_types("AnswerRole", &reply, 1).2 == issued
            }
            ("new_lease_pair", [mode, payload, reply]) => {
                let mode = lease_mode_name(context, *mode).ok_or("unknown lease issuer mode")?;
                let payload = identity_from_type_arg(context, module, identities, *payload)?;
                let reply = identity_from_type_arg(context, module, identities, *reply)?;
                lease_publication_types("LeaseRequestRole", mode, &payload, &reply, 0).2 == issued
                    || lease_publication_types("LeaseAnswerRole", mode, &payload, &reply, 1).2
                        == issued
            }
            _ => continue,
        };
        if !matches_domain {
            continue;
        }
        if reply_custody_entry.is_none()
            && let Some(file) = sources.get(source_id)
            && let Ok(entry) = source_admission::source_identity::canonical_source_entry(file)
        {
            reply_custody_entry = Some(entry);
        }
        issuer_machines.push((plan.machine_id, kind));
    }

    let existing_route_callables: Vec<terminal_psi::TerminalIdentityIndex> = module
        .types
        .structural_domains
        .iter()
        .find(|domain| domain.id == domain_id)
        .and_then(|domain| domain.establishment_routes.as_deref())
        .map(|routes| {
            routes
                .iter()
                .filter_map(|route| match route {
                    terminal_psi::StructuralEstablishmentRoute::ExactMachine {
                        machine_identity,
                        ..
                    } => Some(*machine_identity),
                    _ => None,
                })
                .collect()
        })
        .unwrap_or_default();

    let mut issuance_routes = Vec::new();
    if let Some(custody_entry) = reply_custody_entry {
        for &(machine_id, kind) in &issuer_machines {
            let Some(machine) = module.machines.iter_mut().find(|m| m.id == machine_id) else {
                continue;
            };
            let Some(decl) = machine.declaration.as_mut() else {
                continue;
            };
            let owner_str = core_owner(&core_revision::REPLY, kind);
            let entry_str = core_owner(&core_revision::REPLY, &format!("{kind}::entry"));
            let owner_id = identities.intern(&owner_str);
            let entry_id = identities.intern(&entry_str);
            decl.machine = NominalDeclarationIdentity::new(owner_id);
            decl.state = NominalDeclarationIdentity::new(entry_id);
            if !existing_route_callables.is_empty()
                && !existing_route_callables.contains(&decl.callable)
            {
                continue;
            }
            let semantic_str = identities
                .text(decl.semantic_declaration)
                .ok_or("missing reply issuer semantic declaration")?
                .to_owned();
            let callable_str = identities
                .text(decl.callable)
                .ok_or("missing reply issuer callable")?
                .to_owned();
            let applied = compound(
                IndexForm::StaticApplication,
                [
                    atom(IndexForm::ConstName, &owner_str),
                    atom(IndexForm::ConstName, &entry_str),
                    atom(IndexForm::ConstName, &callable_str),
                ],
            );
            let description: schema_reflection::CallableDescription = (
                false,
                [
                    semantic_str.into_bytes(),
                    applied.into_bytes(),
                    custody_entry.clone(),
                ],
            );
            let route = terminal_psi::StructuralEstablishmentRoute::ExactMachine {
                declaration: NominalDeclarationIdentity::new(owner_id),
                machine_identity: decl.callable,
            };
            issuance_routes.push((description, route));
        }
    }
    issuance_routes.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    issuance_routes.dedup_by(|left, right| left.0 == right.0);

    let domain = module
        .types
        .structural_domains
        .iter_mut()
        .find(|domain| domain.id == domain_id)
        .ok_or("missing publication domain")?;
    domain.identity = issued_id;
    domain.subject_identity = base_id;
    if !issuance_routes.is_empty()
        && let Some(plan) = domain.access_policy.as_mut()
    {
        let root = plan.schema.root();
        let mut nodes = plan.schema.nodes().to_vec();
        if let Some(schema_reflection::SchemaNode::Declaration(decl)) = nodes.get_mut(root.index())
        {
            decl.application_identity = Some(base.to_owned());
        }
        plan.schema = schema_reflection::SemanticSchemaGraph::from_nodes(
            nodes,
            root,
            plan.schema.authority().clone(),
            plan.schema.source_revision().to_vec(),
        )
        .map_err(|_| "invalid publication access schema")?;
        plan.issuance = Some(issuance_routes);
    }
    Ok(())
}

fn stamp_record_identity(
    module: &mut TerminalModule,
    identities: &mut TerminalIdentityTableBuilder,
    id: StructuralTypeId,
    identity: &str,
) -> Result<(), &'static str> {
    let interned = identities.intern(identity);
    let record = module
        .types
        .structural_types
        .iter_mut()
        .find(|record| record.id == id)
        .ok_or("missing activation carrier")?;
    record.identity = interned;
    Ok(())
}

fn sum_field_structural_type(
    module: &TerminalModule,
    identities: &TerminalIdentityTableBuilder,
    sum_id: StructuralTypeId,
    field_name: &str,
) -> Result<StructuralTypeId, &'static str> {
    let sum_type = module
        .structural_type(sum_id)
        .ok_or("missing activation result")?;
    let StructuralTypeShape::Sum { cases } = &sum_type.shape else {
        return Err("activation result needs cases");
    };
    let field = cases
        .iter()
        .flat_map(|case| &case.fields)
        .find(|field| identities.text(field.declaration_identity) == Some(field_name))
        .ok_or("activation result lacks expected field")?;
    let StructuralFieldType::Structural(field_type) = field.field_type else {
        return Err("activation field must be structural");
    };
    Ok(field_type)
}

fn set_boundary_specialization(
    module: &mut TerminalModule,
    identities: &mut TerminalIdentityTableBuilder,
    boundary_id: BoundaryMachineId,
    name: &str,
    commitment: [u8; 32],
    operands: Vec<Argument>,
    parameters: Vec<String>,
    result_name: String,
) -> Result<(), &'static str> {
    let mut nominal = |path: &str| {
        NominalDeclarationIdentity::new(
            identities.intern(&core_owner(&core_revision::ACTIVATION, path)),
        )
    };
    let template = nominal(name);
    let template_entry = nominal(&format!("{name}::entry"));
    let param_ids: Vec<_> = parameters
        .iter()
        .map(|parameter| identities.intern(parameter))
        .collect();
    let result_id = identities.intern(&result_name);
    let checked = module
        .interfaces
        .boundary_machines
        .iter_mut()
        .find(|boundary| boundary.id == boundary_id)
        .and_then(|boundary| boundary.declaration.as_mut())
        .ok_or("missing activation declaration")?;
    let specialization = CheckedMachineSpecialization {
        capture: None,
        template,
        template_entry,
        template_callable: checked.source.callable,
        template_semantic_declaration: checked.source.semantic_declaration,
        commitment,
    };
    checked.method_arguments = operands;
    checked.source.specialization = Some(specialization);
    checked.source.parameter_types = param_ids;
    checked.source.result_type = result_id;
    Ok(())
}

struct WorkerSignature {
    machine: MachineId,
    argument_carrier: String,
    output_carrier: String,
    declared_argument: String,
    declared_output: String,
    entry: String,
    semantic_declaration: terminal_psi::TerminalIdentityIndex,
    contract: [u8; 32],
}

fn extract_worker(
    context: &SideTableContext<'_>,
    module: &mut TerminalModule,
    identities: &mut TerminalIdentityTableBuilder,
    worker_arg: u32,
    arguments: &[u32],
) -> Result<WorkerSignature, &'static str> {
    let worker_id = context
        .callback_machine(worker_arg, arguments)
        .ok_or("activation needs a selected worker")?;
    let (
        input_idx,
        result_idx,
        machine_id_idx,
        state_id_idx,
        callable_idx,
        semantic_declaration,
        contract,
    ) = {
        let worker = module
            .machine(worker_id)
            .and_then(|machine| machine.declaration.as_ref())
            .ok_or("activation needs a selected worker")?;
        let [input] = worker.parameter_types.as_slice() else {
            return Err("activation worker needs one argument");
        };
        (
            *input,
            worker.result_type,
            worker.machine.identity(),
            worker.state.identity(),
            worker.callable,
            worker.semantic_declaration,
            worker.contract,
        )
    };
    let canonicalize_worker_type =
        |identities: &mut TerminalIdentityTableBuilder,
         idx: terminal_psi::TerminalIdentityIndex|
         -> Result<(terminal_psi::TerminalIdentityIndex, String, String), &'static str> {
            let raw = identities
                .text(idx)
                .ok_or("missing activation identity")?
                .to_owned();
            if let Some((carrier, _)) = erase_schema_regions(&raw) {
                return Ok((idx, raw, carrier));
            }
            let wrapped = named(&raw);
            let new_idx = identities.intern(&wrapped);
            Ok((new_idx, wrapped.clone(), wrapped))
        };
    let (new_input_idx, declared_argument, argument_carrier) =
        canonicalize_worker_type(identities, input_idx)?;
    let (new_result_idx, declared_output, output_carrier) =
        canonicalize_worker_type(identities, result_idx)?;
    if (new_input_idx != input_idx || new_result_idx != result_idx)
        && let Some(decl) = module
            .machines
            .iter_mut()
            .find(|machine| machine.id == worker_id)
            .and_then(|machine| machine.declaration.as_mut())
    {
        if let Some(slot) = decl.parameter_types.first_mut() {
            *slot = new_input_idx;
        }
        decl.result_type = new_result_idx;
    }
    let text = |index| identities.text(index).ok_or("missing activation identity");
    let entry = compound(
        IndexForm::StaticApplication,
        [
            atom(IndexForm::ConstName, text(machine_id_idx)?),
            atom(IndexForm::ConstName, text(state_id_idx)?),
            atom(IndexForm::ConstName, text(callable_idx)?),
        ],
    );
    Ok(WorkerSignature {
        machine: worker_id,
        argument_carrier,
        output_carrier,
        declared_argument,
        declared_output,
        entry,
        semantic_declaration,
        contract,
    })
}

fn rebind_worker(
    worker: &WorkerSignature,
    first_region: u32,
) -> Result<(String, String), &'static str> {
    let (arg_rebound, arg_regions) = rebind_schema_regions(&worker.declared_argument, first_region)
        .ok_or("malformed activation worker argument regions")?;
    let first_out = first_region
        .checked_add(arg_regions)
        .ok_or("activation worker has too many regions")?;
    let (out_rebound, _) = rebind_schema_regions(&worker.declared_output, first_out)
        .ok_or("malformed activation worker result regions")?;
    Ok((arg_rebound, out_rebound))
}

pub(super) fn publish(
    context: &SideTableContext<'_>,
    module: &mut TerminalModule,
) -> Result<Vec<(BoundaryMachineId, MachineId)>, &'static str> {
    let mut steps = Vec::new();
    if context.activation_applications.is_empty() {
        return Ok(steps);
    }
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    for (boundary_id, arguments) in &context.activation_applications {
        let boundary = module
            .boundary_machine(*boundary_id)
            .ok_or("missing activation boundary")?
            .clone();
        let checked = boundary
            .declaration
            .as_ref()
            .ok_or("missing activation declaration")?;
        let CheckedBoundaryExecution::OwnedActivation(operation) = checked.execution else {
            return Err("activation boundary changed execution");
        };
        let template_callable = identities
            .text(checked.source.callable)
            .ok_or("missing activation callable identity")?
            .to_owned();

        match operation {
            ActivationOperation::Prepare
            | ActivationOperation::StepFixed
            | ActivationOperation::StepFixedProgress
            | ActivationOperation::StepSplit
            | ActivationOperation::StepSplitProgress => {
                let (name, plan) = match (operation, arguments.as_slice()) {
                    (ActivationOperation::Prepare, [_, _, _, storage_argument]) => (
                        "prepare",
                        storage(context, *storage_argument)
                            .ok_or("activation needs a closed storage plan")?,
                    ),
                    (ActivationOperation::StepFixed, [_, _, _]) => ("step_fixed", Storage::Fixed),
                    (ActivationOperation::StepFixedProgress, [_, _, _]) => {
                        ("step_fixed_progress", Storage::Fixed)
                    }
                    (ActivationOperation::StepSplit, [_, _, _]) => ("step_split", Storage::Split),
                    (ActivationOperation::StepSplitProgress, [_, _, _]) => {
                        ("step_split_progress", Storage::Split)
                    }
                    _ => return Err("unexpected activation operands"),
                };
                let worker =
                    extract_worker(context, module, &mut identities, arguments[2], arguments)?;
                let is_split = matches!(
                    operation,
                    ActivationOperation::StepSplit | ActivationOperation::StepSplitProgress
                );
                let first_region = if is_split { 2 } else { 1 };
                let (arg_rebound, out_rebound) = rebind_worker(&worker, first_region)?;
                let value = plan.canonical_value().ok_or("missing activation plan")?;
                let index = value
                    .index_identity()
                    .ok_or("missing activation storage identity")?;
                let mut commitment = MachineApplicationCommitment::new(&template_callable)?;
                commitment.type_argument(&worker.argument_carrier)?;
                commitment.type_argument(&worker.output_carrier)?;
                commitment.machine_argument(
                    identities
                        .text(worker.semantic_declaration)
                        .ok_or("missing worker declaration")?,
                )?;
                let argument_carrier_id = identities.intern(&worker.argument_carrier);
                let output_carrier_id = identities.intern(&worker.output_carrier);
                let mut operands = vec![
                    Argument::Type(argument_carrier_id),
                    Argument::Type(output_carrier_id),
                    Argument::Machine {
                        identity: worker.semantic_declaration,
                        contract_commitment: worker.contract,
                    },
                ];
                let preparing = operation == ActivationOperation::Prepare;
                if !preparing {
                    steps.push((*boundary_id, worker.machine));
                }
                if preparing {
                    commitment.const_argument(&value)?;
                    operands.push(Argument::Const(
                        identities.intern(
                            &value
                                .application_identity()
                                .ok_or("missing activation application")?,
                        ),
                    ));
                }
                let owner_type = |family| {
                    application(
                        family,
                        [
                            schema_region(0),
                            arg_rebound.clone(),
                            out_rebound.clone(),
                            worker.entry.clone(),
                            index.clone(),
                        ],
                    )
                };
                let owner_carrier = |family| {
                    application(
                        family,
                        [
                            worker.argument_carrier.clone(),
                            worker.output_carrier.clone(),
                            worker.entry.clone(),
                            index.clone(),
                        ],
                    )
                };
                let BoundaryMachineResult::Structural(result) = &boundary.result else {
                    return Err("activation must return a sum");
                };
                let result_id = result.structural_type;
                if preparing {
                    let owner_id = sum_field_structural_type(
                        module,
                        &identities,
                        result_id,
                        "toolchain::ActivationPreparation::Ready::owner",
                    )?;
                    let ready_carrier = owner_carrier("ReadyActivation");
                    let result_carrier = application(
                        "ActivationPreparation",
                        [worker.argument_carrier.clone(), ready_carrier.clone()],
                    );
                    let result_name = application(
                        "ActivationPreparation",
                        [
                            schema_region(0),
                            arg_rebound.clone(),
                            owner_type("ReadyActivation"),
                        ],
                    );
                    let parameters = vec![
                        arg_rebound,
                        compound(
                            TypeForm::MutableReference,
                            [
                                compound(TypeForm::Slice, [compiler_type_identity("u8")]),
                                schema_region(0),
                            ],
                        ),
                    ];
                    stamp_record_identity(module, &mut identities, owner_id, &ready_carrier)?;
                    stamp_record_identity(module, &mut identities, result_id, &result_carrier)?;
                    set_boundary_specialization(
                        module,
                        &mut identities,
                        *boundary_id,
                        name,
                        commitment.finish(),
                        operands,
                        parameters,
                        result_name,
                    )?;
                } else if is_split {
                    let ready_param_id = boundary
                        .structural_parameters
                        .first()
                        .ok_or("split step missing ready owner")?
                        .structural_type;
                    let parked_id = sum_field_structural_type(
                        module,
                        &identities,
                        result_id,
                        "toolchain::SplitActivationStep::Parked::owner",
                    )?;
                    let ready_carrier = owner_carrier("ReadyActivation");
                    let parked_carrier = owner_carrier("SuspendedActivation");
                    let result_carrier = application(
                        "SplitActivationStep",
                        [
                            worker.output_carrier.clone(),
                            ready_carrier.clone(),
                            parked_carrier.clone(),
                        ],
                    );
                    let result_name = application(
                        "SplitActivationStep",
                        [
                            schema_region(0),
                            out_rebound.clone(),
                            owner_type("ReadyActivation"),
                            owner_type("SuspendedActivation"),
                        ],
                    );
                    let parameters = vec![
                        owner_type("ReadyActivation"),
                        compound(
                            TypeForm::MutableReference,
                            [
                                compound(TypeForm::Slice, [compiler_type_identity("u8")]),
                                schema_region(1),
                            ],
                        ),
                    ];
                    stamp_record_identity(module, &mut identities, ready_param_id, &ready_carrier)?;
                    stamp_record_identity(module, &mut identities, parked_id, &parked_carrier)?;
                    stamp_record_identity(module, &mut identities, result_id, &result_carrier)?;
                    set_boundary_specialization(
                        module,
                        &mut identities,
                        *boundary_id,
                        name,
                        commitment.finish(),
                        operands,
                        parameters,
                        result_name,
                    )?;
                } else {
                    let ready_param_id = boundary
                        .structural_parameters
                        .first()
                        .ok_or("fixed step missing ready owner")?
                        .structural_type;
                    let parked_id = sum_field_structural_type(
                        module,
                        &identities,
                        result_id,
                        "toolchain::ActivationStep::Parked::owner",
                    )?;
                    let ready_carrier = owner_carrier("ReadyActivation");
                    let parked_carrier = owner_carrier("SuspendedActivation");
                    let result_carrier = application(
                        "ActivationStep",
                        [worker.output_carrier.clone(), parked_carrier.clone()],
                    );
                    let result_name = application(
                        "ActivationStep",
                        [
                            schema_region(0),
                            out_rebound.clone(),
                            owner_type("SuspendedActivation"),
                        ],
                    );
                    let parameters = vec![owner_type("ReadyActivation")];
                    stamp_record_identity(module, &mut identities, ready_param_id, &ready_carrier)?;
                    stamp_record_identity(module, &mut identities, parked_id, &parked_carrier)?;
                    stamp_record_identity(module, &mut identities, result_id, &result_carrier)?;
                    set_boundary_specialization(
                        module,
                        &mut identities,
                        *boundary_id,
                        name,
                        commitment.finish(),
                        operands,
                        parameters,
                        result_name,
                    )?;
                }
            }
            ActivationOperation::Park => {
                let request_param = boundary
                    .structural_parameters
                    .first()
                    .ok_or("park missing request parameter")?;
                let request_carrier_id = request_param.structural_type;
                let request_domain_id = *request_param
                    .qualifications
                    .first()
                    .ok_or("park request missing issued domain")?;
                let result = boundary.result.clone();
                let reply = identity_from_result(module, &mut identities, &result)?;
                let mut commitment = MachineApplicationCommitment::new(&template_callable)?;
                commitment.type_argument(&reply)?;
                let reply_id = identities.intern(&reply);
                let (base, declared, issued) = publication_types("RequestRole", &reply, 0);
                stamp_publication(
                    context,
                    module,
                    &mut identities,
                    request_carrier_id,
                    request_domain_id,
                    &base,
                    &issued,
                )?;
                set_boundary_specialization(
                    module,
                    &mut identities,
                    *boundary_id,
                    "park",
                    commitment.finish(),
                    vec![Argument::Type(reply_id)],
                    vec![declared],
                    reply,
                )?;
            }
            ActivationOperation::Resume => {
                let [_, _, _, worker_arg, storage_arg] = arguments.as_slice() else {
                    return Err("resume expects five type arguments");
                };
                let plan =
                    storage(context, *storage_arg).ok_or("resume needs a closed storage plan")?;
                let worker =
                    extract_worker(context, module, &mut identities, *worker_arg, arguments)?;
                let (arg_rebound, out_rebound) = rebind_worker(&worker, 2)?;
                let value = plan.canonical_value().ok_or("missing resume plan")?;
                let index = value
                    .index_identity()
                    .ok_or("missing resume storage identity")?;
                let suspended_param_id = boundary
                    .structural_parameters
                    .first()
                    .ok_or("resume missing suspended owner")?
                    .structural_type;
                let permit_param = boundary
                    .structural_parameters
                    .get(1)
                    .ok_or("resume missing permit")?;
                let permit_carrier_id = permit_param.structural_type;
                let permit_domain_id = *permit_param
                    .qualifications
                    .first()
                    .ok_or("resume permit missing issued domain")?;
                let BoundaryMachineResult::Structural(result) = &boundary.result else {
                    return Err("resume must return a sum");
                };
                let result_id = result.structural_type;
                let ready_id = sum_field_structural_type(
                    module,
                    &identities,
                    result_id,
                    "toolchain::ResumeAttempt::Ready::owner",
                )?;
                let reply = match (
                    boundary.parameter_order.as_slice(),
                    boundary.scalar_parameters.as_slice(),
                    boundary.structural_parameters.as_slice(),
                ) {
                    (
                        [
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Scalar,
                        ],
                        [scalar],
                        _,
                    ) => terminal_semantics::calls::owned_activation::scalar_identity(*scalar)
                        .ok_or("resume unsupported scalar reply")?,
                    (
                        [
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Structural,
                        ],
                        [],
                        [_, _, reply_param],
                    ) => {
                        let reply_carrier = reply_param.structural_type;
                        canonicalize_structural_identity(module, &mut identities, reply_carrier)?
                    }
                    _ => return Err("resume has unexpected parameter layout"),
                };
                let mut commitment = MachineApplicationCommitment::new(&template_callable)?;
                commitment.type_argument(&worker.argument_carrier)?;
                commitment.type_argument(&worker.output_carrier)?;
                commitment.type_argument(&reply)?;
                commitment.machine_argument(
                    identities
                        .text(worker.semantic_declaration)
                        .ok_or("missing worker declaration")?,
                )?;
                commitment.const_argument(&value)?;
                let operands = vec![
                    Argument::Type(identities.intern(&worker.argument_carrier)),
                    Argument::Type(identities.intern(&worker.output_carrier)),
                    Argument::Type(identities.intern(&reply)),
                    Argument::Machine {
                        identity: worker.semantic_declaration,
                        contract_commitment: worker.contract,
                    },
                    Argument::Const(
                        identities.intern(
                            &value
                                .application_identity()
                                .ok_or("missing resume application")?,
                        ),
                    ),
                ];
                let (base, declared_permit, issued) = publication_types("AnswerRole", &reply, 1);
                stamp_publication(
                    context,
                    module,
                    &mut identities,
                    permit_carrier_id,
                    permit_domain_id,
                    &base,
                    &issued,
                )?;
                let owner_type = |family| {
                    application(
                        family,
                        [
                            schema_region(0),
                            arg_rebound.clone(),
                            out_rebound.clone(),
                            worker.entry.clone(),
                            index.clone(),
                        ],
                    )
                };
                let owner_carrier = |family| {
                    application(
                        family,
                        [
                            worker.argument_carrier.clone(),
                            worker.output_carrier.clone(),
                            worker.entry.clone(),
                            index.clone(),
                        ],
                    )
                };
                let ready_carrier = owner_carrier("ReadyActivation");
                let parked_carrier = owner_carrier("SuspendedActivation");
                let result_carrier = application(
                    "ResumeAttempt",
                    [
                        stored_type(&reply),
                        ready_carrier.clone(),
                        parked_carrier.clone(),
                    ],
                );
                let result_name = application(
                    "ResumeAttempt",
                    [
                        schema_region(1),
                        reply.clone(),
                        owner_type("ReadyActivation"),
                        owner_type("SuspendedActivation"),
                    ],
                );
                let parameters = vec![owner_type("SuspendedActivation"), declared_permit, reply];
                stamp_record_identity(module, &mut identities, ready_id, &ready_carrier)?;
                stamp_record_identity(
                    module,
                    &mut identities,
                    suspended_param_id,
                    &parked_carrier,
                )?;
                stamp_record_identity(module, &mut identities, result_id, &result_carrier)?;
                set_boundary_specialization(
                    module,
                    &mut identities,
                    *boundary_id,
                    "resume",
                    commitment.finish(),
                    operands,
                    parameters,
                    result_name,
                )?;
            }
            ActivationOperation::ParkShared | ActivationOperation::ParkMutable => {
                let is_mutable = operation == ActivationOperation::ParkMutable;
                let (name, mode_name, ref_form) = if is_mutable {
                    ("park_mutable", "MutableLease", TypeForm::MutableReference)
                } else {
                    ("park_shared", "SharedLease", TypeForm::Reference)
                };
                let [request_param, payload_param] = boundary.structural_parameters.as_slice()
                else {
                    return Err("lease park needs request and payload");
                };
                let request_carrier_id = request_param.structural_type;
                let request_domain_id = *request_param
                    .qualifications
                    .first()
                    .ok_or("lease park request missing issued domain")?;
                let payload_carrier_id = payload_param.structural_type;
                let result = boundary.result.clone();
                let payload =
                    canonicalize_structural_identity(module, &mut identities, payload_carrier_id)?;
                let reply = identity_from_result(module, &mut identities, &result)?;
                let mut commitment = MachineApplicationCommitment::new(&template_callable)?;
                commitment.type_argument(&payload)?;
                commitment.type_argument(&reply)?;
                let payload_id = identities.intern(&payload);
                let reply_id = identities.intern(&reply);
                let (base, declared_request, issued) =
                    lease_publication_types("LeaseRequestRole", mode_name, &payload, &reply, 0);
                stamp_publication(
                    context,
                    module,
                    &mut identities,
                    request_carrier_id,
                    request_domain_id,
                    &base,
                    &issued,
                )?;
                let payload_ref = compound(ref_form, [payload, schema_region(1)]);
                set_boundary_specialization(
                    module,
                    &mut identities,
                    *boundary_id,
                    name,
                    commitment.finish(),
                    vec![Argument::Type(payload_id), Argument::Type(reply_id)],
                    vec![declared_request, payload_ref],
                    reply,
                )?;
            }
            ActivationOperation::OpenLease => {
                let [
                    _,
                    _,
                    mode_arg,
                    payload_arg,
                    reply_arg,
                    worker_arg,
                    storage_arg,
                ] = arguments.as_slice()
                else {
                    return Err("open_lease expects seven type arguments");
                };
                let mode_name = lease_mode_name(context, *mode_arg)
                    .ok_or("open_lease mode must be SharedLease or MutableLease")?;
                let mode_identity = named(&toolchain_name(mode_name));
                let plan = storage(context, *storage_arg)
                    .ok_or("open_lease needs a closed storage plan")?;
                let worker =
                    extract_worker(context, module, &mut identities, *worker_arg, arguments)?;
                let (arg_rebound, out_rebound) = rebind_worker(&worker, 2)?;
                let value = plan.canonical_value().ok_or("missing open_lease plan")?;
                let index = value
                    .index_identity()
                    .ok_or("missing open_lease storage identity")?;
                let [suspended_param, permit_param] = boundary.structural_parameters.as_slice()
                else {
                    return Err("open_lease needs suspended owner and permit");
                };
                let suspended_param_id = suspended_param.structural_type;
                let permit_carrier_id = permit_param.structural_type;
                let permit_domain_id = *permit_param
                    .qualifications
                    .first()
                    .ok_or("open_lease permit missing issued domain")?;
                let BoundaryMachineResult::Structural(result) = &boundary.result else {
                    return Err("open_lease must return a sum");
                };
                let result_id = result.structural_type;
                let lease_id = sum_field_structural_type(
                    module,
                    &identities,
                    result_id,
                    "toolchain::LeaseAttempt::Leased::lease",
                )?;
                let payload =
                    identity_from_type_arg(context, module, &mut identities, *payload_arg)?;
                let reply = identity_from_type_arg(context, module, &mut identities, *reply_arg)?;
                let mut commitment = MachineApplicationCommitment::new(&template_callable)?;
                commitment.type_argument(&worker.argument_carrier)?;
                commitment.type_argument(&worker.output_carrier)?;
                commitment.type_argument(&mode_identity)?;
                commitment.type_argument(&payload)?;
                commitment.type_argument(&reply)?;
                commitment.machine_argument(
                    identities
                        .text(worker.semantic_declaration)
                        .ok_or("missing worker declaration")?,
                )?;
                commitment.const_argument(&value)?;
                let operands = vec![
                    Argument::Type(identities.intern(&worker.argument_carrier)),
                    Argument::Type(identities.intern(&worker.output_carrier)),
                    Argument::Type(identities.intern(&mode_identity)),
                    Argument::Type(identities.intern(&payload)),
                    Argument::Type(identities.intern(&reply)),
                    Argument::Machine {
                        identity: worker.semantic_declaration,
                        contract_commitment: worker.contract,
                    },
                    Argument::Const(
                        identities.intern(
                            &value
                                .application_identity()
                                .ok_or("missing open_lease application")?,
                        ),
                    ),
                ];
                let (base, declared_permit, issued) =
                    lease_publication_types("LeaseAnswerRole", mode_name, &payload, &reply, 1);
                stamp_publication(
                    context,
                    module,
                    &mut identities,
                    permit_carrier_id,
                    permit_domain_id,
                    &base,
                    &issued,
                )?;
                let parked_carrier = application(
                    "SuspendedActivation",
                    [
                        worker.argument_carrier.clone(),
                        worker.output_carrier.clone(),
                        worker.entry.clone(),
                        index.clone(),
                    ],
                );
                let lease_carrier = application(
                    "SuspensionLease",
                    [
                        worker.argument_carrier.clone(),
                        worker.output_carrier.clone(),
                        mode_identity.clone(),
                        stored_type(&payload),
                        stored_type(&reply),
                        worker.entry.clone(),
                        index.clone(),
                    ],
                );
                let parked_name = application(
                    "SuspendedActivation",
                    [
                        schema_region(0),
                        arg_rebound.clone(),
                        out_rebound.clone(),
                        worker.entry.clone(),
                        index.clone(),
                    ],
                );
                let lease_name = application(
                    "SuspensionLease",
                    [
                        schema_region(0),
                        schema_region(1),
                        arg_rebound,
                        out_rebound,
                        mode_identity.clone(),
                        payload.clone(),
                        reply.clone(),
                        worker.entry,
                        index,
                    ],
                );
                let result_name = application(
                    "LeaseAttempt",
                    [
                        schema_region(1),
                        mode_identity,
                        payload,
                        reply,
                        lease_name,
                        parked_name.clone(),
                    ],
                );
                stamp_record_identity(
                    module,
                    &mut identities,
                    suspended_param_id,
                    &parked_carrier,
                )?;
                stamp_record_identity(module, &mut identities, lease_id, &lease_carrier)?;
                set_boundary_specialization(
                    module,
                    &mut identities,
                    *boundary_id,
                    "open_lease",
                    commitment.finish(),
                    operands,
                    vec![parked_name, declared_permit],
                    result_name,
                )?;
            }
            ActivationOperation::LeaseGet | ActivationOperation::LeaseGetMutable => {
                let is_mutable = operation == ActivationOperation::LeaseGetMutable;
                let (
                    name,
                    mode_name,
                    mode_arg_present,
                    payload_arg,
                    reply_arg,
                    worker_arg,
                    storage_arg,
                ) = if is_mutable {
                    let [_, _, payload_arg, reply_arg, worker_arg, storage_arg] =
                        arguments.as_slice()
                    else {
                        return Err("lease_get_mutable expects six type arguments");
                    };
                    (
                        "lease_get_mutable",
                        "MutableLease",
                        false,
                        *payload_arg,
                        *reply_arg,
                        *worker_arg,
                        *storage_arg,
                    )
                } else {
                    let [
                        _,
                        _,
                        mode_arg,
                        payload_arg,
                        reply_arg,
                        worker_arg,
                        storage_arg,
                    ] = arguments.as_slice()
                    else {
                        return Err("lease_get expects seven type arguments");
                    };
                    let mode_name = lease_mode_name(context, *mode_arg)
                        .ok_or("lease_get mode must be SharedLease or MutableLease")?;
                    (
                        "lease_get",
                        mode_name,
                        true,
                        *payload_arg,
                        *reply_arg,
                        *worker_arg,
                        *storage_arg,
                    )
                };
                let mode_identity = named(&toolchain_name(mode_name));
                let plan =
                    storage(context, storage_arg).ok_or("lease_get needs a closed storage plan")?;
                let worker =
                    extract_worker(context, module, &mut identities, worker_arg, arguments)?;
                let value = plan.canonical_value().ok_or("missing lease_get plan")?;
                let index = value
                    .index_identity()
                    .ok_or("missing lease_get storage identity")?;
                let lease_param_id = boundary
                    .structural_parameters
                    .first()
                    .ok_or("lease_get missing lease parameter")?
                    .structural_type;
                let BoundaryMachineResult::Structural(result) = &boundary.result else {
                    return Err("lease_get must return a reference");
                };
                let referent_id = match module
                    .structural_type(result.structural_type)
                    .ok_or("lease_get result type absent")?
                    .shape
                {
                    StructuralTypeShape::Reference { referent, .. } => referent,
                    _ => return Err("lease_get must return a reference"),
                };
                let payload =
                    canonicalize_structural_identity(module, &mut identities, referent_id)?;
                let _ = payload_arg;
                let reply = identity_from_type_arg(context, module, &mut identities, reply_arg)?;
                let mut commitment = MachineApplicationCommitment::new(&template_callable)?;
                commitment.type_argument(&worker.argument_carrier)?;
                commitment.type_argument(&worker.output_carrier)?;
                if mode_arg_present {
                    commitment.type_argument(&mode_identity)?;
                }
                commitment.type_argument(&payload)?;
                commitment.type_argument(&reply)?;
                commitment.machine_argument(
                    identities
                        .text(worker.semantic_declaration)
                        .ok_or("missing worker declaration")?,
                )?;
                commitment.const_argument(&value)?;
                let mut operands = vec![
                    Argument::Type(identities.intern(&worker.argument_carrier)),
                    Argument::Type(identities.intern(&worker.output_carrier)),
                ];
                if mode_arg_present {
                    operands.push(Argument::Type(identities.intern(&mode_identity)));
                }
                operands.extend([
                    Argument::Type(identities.intern(&payload)),
                    Argument::Type(identities.intern(&reply)),
                    Argument::Machine {
                        identity: worker.semantic_declaration,
                        contract_commitment: worker.contract,
                    },
                    Argument::Const(
                        identities.intern(
                            &value
                                .application_identity()
                                .ok_or("missing lease_get application")?,
                        ),
                    ),
                ]);
                let lease_carrier = application(
                    "SuspensionLease",
                    [
                        worker.argument_carrier.clone(),
                        worker.output_carrier.clone(),
                        mode_identity,
                        stored_type(&payload),
                        stored_type(&reply),
                        worker.entry,
                        index,
                    ],
                );
                stamp_record_identity(module, &mut identities, lease_param_id, &lease_carrier)?;
                let ref_form = if is_mutable {
                    TypeForm::MutableReference
                } else {
                    TypeForm::Reference
                };
                let result_name = compound(ref_form, [payload, schema_region(0)]);
                let lease_ref = compound(ref_form, [lease_carrier, schema_region(0)]);
                set_boundary_specialization(
                    module,
                    &mut identities,
                    *boundary_id,
                    name,
                    commitment.finish(),
                    operands,
                    vec![lease_ref],
                    result_name,
                )?;
            }
            ActivationOperation::ResumeLease => {
                let [
                    _,
                    _,
                    mode_arg,
                    payload_arg,
                    reply_arg,
                    worker_arg,
                    storage_arg,
                ] = arguments.as_slice()
                else {
                    return Err("resume_lease expects seven type arguments");
                };
                let mode_name = lease_mode_name(context, *mode_arg)
                    .ok_or("resume_lease mode must be SharedLease or MutableLease")?;
                let mode_identity = named(&toolchain_name(mode_name));
                let plan = storage(context, *storage_arg)
                    .ok_or("resume_lease needs a closed storage plan")?;
                let worker =
                    extract_worker(context, module, &mut identities, *worker_arg, arguments)?;
                let value = plan.canonical_value().ok_or("missing resume_lease plan")?;
                let index = value
                    .index_identity()
                    .ok_or("missing resume_lease storage identity")?;
                let lease_param_id = boundary
                    .structural_parameters
                    .first()
                    .ok_or("resume_lease missing lease parameter")?
                    .structural_type;
                let BoundaryMachineResult::Structural(result) = &boundary.result else {
                    return Err("resume_lease must return ReadyActivation");
                };
                let ready_id = result.structural_type;
                let reply_kind = match (
                    boundary.parameter_order.as_slice(),
                    boundary.scalar_parameters.as_slice(),
                    boundary.structural_parameters.as_slice(),
                ) {
                    (
                        [
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Scalar,
                        ],
                        [scalar],
                        [_],
                    ) => Ok(Some(Err(*scalar))),
                    (
                        [
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Structural,
                        ],
                        [],
                        [_, reply_param],
                    ) => Ok(Some(Ok(reply_param.structural_type))),
                    _ => Ok(None),
                }?;
                let payload =
                    identity_from_type_arg(context, module, &mut identities, *payload_arg)?;
                let reply = match reply_kind {
                    Some(Err(scalar)) => {
                        terminal_semantics::calls::owned_activation::scalar_identity(scalar)
                            .ok_or("resume_lease unsupported scalar reply")?
                    }
                    Some(Ok(reply_carrier)) => {
                        canonicalize_structural_identity(module, &mut identities, reply_carrier)?
                    }
                    None => identity_from_type_arg(context, module, &mut identities, *reply_arg)?,
                };
                let mut commitment = MachineApplicationCommitment::new(&template_callable)?;
                commitment.type_argument(&worker.argument_carrier)?;
                commitment.type_argument(&worker.output_carrier)?;
                commitment.type_argument(&mode_identity)?;
                commitment.type_argument(&payload)?;
                commitment.type_argument(&reply)?;
                commitment.machine_argument(
                    identities
                        .text(worker.semantic_declaration)
                        .ok_or("missing worker declaration")?,
                )?;
                commitment.const_argument(&value)?;
                let operands = vec![
                    Argument::Type(identities.intern(&worker.argument_carrier)),
                    Argument::Type(identities.intern(&worker.output_carrier)),
                    Argument::Type(identities.intern(&mode_identity)),
                    Argument::Type(identities.intern(&payload)),
                    Argument::Type(identities.intern(&reply)),
                    Argument::Machine {
                        identity: worker.semantic_declaration,
                        contract_commitment: worker.contract,
                    },
                    Argument::Const(
                        identities.intern(
                            &value
                                .application_identity()
                                .ok_or("missing resume_lease application")?,
                        ),
                    ),
                ];
                let ready_carrier = application(
                    "ReadyActivation",
                    [
                        worker.argument_carrier.clone(),
                        worker.output_carrier.clone(),
                        worker.entry.clone(),
                        index.clone(),
                    ],
                );
                let lease_carrier = application(
                    "SuspensionLease",
                    [
                        worker.argument_carrier.clone(),
                        worker.output_carrier.clone(),
                        mode_identity,
                        stored_type(&payload),
                        stored_type(&reply),
                        worker.entry,
                        index,
                    ],
                );
                stamp_record_identity(module, &mut identities, lease_param_id, &lease_carrier)?;
                stamp_record_identity(module, &mut identities, ready_id, &ready_carrier)?;
                set_boundary_specialization(
                    module,
                    &mut identities,
                    *boundary_id,
                    "resume_lease",
                    commitment.finish(),
                    operands,
                    vec![lease_carrier, reply],
                    ready_carrier,
                )?;
            }
        }
    }
    module.identities = identities.build();
    Ok(steps)
}

#[test]
fn activation_boolean_argument_identity_preserves_both_width_words() {
    use prepared_source::side_table::PreparedSideTable;
    use source_text::SourceId;
    use symbol_resolved_trees::side_table::ResolvedSideTable;
    use syntax_trees::SyntaxTrees;
    use typed_trees::side_table::{TypeId, TypedSideTable, TypedSideTableCounts};

    let syntax = SyntaxTrees::new(SourceId(1));
    let dense = syntax.dense_index();
    let resolved = ResolvedSideTable::from_dense_index(&dense);
    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts::default());
    let byte = typed.type_pool.intern_boolean(8).unwrap();
    let wide = typed.type_pool.intern_boolean((1 << 32) + 8).unwrap();
    let prepared = PreparedSideTable::new();
    let context = SideTableContext::new(&syntax, &dense, &resolved, &typed, &prepared);
    let mut module = TerminalModule::declarations();
    let mut identities = TerminalIdentityTableBuilder::default();
    let mut identity = |ty: TypeId| {
        identity_from_type_arg(&context, &mut module, &mut identities, ty.raw()).unwrap()
    };
    let truth = identity(TypeId::BOOL);
    let narrow = identity(byte);
    let full = identity(wide);
    assert_eq!(truth, compiler_type_identity("bool"));
    assert_eq!(narrow, compiler_type_identity("bool8"));
    assert_eq!(full, compiler_type_identity("bool4294967304"));
    let (_, declared, issued) = publication_types("RequestRole", &narrow, 0);
    let (_, wide_declared, wide_issued) = publication_types("RequestRole", &full, 0);
    assert_ne!(declared, wide_declared);
    assert_ne!(issued, wide_issued);
}
