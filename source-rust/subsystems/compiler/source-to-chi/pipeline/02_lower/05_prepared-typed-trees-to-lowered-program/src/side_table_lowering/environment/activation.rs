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

fn application(name: &str, arguments: &[&str]) -> String {
    let owner = toolchain_name(name);
    let head = atom(Label::Name, &owner);
    compound(
        TypeForm::Generic,
        std::iter::once(head).chain(arguments.iter().map(|&arg| arg.to_owned())),
    )
}

fn stored_type(identity: &str) -> String {
    compiler_type_atom(identity).map_or_else(
        || identity.to_owned(),
        |name| compound(TypeForm::Named, [atom(Label::Name, &name)]),
    )
}

pub(super) enum PreExtractedTypeIdentity {
    Fixed(Box<str>),
    Record(StructuralTypeId),
    Error(&'static str),
}

pub(super) enum PreExtractedReplyIssuerArgs {
    Reply(PreExtractedTypeIdentity),
    Lease {
        mode: Result<&'static str, &'static str>,
        payload: PreExtractedTypeIdentity,
        reply: PreExtractedTypeIdentity,
    },
}

pub(super) struct PreExtractedReplyIssuer {
    machine_id: MachineId,
    kind: &'static str,
    args: PreExtractedReplyIssuerArgs,
}

pub(super) struct PreExtractedActivation {
    storages: Vec<(u32, Storage)>,
    lease_modes: Vec<(u32, &'static str)>,
    type_arg_identities: Vec<(u32, PreExtractedTypeIdentity)>,
    app_workers: Vec<(usize, u32, MachineId)>,
    reply_custody_entry: Option<Vec<u8>>,
    reply_issuers: Vec<PreExtractedReplyIssuer>,
    has_sources: bool,
}

impl PreExtractedActivation {
    fn storage(&self, argument: u32) -> Option<Storage> {
        let pos = self.storages.partition_point(|&(arg, _)| arg < argument);
        self.storages
            .get(pos)
            .filter(|&&(arg, _)| arg == argument)
            .map(|&(_, plan)| plan)
    }

    fn lease_mode_name(&self, argument: u32) -> Option<&'static str> {
        let pos = self.lease_modes.partition_point(|&(arg, _)| arg < argument);
        self.lease_modes
            .get(pos)
            .filter(|&&(arg, _)| arg == argument)
            .map(|&(_, mode)| mode)
    }

    fn worker_for(&self, app_index: usize, worker_arg: u32) -> Option<MachineId> {
        let pos = self
            .app_workers
            .partition_point(|&(idx, arg, _)| (idx, arg) < (app_index, worker_arg));
        self.app_workers
            .get(pos)
            .filter(|&&(idx, arg, _)| idx == app_index && arg == worker_arg)
            .map(|&(_, _, machine_id)| machine_id)
    }

    fn resolve_type_identity(
        &self,
        module: &mut TerminalModule,
        identities: &mut TerminalIdentityTableBuilder,
        raw_argument: u32,
    ) -> Result<String, &'static str> {
        let pos = self
            .type_arg_identities
            .partition_point(|(arg, _)| *arg < raw_argument);
        let entry = self
            .type_arg_identities
            .get(pos)
            .filter(|(arg, _)| *arg == raw_argument)
            .map(|(_, entry)| entry)
            .ok_or("activation type argument missing TypeId")?;
        resolve_pre_extracted_type_identity(module, identities, entry)
    }
}

fn pre_extract_type_identity(
    context: &SideTableContext<'_>,
    raw_argument: u32,
) -> PreExtractedTypeIdentity {
    use semantic_vocabulary::ScalarType;
    use typed_trees::side_table::{TypeId, TypeKind};
    let Some(type_id) = TypeId::new(raw_argument) else {
        return PreExtractedTypeIdentity::Error("activation type argument missing TypeId");
    };
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return PreExtractedTypeIdentity::Error("activation type argument missing type row");
    };
    match row.kind {
        TypeKind::Unit => PreExtractedTypeIdentity::Fixed(bare(TypeForm::Unit).into_boxed_str()),
        TypeKind::Bool => match super::boundary_boolean_identity(&context.typed.type_pool, type_id)
        {
            Some(identity) => PreExtractedTypeIdentity::Fixed(identity.into_boxed_str()),
            None => PreExtractedTypeIdentity::Error("invalid activation Boolean type argument"),
        },
        TypeKind::Int => {
            let Some(integer) = context.integer_type(type_id) else {
                return PreExtractedTypeIdentity::Error("unsupported activation integer type");
            };
            match terminal_semantics::calls::owned_activation::scalar_identity(ScalarType::Integer(
                integer,
            )) {
                Some(identity) => PreExtractedTypeIdentity::Fixed(identity.into_boxed_str()),
                None => PreExtractedTypeIdentity::Error("missing integer identity"),
            }
        }
        TypeKind::Float => match row.data_first {
            32 => PreExtractedTypeIdentity::Fixed(compiler_type_identity("f32").into_boxed_str()),
            64 => PreExtractedTypeIdentity::Fixed(compiler_type_identity("f64").into_boxed_str()),
            _ => PreExtractedTypeIdentity::Error("unsupported activation float type"),
        },
        _ => {
            let Some(record_id) = context.record_for_type(type_id).or_else(|| {
                (row.kind == TypeKind::Data)
                    .then(|| context.record_for_symbol(row.data_first))
                    .flatten()
            }) else {
                return PreExtractedTypeIdentity::Error(
                    "activation structural type argument not lowered",
                );
            };
            PreExtractedTypeIdentity::Record(record_id)
        }
    }
}

fn resolve_pre_extracted_type_identity(
    module: &mut TerminalModule,
    identities: &mut TerminalIdentityTableBuilder,
    entry: &PreExtractedTypeIdentity,
) -> Result<String, &'static str> {
    match entry {
        PreExtractedTypeIdentity::Fixed(text) => Ok(text.to_string()),
        PreExtractedTypeIdentity::Record(record_id) => {
            canonicalize_structural_identity(module, identities, *record_id)
        }
        PreExtractedTypeIdentity::Error(message) => Err(*message),
    }
}

pub(super) fn pre_extract(context: &SideTableContext<'_>) -> PreExtractedActivation {
    if context.activation_applications.is_empty() {
        return PreExtractedActivation {
            storages: Vec::new(),
            lease_modes: Vec::new(),
            type_arg_identities: Vec::new(),
            app_workers: Vec::new(),
            reply_custody_entry: None,
            reply_issuers: Vec::new(),
            has_sources: context.sources.is_some(),
        };
    }
    let mut raw_args: Vec<u32> = Vec::new();
    let mut app_workers: Vec<(usize, u32, MachineId)> = Vec::new();
    for (app_index, (_, arguments)) in context.activation_applications.iter().enumerate() {
        let slice = arguments.as_slice();
        for &arg in slice {
            raw_args.push(arg);
            if let Some(worker_id) = context.callback_machine(arg, slice) {
                app_workers.push((app_index, arg, worker_id));
            }
        }
    }
    raw_args.sort_unstable();
    raw_args.dedup();
    app_workers.sort_unstable_by_key(|&(idx, arg, _)| (idx, arg));
    app_workers.dedup_by_key(|&mut (idx, arg, _)| (idx, arg));

    let mut storages = Vec::new();
    let mut lease_modes = Vec::new();
    let mut type_arg_identities = Vec::with_capacity(raw_args.len());
    for &arg in &raw_args {
        if let Some(plan) = storage(context, arg) {
            storages.push((arg, plan));
        }
        if let Some(mode) = lease_mode_name(context, arg) {
            lease_modes.push((arg, mode));
        }
        type_arg_identities.push((arg, pre_extract_type_identity(context, arg)));
    }

    let mut reply_custody_entry: Option<Vec<u8>> = None;
    let mut reply_issuers = Vec::new();
    if let Some(sources) = context.sources {
        for plan in &context.machine_plans {
            let Some(decl) = context.machine_decl(plan.source) else {
                continue;
            };
            let source_id = decl.name.source_span().source_id;
            if sources.bundled_core_file(source_id) != Some(BundledFile::CoreReply) {
                continue;
            }
            if plan.state_index != 0 {
                continue;
            }
            let (kind, args) = match (
                decl.name.as_str(context.syntax),
                context.plan_type_args(plan),
            ) {
                ("new_reply_pair", [argument]) => (
                    "new_reply_pair",
                    PreExtractedReplyIssuerArgs::Reply(pre_extract_type_identity(
                        context, *argument,
                    )),
                ),
                ("new_lease_pair", [mode, payload, reply]) => (
                    "new_lease_pair",
                    PreExtractedReplyIssuerArgs::Lease {
                        mode: lease_mode_name(context, *mode).ok_or("unknown lease issuer mode"),
                        payload: pre_extract_type_identity(context, *payload),
                        reply: pre_extract_type_identity(context, *reply),
                    },
                ),
                _ => continue,
            };
            if reply_custody_entry.is_none()
                && let Some(file) = sources.get(source_id)
                && let Ok(entry) = source_admission::source_identity::canonical_source_entry(file)
            {
                reply_custody_entry = Some(entry);
            }
            reply_issuers.push(PreExtractedReplyIssuer {
                machine_id: plan.machine_id,
                kind,
                args,
            });
        }
    }

    PreExtractedActivation {
        storages,
        lease_modes,
        type_arg_identities,
        app_workers,
        reply_custody_entry,
        reply_issuers,
        has_sources: context.sources.is_some(),
    }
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
    let value_type = TypeId::new(argument)?;
    let row = context.typed.type_pool.row(value_type)?;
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

#[cfg(test)]
fn identity_from_type_arg(
    context: &SideTableContext<'_>,
    module: &mut TerminalModule,
    identities: &mut TerminalIdentityTableBuilder,
    raw_argument: u32,
) -> Result<String, &'static str> {
    let pre = pre_extract_type_identity(context, raw_argument);
    resolve_pre_extracted_type_identity(module, identities, &pre)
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
    pre: &PreExtractedActivation,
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

    // Match lowered `new_reply_pair` / `new_lease_pair` machines from bundled `core/concurrency/reply.omg`.
    if !pre.has_sources {
        return Err("missing source table for reply issuer");
    }
    let reply_custody_entry = pre.reply_custody_entry.as_deref();
    let mut issuer_machines: Vec<(semantic_vocabulary::MachineId, &str)> = Vec::new();
    for issuer in &pre.reply_issuers {
        let matches_domain = match &issuer.args {
            PreExtractedReplyIssuerArgs::Reply(reply_entry) => {
                let reply = resolve_pre_extracted_type_identity(module, identities, reply_entry)?;
                publication_types("RequestRole", &reply, 0).2 == issued
                    || publication_types("AnswerRole", &reply, 1).2 == issued
            }
            PreExtractedReplyIssuerArgs::Lease {
                mode,
                payload,
                reply,
            } => {
                let mode = (*mode)?;
                let payload = resolve_pre_extracted_type_identity(module, identities, payload)?;
                let reply = resolve_pre_extracted_type_identity(module, identities, reply)?;
                lease_publication_types("LeaseRequestRole", mode, &payload, &reply, 0).2 == issued
                    || lease_publication_types("LeaseAnswerRole", mode, &payload, &reply, 1).2
                        == issued
            }
        };
        if matches_domain {
            issuer_machines.push((issuer.machine_id, issuer.kind));
        }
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
            let Some(machine) = module
                .machines
                .iter_mut()
                .find(|candidate| candidate.id == machine_id)
            else {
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
                    custody_entry.to_vec(),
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
            decl.application_identity = Some(std::sync::Arc::from(base));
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
    let parameter_ids: Vec<_> = parameters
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
    checked.source.parameter_types = parameter_ids;
    checked.source.result_type = result_id;
    Ok(())
}

struct WorkerSignature {
    machine: MachineId,
    argument_carrier: std::sync::Arc<str>,
    output_carrier: std::sync::Arc<str>,
    declared_argument: std::sync::Arc<str>,
    declared_output: std::sync::Arc<str>,
    entry: std::sync::Arc<str>,
    semantic_declaration: terminal_psi::TerminalIdentityIndex,
    contract: [u8; 32],
}

fn extract_worker(
    pre: &PreExtractedActivation,
    app_index: usize,
    module: &mut TerminalModule,
    identities: &mut TerminalIdentityTableBuilder,
    worker_argument: u32,
) -> Result<WorkerSignature, &'static str> {
    let worker_id = pre
        .worker_for(app_index, worker_argument)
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
         identity_index: terminal_psi::TerminalIdentityIndex|
         -> Result<(terminal_psi::TerminalIdentityIndex, String, String), &'static str> {
            let raw = identities
                .text(identity_index)
                .ok_or("missing activation identity")?
                .to_owned();
            if let Some((carrier, _)) = erase_schema_regions(&raw) {
                return Ok((identity_index, raw, carrier));
            }
            let wrapped = named(&raw);
            let new_index = identities.intern(&wrapped);
            Ok((new_index, wrapped.clone(), wrapped))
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
        argument_carrier: std::sync::Arc::from(argument_carrier),
        output_carrier: std::sync::Arc::from(output_carrier),
        declared_argument: std::sync::Arc::from(declared_argument),
        declared_output: std::sync::Arc::from(declared_output),
        entry: std::sync::Arc::from(entry),
        semantic_declaration,
        contract,
    })
}

fn rebind_worker(
    worker: &WorkerSignature,
    first_region: u32,
) -> Result<(String, String), &'static str> {
    let (argument_rebound, argument_regions) =
        rebind_schema_regions(&worker.declared_argument, first_region)
            .ok_or("malformed activation worker argument regions")?;
    let first_out = first_region
        .checked_add(argument_regions)
        .ok_or("activation worker has too many regions")?;
    let (out_rebound, _) = rebind_schema_regions(&worker.declared_output, first_out)
        .ok_or("malformed activation worker result regions")?;
    Ok((argument_rebound, out_rebound))
}

pub(super) fn publish(
    activation_applications: &[(BoundaryMachineId, super::context::ActivationApplicationArgs)],
    pre: &PreExtractedActivation,
    module: &mut TerminalModule,
) -> Result<Vec<(BoundaryMachineId, MachineId)>, &'static str> {
    let mut steps = Vec::new();
    if activation_applications.is_empty() {
        return Ok(steps);
    }
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    for (app_index, (boundary_id, arguments)) in activation_applications.iter().enumerate() {
        let arguments = arguments.as_slice();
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
                let (name, plan) = match (operation, arguments) {
                    (ActivationOperation::Prepare, [_, _, _, storage_argument]) => (
                        "prepare",
                        pre.storage(*storage_argument)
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
                let worker = extract_worker(pre, app_index, module, &mut identities, arguments[2])?;
                let is_split = matches!(
                    operation,
                    ActivationOperation::StepSplit | ActivationOperation::StepSplitProgress
                );
                let first_region = if is_split { 2 } else { 1 };
                let (argument_rebound, out_rebound) = rebind_worker(&worker, first_region)?;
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
                        &[
                            &schema_region(0),
                            &argument_rebound,
                            &out_rebound,
                            &worker.entry,
                            &index,
                        ],
                    )
                };
                let owner_carrier = |family| {
                    application(
                        family,
                        &[
                            &worker.argument_carrier,
                            &worker.output_carrier,
                            &worker.entry,
                            &index,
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
                        &[&worker.argument_carrier, &ready_carrier],
                    );
                    let result_name = application(
                        "ActivationPreparation",
                        &[
                            &schema_region(0),
                            &argument_rebound,
                            &owner_type("ReadyActivation"),
                        ],
                    );
                    let parameters = vec![
                        argument_rebound,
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
                        &[&worker.output_carrier, &ready_carrier, &parked_carrier],
                    );
                    let result_name = application(
                        "SplitActivationStep",
                        &[
                            &schema_region(0),
                            &out_rebound,
                            &owner_type("ReadyActivation"),
                            &owner_type("SuspendedActivation"),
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
                    let result_carrier =
                        application("ActivationStep", &[&worker.output_carrier, &parked_carrier]);
                    let result_name = application(
                        "ActivationStep",
                        &[
                            &schema_region(0),
                            &out_rebound,
                            &owner_type("SuspendedActivation"),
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
                let request_parameter = boundary
                    .structural_parameters
                    .first()
                    .ok_or("park missing request parameter")?;
                let request_carrier_id = request_parameter.structural_type;
                let request_domain_id = *request_parameter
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
                    pre,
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
                let [_, _, _, worker_arg, storage_arg] = arguments else {
                    return Err("resume expects five type arguments");
                };
                let plan = pre
                    .storage(*storage_arg)
                    .ok_or("resume needs a closed storage plan")?;
                let worker = extract_worker(pre, app_index, module, &mut identities, *worker_arg)?;
                let (argument_rebound, out_rebound) = rebind_worker(&worker, 2)?;
                let value = plan.canonical_value().ok_or("missing resume plan")?;
                let index = value
                    .index_identity()
                    .ok_or("missing resume storage identity")?;
                let suspended_param_id = boundary
                    .structural_parameters
                    .first()
                    .ok_or("resume missing suspended owner")?
                    .structural_type;
                let permit_parameter = boundary
                    .structural_parameters
                    .get(1)
                    .ok_or("resume missing permit")?;
                let permit_carrier_id = permit_parameter.structural_type;
                let permit_domain_id = *permit_parameter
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
                    pre,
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
                        &[
                            &schema_region(0),
                            &argument_rebound,
                            &out_rebound,
                            &worker.entry,
                            &index,
                        ],
                    )
                };
                let owner_carrier = |family| {
                    application(
                        family,
                        &[
                            &worker.argument_carrier,
                            &worker.output_carrier,
                            &worker.entry,
                            &index,
                        ],
                    )
                };
                let ready_carrier = owner_carrier("ReadyActivation");
                let parked_carrier = owner_carrier("SuspendedActivation");
                let result_carrier = application(
                    "ResumeAttempt",
                    &[&stored_type(&reply), &ready_carrier, &parked_carrier],
                );
                let result_name = application(
                    "ResumeAttempt",
                    &[
                        &schema_region(1),
                        &reply,
                        &owner_type("ReadyActivation"),
                        &owner_type("SuspendedActivation"),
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
                let [request_parameter, payload_param] = boundary.structural_parameters.as_slice()
                else {
                    return Err("lease park needs request and payload");
                };
                let request_carrier_id = request_parameter.structural_type;
                let request_domain_id = *request_parameter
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
                    pre,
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
                ] = arguments
                else {
                    return Err("open_lease expects seven type arguments");
                };
                let mode_name = pre
                    .lease_mode_name(*mode_arg)
                    .ok_or("open_lease mode must be SharedLease or MutableLease")?;
                let mode_identity = named(&toolchain_name(mode_name));
                let plan = pre
                    .storage(*storage_arg)
                    .ok_or("open_lease needs a closed storage plan")?;
                let worker = extract_worker(pre, app_index, module, &mut identities, *worker_arg)?;
                let (argument_rebound, out_rebound) = rebind_worker(&worker, 2)?;
                let value = plan.canonical_value().ok_or("missing open_lease plan")?;
                let index = value
                    .index_identity()
                    .ok_or("missing open_lease storage identity")?;
                let [suspended_param, permit_parameter] = boundary.structural_parameters.as_slice()
                else {
                    return Err("open_lease needs suspended owner and permit");
                };
                let suspended_param_id = suspended_param.structural_type;
                let permit_carrier_id = permit_parameter.structural_type;
                let permit_domain_id = *permit_parameter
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
                let payload = pre.resolve_type_identity(module, &mut identities, *payload_arg)?;
                let reply = pre.resolve_type_identity(module, &mut identities, *reply_arg)?;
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
                    pre,
                    module,
                    &mut identities,
                    permit_carrier_id,
                    permit_domain_id,
                    &base,
                    &issued,
                )?;
                let parked_carrier = application(
                    "SuspendedActivation",
                    &[
                        &worker.argument_carrier,
                        &worker.output_carrier,
                        &worker.entry,
                        &index,
                    ],
                );
                let lease_carrier = application(
                    "SuspensionLease",
                    &[
                        &worker.argument_carrier,
                        &worker.output_carrier,
                        &mode_identity,
                        &stored_type(&payload),
                        &stored_type(&reply),
                        &worker.entry,
                        &index,
                    ],
                );
                let parked_name = application(
                    "SuspendedActivation",
                    &[
                        &schema_region(0),
                        &argument_rebound,
                        &out_rebound,
                        &worker.entry,
                        &index,
                    ],
                );
                let lease_name = application(
                    "SuspensionLease",
                    &[
                        &schema_region(0),
                        &schema_region(1),
                        &argument_rebound,
                        &out_rebound,
                        &mode_identity,
                        &payload,
                        &reply,
                        &worker.entry,
                        &index,
                    ],
                );
                let result_name = application(
                    "LeaseAttempt",
                    &[
                        &schema_region(1),
                        &mode_identity,
                        &payload,
                        &reply,
                        &lease_name,
                        &parked_name,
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
                    let [_, _, payload_arg, reply_arg, worker_arg, storage_arg] = arguments else {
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
                    ] = arguments
                    else {
                        return Err("lease_get expects seven type arguments");
                    };
                    let mode_name = pre
                        .lease_mode_name(*mode_arg)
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
                let plan = pre
                    .storage(storage_arg)
                    .ok_or("lease_get needs a closed storage plan")?;
                let worker = extract_worker(pre, app_index, module, &mut identities, worker_arg)?;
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
                let reply = pre.resolve_type_identity(module, &mut identities, reply_arg)?;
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
                    &[
                        &worker.argument_carrier,
                        &worker.output_carrier,
                        &mode_identity,
                        &stored_type(&payload),
                        &stored_type(&reply),
                        &worker.entry,
                        &index,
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
                ] = arguments
                else {
                    return Err("resume_lease expects seven type arguments");
                };
                let mode_name = pre
                    .lease_mode_name(*mode_arg)
                    .ok_or("resume_lease mode must be SharedLease or MutableLease")?;
                let mode_identity = named(&toolchain_name(mode_name));
                let plan = pre
                    .storage(*storage_arg)
                    .ok_or("resume_lease needs a closed storage plan")?;
                let worker = extract_worker(pre, app_index, module, &mut identities, *worker_arg)?;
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
                    ) => Some(Err(*scalar)),
                    (
                        [
                            BoundaryParameterKind::Structural,
                            BoundaryParameterKind::Structural,
                        ],
                        [],
                        [_, reply_param],
                    ) => Some(Ok(reply_param.structural_type)),
                    _ => None,
                };
                let payload = pre.resolve_type_identity(module, &mut identities, *payload_arg)?;
                let reply = match reply_kind {
                    Some(Err(scalar)) => {
                        terminal_semantics::calls::owned_activation::scalar_identity(scalar)
                            .ok_or("resume_lease unsupported scalar reply")?
                    }
                    Some(Ok(reply_carrier)) => {
                        canonicalize_structural_identity(module, &mut identities, reply_carrier)?
                    }
                    None => pre.resolve_type_identity(module, &mut identities, *reply_arg)?,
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
                    &[
                        &worker.argument_carrier,
                        &worker.output_carrier,
                        &worker.entry,
                        &index,
                    ],
                );
                let lease_carrier = application(
                    "SuspensionLease",
                    &[
                        &worker.argument_carrier,
                        &worker.output_carrier,
                        &mode_identity,
                        &stored_type(&payload),
                        &stored_type(&reply),
                        &worker.entry,
                        &index,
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
    let mut identity =
        |ty: TypeId| identity_from_type_arg(&context, &mut module, &mut identities, ty.raw());
    assert!(identity(TypeId::BOOL).is_err());
    let narrow = identity(byte).unwrap();
    let full = identity(wide).unwrap();
    assert_eq!(narrow, compiler_type_identity("bool8"));
    assert_eq!(full, compiler_type_identity("bool4294967304"));
    let (_, declared, issued) = publication_types("RequestRole", &narrow, 0);
    let (_, wide_declared, wide_issued) = publication_types("RequestRole", &full, 0);
    assert_ne!(declared, wide_declared);
    assert_ne!(issued, wide_issued);
}
