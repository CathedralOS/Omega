// Authenticates suspension-lease boundaries (`park_shared`, `park_mutable`, `open_lease`, `lease_get`, `lease_get_mutable`, `resume_lease`) and extracts their typed shapes.

use super::{
    core_owner, declared_operands, field_matches_carrier, named, only_declared_inputs,
    prepare_shape, reply_application_commitment, reply_result_matches, same_preparation,
    scalar_identity, source_owner, stored_reply, toolchain_name, worker_application_commitment,
};
use application_identity::{
    conformance_identity::MachineApplicationCommitment,
    type_identity::{
        encoding::{atom, compound},
        schema_region,
        vocabulary::{ConstraintForm, Label, TypeForm},
    },
};
use language_core::sealed_intrinsics::ActivationOperation;
use semantic_vocabulary::{
    BoundaryMachineId, StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use terminal_psi::{
    BoundaryCompletion, BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind,
    BoundaryRequirementKind, CheckedBoundaryExecution, ClosedReachArgument as Arg,
    StructuralAccess, StructuralFieldType, StructuralMultiplicity, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalIdentityIndex, TerminalModule, TerminalPreparedActivationEntry,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LeaseMode {
    Shared,
    Mutable,
}

impl LeaseMode {
    pub const fn code(self) -> u64 {
        match self {
            Self::Shared => 1,
            Self::Mutable => 2,
        }
    }

    pub const fn type_name(self) -> &'static str {
        match self {
            Self::Shared => "SharedLease",
            Self::Mutable => "MutableLease",
        }
    }

    pub fn from_type_identity(identity: &str) -> Option<Self> {
        static SHARED_LEASE_IDENTITY: std::sync::OnceLock<String> = std::sync::OnceLock::new();
        static MUTABLE_LEASE_IDENTITY: std::sync::OnceLock<String> = std::sync::OnceLock::new();
        let shared = SHARED_LEASE_IDENTITY.get_or_init(|| named(&toolchain_name("SharedLease")));
        if identity == shared {
            return Some(Self::Shared);
        }
        let mutable = MUTABLE_LEASE_IDENTITY.get_or_init(|| named(&toolchain_name("MutableLease")));
        if identity == mutable {
            Some(Self::Mutable)
        } else {
            None
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeaseParkShape {
    pub mode: LeaseMode,
    pub anchor: StructuralFieldId, // `Publication::anchor` field borrowing the slot's anchor byte.
    pub anchor_identity: TerminalIdentityIndex,
    pub payload: TerminalIdentityIndex, // Closed exact payload type identity lent during suspension.
    pub payload_type: StructuralTypeId, // Artifact-local structural carrier of the lent payload.
    pub reply: TerminalIdentityIndex,   // Closed exact reply type identity required to resume.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OpenLeaseShape {
    pub selected: TerminalPreparedActivationEntry,
    pub mode: LeaseMode,
    pub suspended_owner: StructuralTypeId, // Consumed linear `SuspendedActivation` carrier.
    pub lease_owner: StructuralTypeId, // Produced linear `SuspensionLease` carrier on the `Leased` case.
    pub result: StructuralTypeId,      // `LeaseAttempt` sum type.
    pub leased: StructuralCaseId,
    pub leased_field: StructuralFieldId,
    pub mismatch: StructuralCaseId,
    pub mismatch_owner: StructuralFieldId, // Returns the original `SuspendedActivation` unchanged on mismatch.
    pub mismatch_permit: StructuralFieldId, // Returns the original `Publication` permit unchanged on mismatch.
    pub anchor: StructuralFieldId,
    pub anchor_identity: TerminalIdentityIndex,
    pub payload: TerminalIdentityIndex,
    pub reply: TerminalIdentityIndex,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeaseGetShape {
    pub selected: TerminalPreparedActivationEntry,
    pub mode: LeaseMode,
    pub mutable_access: bool, // `true` for `lease_get_mutable` (exclusive borrow), `false` for `lease_get` (shared borrow).
    pub lease_owner: StructuralTypeId,
    pub result_reference: StructuralTypeId, // Reference carrier pointing into the parked worker's payload storage.
    pub payload: TerminalIdentityIndex,
    pub reply: TerminalIdentityIndex,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResumeLeaseShape {
    pub selected: TerminalPreparedActivationEntry,
    pub mode: LeaseMode,
    pub lease_owner: StructuralTypeId, // Consumed linear `SuspensionLease` carrier.
    pub ready_owner: StructuralTypeId, // Returned linear `ReadyActivation` carrier.
    pub payload: TerminalIdentityIndex,
    pub reply: TerminalIdentityIndex,
}

fn operands<'a>(
    module: &'a TerminalModule,
    value_type: &StructuralTypeDeclaration,
    family: &str,
) -> Result<Vec<&'a str>, &'static str> {
    let identity = module
        .identities
        .text(value_type.identity)
        .ok_or("suspension lease carrier has no identity")?;
    application_identity::type_identity::named_application_operands(
        identity,
        &toolchain_name(family),
    )
    .map_err(|_| "suspension lease carrier has malformed generic operands")?
    .ok_or("suspension lease carrier belongs to another generic family")
}

fn lease_publication_types(
    role: &str,
    mode: LeaseMode,
    declared_payload: &str,
    exact_payload: &str,
    declared_reply: &str,
    exact_reply: &str,
    region: usize,
) -> (String, String, String) {
    use language_core::bundled_files::core_revision;
    let carrier = named(&toolchain_name("Publication"));
    let family = "Publication::Issued";
    let source_role = compound(
        TypeForm::Generic,
        [
            atom(Label::Name, &toolchain_name(role)),
            named(&toolchain_name(mode.type_name())),
            declared_payload.to_owned(),
        ],
    );
    let source_domain = compound(
        ConstraintForm::DeclaredDomain,
        [
            atom(Label::Name, &toolchain_name(family)),
            source_role,
            declared_reply.to_owned(),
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
            named(&core_owner(&core_revision::REPLY, mode.type_name())),
            exact_payload.to_owned(),
        ],
    );
    let issued = compound(
        TypeForm::Generic,
        [
            atom(Label::Name, &core_owner(&core_revision::REPLY, &owner)),
            exact_role,
            exact_reply.to_owned(),
        ],
    );
    (carrier, declared, issued)
}

fn check_reply_issuance_policy(
    module: &TerminalModule,
    qualified: &terminal_psi::StructuralDomainDeclaration,
    carrier_id: StructuralTypeId,
) -> Result<(), &'static str> {
    super::check_reply_issuance_policy(
        module,
        qualified,
        carrier_id,
        "publication must retain its exact issuer and deny re-targeting the slot",
    )
}

fn lease_publication_anchor(
    module: &TerminalModule,
    request: &terminal_psi::StructuralParameterDeclaration,
    declared_type: TerminalIdentityIndex,
    mode: LeaseMode,
    declared_payload: &str,
    exact_payload: &str,
    declared_reply: &str,
    exact_reply: &str,
    role: &str,
    region: usize,
) -> Result<(StructuralFieldId, TerminalIdentityIndex), &'static str> {
    let text = |id| module.identities.text(id);
    let carrier = module
        .structural_type(request.structural_type)
        .ok_or("publication type is absent")?;
    if request.access != StructuralAccess::Owned
        || request.multiplicity != StructuralMultiplicity::Linear
        || carrier.multiplicity != StructuralMultiplicity::Linear
        || text(carrier.declaration_identity) != Some("toolchain::Publication")
        || !carrier.owns_linear_claim
        || !request.projected_qualifications.is_empty()
        || !request.additional_input_qualifications.is_empty()
    {
        return Err("the operation must consume an owned linear publication");
    }
    let [qualification] = request.qualifications.as_slice() else {
        return Err("the publication needs one protected role");
    };
    let qualified = module
        .structural_domain(*qualification)
        .ok_or("publication domain is absent")?;
    check_reply_issuance_policy(module, qualified, carrier.id)?;
    let StructuralTypeShape::Record {
        fields,
        storage: terminal_psi::StructuralRecordStorage::Packed,
    } = &carrier.shape
    else {
        return Err("issued request must be a record");
    };
    let [field] = fields.as_slice() else {
        return Err("an issued publication must contain exactly its slot anchor");
    };
    let StructuralFieldType::Structural(reference) = field.field_type else {
        return Err("the publication anchor is not a reference field");
    };
    let reference = module
        .structural_type(reference)
        .ok_or("anchor reference type is absent")?;
    let StructuralTypeShape::Reference {
        referent,
        access: StructuralAccess::SharedBorrow,
    } = reference.shape
    else {
        return Err("a publication must store an ordinary shared reference");
    };
    if text(field.declaration_identity) != Some("toolchain::Publication::anchor")
        || field.relevance.is_erased()
        || field.storage.is_some()
        || !module.structural_type(referent).is_some_and(|referent_type| {
            matches!(
                referent_type.shape,
                StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::Integer(integer))
                    if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                        && integer.bits() == Some(8)
                        && !integer.is_address()
            )
        })
    {
        return Err("the publication must borrow the slot's ordinary byte");
    }
    let (base, declared, issued) = lease_publication_types(
        role,
        mode,
        declared_payload,
        exact_payload,
        declared_reply,
        exact_reply,
        region,
    );
    if text(declared_type) != Some(declared.as_str())
        || text(qualified.identity) != Some(issued.as_str())
        || text(qualified.subject_identity) != Some(base.as_str())
        || text(carrier.identity) != Some(base.as_str())
    {
        return Err("the lease publication has a different role, mode, payload or reply type");
    }
    Ok((field.id, field.identity))
}

fn schema_reference_payload(value_type: &str, mutable: bool, region: usize) -> Option<&str> {
    let form = if mutable {
        TypeForm::MutableReference
    } else {
        TypeForm::Reference
    };
    application_identity::type_identity::schema_referent(
        value_type,
        form,
        u32::try_from(region).ok()?,
    )
}

pub fn lease_park_shape(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
) -> Result<LeaseParkShape, &'static str> {
    let checked = boundary
        .declaration
        .as_ref()
        .ok_or("lease park has no checked declaration")?;
    let (operation, mode, name, entry_name, expected_access) = match checked.execution {
        CheckedBoundaryExecution::OwnedActivation(ActivationOperation::ParkShared) => (
            ActivationOperation::ParkShared,
            LeaseMode::Shared,
            "park_shared",
            "park_shared::entry",
            StructuralAccess::SharedBorrow,
        ),
        CheckedBoundaryExecution::OwnedActivation(ActivationOperation::ParkMutable) => (
            ActivationOperation::ParkMutable,
            LeaseMode::Mutable,
            "park_mutable",
            "park_mutable::entry",
            StructuralAccess::MutableBorrow,
        ),
        _ => return Err("not a lease park operation"),
    };
    let source = &checked.source;
    let text = |id| module.identities.text(id);
    let specialized = source
        .specialization
        .as_ref()
        .ok_or("lease park has no closed specialization")?;
    if checked.execution != CheckedBoundaryExecution::OwnedActivation(operation)
        || specialized.capture.is_some()
        || source.machine != boundary.owner
        || source.callable != boundary.identity
        || checked.service_declaration != source.contract
        || boundary.kind != BoundaryRequirementKind::Machine
        || boundary.completion != BoundaryCompletion::NormalReturn
        || !source.published_may_suspend
        || source.published_may_block
        || !boundary.unconditional_termination
        || !boundary.crash_routes.is_empty()
        || !boundary.fixed_service_reach.is_empty()
        || !boundary.published_service_ceiling.is_empty()
        || !boundary.published_synchronous_entries.is_empty()
        || boundary.owning_service.is_some()
        || boundary.service_reach_is_installation_bound
        || boundary.attachment.is_some()
        || boundary.numeric_intrinsic.is_some()
        || source.contract == [0; 32]
        || !boundary.result_reference_regions.is_empty()
        || !only_declared_inputs(boundary)
        || text(specialized.template.identity()) != Some(source_owner(name).as_str())
        || text(specialized.template_entry.identity()) != Some(source_owner(entry_name).as_str())
    {
        return Err("lease park differs from its sealed source or suspension contract");
    }
    let [Arg::Type(payload), Arg::Type(reply)] = checked.method_arguments.as_slice() else {
        return Err("lease park requires closed payload and reply types");
    };
    let [request, payload_param] = boundary.structural_parameters.as_slice() else {
        return Err("lease park needs request and borrowed payload");
    };
    let [request_declared, payload_declared] = source.parameter_types.as_slice() else {
        return Err("lease park lacks its declared parameters");
    };
    if !boundary.scalar_parameters.is_empty()
        || boundary.parameter_order
            != [
                BoundaryParameterKind::Structural,
                BoundaryParameterKind::Structural,
            ]
        || request.position != 0
        || payload_param.position != 1
        || payload_param.access != expected_access
        || !payload_param.qualifications.is_empty()
        || !payload_param.projected_qualifications.is_empty()
        || !payload_param.additional_input_qualifications.is_empty()
    {
        return Err("lease park has invalid parameter modes or qualifications");
    }
    let exact_payload = text(*payload).ok_or("lease park lacks exact payload identity")?;
    let exact_reply = text(*reply).ok_or("lease park lacks exact reply identity")?;
    let declared_reply = text(source.result_type).ok_or("lease park lacks declared reply type")?;
    let payload_ref_text =
        text(*payload_declared).ok_or("lease park lacks declared payload reference type")?;
    let declared_payload =
        schema_reference_payload(payload_ref_text, mode == LeaseMode::Mutable, 1)
            .ok_or("lease park payload parameter is not a reference with its expected region")?;
    let template =
        text(specialized.template_callable).ok_or("lease park lacks its template callable")?;
    let mut commitment = MachineApplicationCommitment::new(template)?;
    commitment.type_argument(declared_payload)?;
    commitment.type_argument(declared_reply)?;
    let expected_commitment = reply_application_commitment(
        reply_application_commitment(commitment.finish(), declared_payload, exact_payload)?,
        declared_reply,
        exact_reply,
    )?;
    if specialized.commitment != expected_commitment {
        return Err("lease park payload or reply differs from its closed application");
    }
    if !reply_result_matches(module, &boundary.result, declared_reply) {
        return Err("lease park result differs from its reply");
    }
    let payload_carrier = module
        .structural_type(payload_param.structural_type)
        .ok_or("lease park payload carrier is absent")?;
    let expected_stored = stored_reply(declared_payload);
    if text(payload_carrier.identity) != Some(expected_stored.as_ref()) {
        return Err("lease park payload carrier differs from its closed payload type");
    }
    let (anchor, anchor_identity) = lease_publication_anchor(
        module,
        request,
        *request_declared,
        mode,
        declared_payload,
        exact_payload,
        declared_reply,
        exact_reply,
        "LeaseRequestRole",
        0,
    )?;
    Ok(LeaseParkShape {
        mode,
        anchor,
        anchor_identity,
        payload: *payload,
        payload_type: payload_param.structural_type,
        reply: *reply,
    })
}

fn check_common_lease_boundary(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    operation: ActivationOperation,
    name: &str,
    entry_name: &str,
) -> Result<(), &'static str> {
    let checked = boundary
        .declaration
        .as_ref()
        .ok_or("lease operation has no declaration")?;
    let source = &checked.source;
    let closed = source
        .specialization
        .as_ref()
        .ok_or("lease operation has no specialization")?;
    if checked.execution != CheckedBoundaryExecution::OwnedActivation(operation)
        || closed.capture.is_some()
        || source.machine != boundary.owner
        || source.callable != boundary.identity
        || checked.service_declaration != source.contract
        || source.published_may_suspend
        || source.published_may_block
        || boundary.kind != BoundaryRequirementKind::Machine
        || boundary.completion != BoundaryCompletion::NormalReturn
        || !boundary.crash_routes.is_empty()
        || !boundary.fixed_service_reach.is_empty()
        || !boundary.published_service_ceiling.is_empty()
        || !boundary.published_synchronous_entries.is_empty()
        || boundary.owning_service.is_some()
        || boundary.service_reach_is_installation_bound
        || boundary.attachment.is_some()
        || boundary.numeric_intrinsic.is_some()
        || !boundary.unconditional_termination
        || !only_declared_inputs(boundary)
        || module.identities.text(closed.template.identity()) != Some(source_owner(name).as_str())
        || module.identities.text(closed.template_entry.identity())
            != Some(source_owner(entry_name).as_str())
    {
        return Err("lease operation differs from its sealed core declaration");
    }
    Ok(())
}

fn check_lease_carrier(
    module: &TerminalModule,
    lease_type: &StructuralTypeDeclaration,
    ready_type: &StructuralTypeDeclaration,
    expected_mode: LeaseMode,
    expected_payload: &str,
    expected_reply: &str,
) -> Result<(), &'static str> {
    if !lease_type.owns_linear_claim
        || lease_type.multiplicity != StructuralMultiplicity::Linear
        || module.identities.text(lease_type.declaration_identity)
            != Some("toolchain::SuspensionLease")
        || !matches!(
            lease_type.shape,
            StructuralTypeShape::BorrowingOpaque { .. }
        )
    {
        return Err("suspension lease carrier does not match opaque linear activation owner");
    }
    let ready_arguments = operands(module, ready_type, "ReadyActivation")?;
    let lease_arguments = operands(module, lease_type, "SuspensionLease")?;
    // ReadyActivation has [backing?, Args, R, Entry, Plan] (4 or 5 operands).
    // SuspensionLease has [backing?, slot?, Args, R, Mode, Payload, Reply, Entry, Plan] (7..=9 operands).
    let (r_args, r_out, r_entry, r_plan) = match ready_arguments.as_slice() {
        [args, result, entry, plan] | [_, args, result, entry, plan] => {
            (*args, *result, *entry, *plan)
        }
        _ => return Err("ready owner has unexpected generic operands"),
    };
    let (l_args, l_out, l_mode, l_payload, l_reply, l_entry, l_plan) =
        match lease_arguments.as_slice() {
            [args, result, mode, payload, reply, entry, plan]
            | [_, args, result, mode, payload, reply, entry, plan]
            | [_, _, args, result, mode, payload, reply, entry, plan] => {
                (*args, *result, *mode, *payload, *reply, *entry, *plan)
            }
            _ => return Err("suspension lease has unexpected generic operands"),
        };
    if (l_args, l_out, l_entry, l_plan) != (r_args, r_out, r_entry, r_plan)
        || LeaseMode::from_type_identity(l_mode) != Some(expected_mode)
        || (l_payload != expected_payload && l_payload != stored_reply(expected_payload))
        || (l_reply != expected_reply && l_reply != stored_reply(expected_reply))
    {
        return Err("suspension lease operands differ from worker, mode, payload or reply");
    }
    Ok(())
}

pub fn open_lease_shape(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    preparation: BoundaryMachineId,
) -> Result<OpenLeaseShape, &'static str> {
    check_common_lease_boundary(
        module,
        boundary,
        ActivationOperation::OpenLease,
        "open_lease",
        "open_lease::entry",
    )?;
    let declaration = module
        .boundary_machine(preparation)
        .ok_or("open_lease has no originating preparation")?;
    let prepared = prepare_shape(module, declaration)?;
    if !same_preparation(module, boundary, declaration) {
        return Err("open_lease selects a different worker or storage plan from the owner");
    }
    let checked = boundary
        .declaration
        .as_ref()
        .ok_or("open_lease has no checked signature")?;
    let source = &checked.source;
    let closed = source
        .specialization
        .as_ref()
        .ok_or("open_lease has no specialization")?;
    let [
        Arg::Type(args),
        Arg::Type(out),
        Arg::Type(mode_id),
        Arg::Type(payload),
        Arg::Type(reply),
        Arg::Machine { identity, .. },
        Arg::Const(plan),
    ] = checked.method_arguments.as_slice()
    else {
        return Err("open_lease lost its closed type arguments");
    };
    let text = |id| {
        module
            .identities
            .text(id)
            .filter(|name| !name.is_empty())
            .ok_or("open_lease has an unresolved binder")
    };
    let mode_text = text(*mode_id)?;
    let mode = LeaseMode::from_type_identity(mode_text)
        .ok_or("open_lease mode must be SharedLease or MutableLease")?;
    let exact_payload = text(*payload)?;
    let exact_reply = text(*reply)?;
    let [_declared_owner, declared_permit] = source.parameter_types.as_slice() else {
        return Err("open_lease needs suspended owner and answer permit");
    };
    let [input, publication] = boundary.structural_parameters.as_slice() else {
        return Err("open_lease must take suspended owner and answer permit");
    };
    if !boundary.scalar_parameters.is_empty()
        || boundary.parameter_order
            != [
                BoundaryParameterKind::Structural,
                BoundaryParameterKind::Structural,
            ]
        || input.position != 0
        || publication.position != 1
    {
        return Err("open_lease has unexpected parameter layout");
    }
    let ready_type = module
        .structural_type(prepared.owner_type)
        .ok_or("preparation lost its ready owner")?;
    let parked_type = module
        .structural_type(input.structural_type)
        .ok_or("open_lease's suspended owner is absent")?;
    if input.access != StructuralAccess::Owned
        || input.multiplicity != StructuralMultiplicity::Linear
        || !input.qualifications.is_empty()
        || !input.projected_qualifications.is_empty()
        || !input.additional_input_qualifications.is_empty()
        || !parked_type.owns_linear_claim
        || parked_type.multiplicity != input.multiplicity
        || module.identities.text(parked_type.declaration_identity)
            != Some("toolchain::SuspendedActivation")
        || parked_type.shape != ready_type.shape
        || operands(module, parked_type, "SuspendedActivation")?
            != operands(module, ready_type, "ReadyActivation")?
    {
        return Err("open_lease must consume the exact linear suspended execution owner");
    }
    let BoundaryMachineResult::Structural(output) = &boundary.result else {
        return Err("open_lease must return LeaseAttempt");
    };
    let result = module
        .structural_type(output.structural_type)
        .ok_or("open_lease result is absent")?;
    let StructuralTypeShape::Sum { cases } = &result.shape else {
        return Err("open_lease requires a sum result");
    };
    if module.identities.text(result.declaration_identity) != Some("toolchain::LeaseAttempt")
        || result.multiplicity != output.multiplicity
        || !output.qualifications.is_empty()
        || cases.len() != 2
    {
        return Err("open_lease has a foreign or incomplete result");
    }
    let mut leased = None;
    let mut mismatch = None;
    for row in cases {
        match module.identities.text(row.declaration_identity) {
            Some("toolchain::LeaseAttempt::Leased") if leased.is_none() => leased = Some(row),
            Some("toolchain::LeaseAttempt::Mismatch") if mismatch.is_none() => mismatch = Some(row),
            Some(_) | None => {}
        }
    }
    let (Some(leased), Some(mismatch)) = (leased, mismatch) else {
        return Err("open_lease is missing a declared case");
    };
    if leased.fields.len() != 1 || mismatch.fields.len() != 2 {
        return Err("open_lease changed a case's field count");
    }
    let leased_field = &leased.fields[0];
    if module.identities.text(leased_field.declaration_identity)
        != Some("toolchain::LeaseAttempt::Leased::lease")
        || leased_field.storage.is_some()
    {
        return Err("suspension lease lost a declared result field");
    }
    let mut owner_field = None;
    let mut permit_field = None;
    for row in &mismatch.fields {
        if row.storage.is_some() {
            continue;
        }
        match module.identities.text(row.declaration_identity) {
            Some("toolchain::LeaseAttempt::Mismatch::owner") if owner_field.is_none() => {
                owner_field = Some(row);
            }
            Some("toolchain::LeaseAttempt::Mismatch::permit") if permit_field.is_none() => {
                permit_field = Some(row);
            }
            Some(_) | None => {}
        }
    }
    let (Some(owner_field), Some(permit_field)) = (owner_field, permit_field) else {
        return Err("suspension lease lost a declared result field");
    };
    let StructuralFieldType::Structural(lease_owner_id) = leased_field.field_type else {
        return Err("open_lease Leased::lease must be structural");
    };
    let lease_type = module
        .structural_type(lease_owner_id)
        .ok_or("open_lease lease type is absent")?;
    let result_operands = declared_operands(module, source.result_type, "LeaseAttempt")?;
    let [_, _, declared_payload, declared_reply, _, _] = result_operands.as_slice() else {
        return Err("open_lease declared result lost payload or reply operands");
    };
    let application = worker_application_commitment(
        text(closed.template_callable)?,
        &[
            text(*args)?,
            text(*out)?,
            mode_text,
            declared_payload,
            declared_reply,
        ],
        text(*identity)?,
        text(*plan)?,
    )?;
    let expected_commitment = reply_application_commitment(
        reply_application_commitment(application, declared_payload, exact_payload)?,
        declared_reply,
        exact_reply,
    )?;
    if expected_commitment != closed.commitment {
        return Err(
            "open_lease differs from its checked payload, reply, worker or storage application",
        );
    }
    check_lease_carrier(
        module,
        lease_type,
        ready_type,
        mode,
        declared_payload,
        declared_reply,
    )?;
    if leased_field.relevance.is_erased()
        || owner_field.relevance.is_erased()
        || permit_field.relevance.is_erased()
        || owner_field.field_type != StructuralFieldType::Structural(input.structural_type)
        || permit_field.field_type != StructuralFieldType::Structural(publication.structural_type)
    {
        return Err("open_lease must return the original owner and permit carriers on mismatch");
    }
    if !super::forwarded_qualifications(
        &output.projected_qualifications,
        mismatch.id,
        &[(permit_field.identity, Some(publication))],
    ) {
        return Err("open_lease asserted an unprovided result qualification");
    }
    let (anchor, anchor_identity) = lease_publication_anchor(
        module,
        publication,
        *declared_permit,
        mode,
        declared_payload,
        exact_payload,
        declared_reply,
        exact_reply,
        "LeaseAnswerRole",
        1,
    )?;
    Ok(OpenLeaseShape {
        selected: prepared.selected,
        mode,
        suspended_owner: input.structural_type,
        lease_owner: lease_owner_id,
        result: result.id,
        leased: leased.id,
        leased_field: leased_field.id,
        mismatch: mismatch.id,
        mismatch_owner: owner_field.id,
        mismatch_permit: permit_field.id,
        anchor,
        anchor_identity,
        payload: *payload,
        reply: *reply,
    })
}

pub fn lease_get_shape(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    preparation: BoundaryMachineId,
) -> Result<LeaseGetShape, &'static str> {
    let checked = boundary
        .declaration
        .as_ref()
        .ok_or("lease get has no declaration")?;
    let (operation, name, entry_name, mutable_access) = match checked.execution {
        CheckedBoundaryExecution::OwnedActivation(ActivationOperation::LeaseGet) => (
            ActivationOperation::LeaseGet,
            "lease_get",
            "lease_get::entry",
            false,
        ),
        CheckedBoundaryExecution::OwnedActivation(ActivationOperation::LeaseGetMutable) => (
            ActivationOperation::LeaseGetMutable,
            "lease_get_mutable",
            "lease_get_mutable::entry",
            true,
        ),
        _ => return Err("not a lease get operation"),
    };
    check_common_lease_boundary(module, boundary, operation, name, entry_name)?;
    let declaration = module
        .boundary_machine(preparation)
        .ok_or("lease get has no originating preparation")?;
    let prepared = prepare_shape(module, declaration)?;
    if !same_preparation(module, boundary, declaration) {
        return Err("lease get selects a different worker or storage plan");
    }
    let source = &checked.source;
    let closed = source
        .specialization
        .as_ref()
        .ok_or("lease get has no specialization")?;
    let text = |id| {
        module
            .identities
            .text(id)
            .filter(|name| !name.is_empty())
            .ok_or("lease get has an unresolved binder")
    };
    let (args, out, mode, mode_text, payload, reply, identity, plan) = if mutable_access {
        let [
            Arg::Type(args),
            Arg::Type(out),
            Arg::Type(payload),
            Arg::Type(reply),
            Arg::Machine { identity, .. },
            Arg::Const(plan),
        ] = checked.method_arguments.as_slice()
        else {
            return Err("get_mutable lost its closed type arguments");
        };
        (
            *args,
            *out,
            LeaseMode::Mutable,
            None,
            *payload,
            *reply,
            *identity,
            *plan,
        )
    } else {
        let [
            Arg::Type(args),
            Arg::Type(out),
            Arg::Type(mode_id),
            Arg::Type(payload),
            Arg::Type(reply),
            Arg::Machine { identity, .. },
            Arg::Const(plan),
        ] = checked.method_arguments.as_slice()
        else {
            return Err("get lost its closed type arguments");
        };
        let mode_str = text(*mode_id)?;
        let mode = LeaseMode::from_type_identity(mode_str)
            .ok_or("SuspensionLease::get mode must be SharedLease or MutableLease")?;
        (
            *args,
            *out,
            mode,
            Some(mode_str),
            *payload,
            *reply,
            *identity,
            *plan,
        )
    };
    let [lease_param] = boundary.structural_parameters.as_slice() else {
        return Err("lease get requires one borrowed SuspensionLease parameter");
    };
    let expected_access = if mutable_access {
        StructuralAccess::MutableBorrow
    } else {
        StructuralAccess::SharedBorrow
    };
    if !boundary.scalar_parameters.is_empty()
        || boundary.parameter_order != [BoundaryParameterKind::Structural]
        || lease_param.position != 0
        || lease_param.access != expected_access
        || !lease_param.qualifications.is_empty()
        || !lease_param.projected_qualifications.is_empty()
        || !lease_param.additional_input_qualifications.is_empty()
    {
        return Err("lease get parameter mode is invalid");
    }
    let ready_type = module
        .structural_type(prepared.owner_type)
        .ok_or("preparation lost its ready owner")?;
    let lease_type = module
        .structural_type(lease_param.structural_type)
        .ok_or("lease get parameter type is absent")?;
    let BoundaryMachineResult::Structural(output) = &boundary.result else {
        return Err("lease get must return a structural reference");
    };
    let result_type = module
        .structural_type(output.structural_type)
        .ok_or("lease get result type is absent")?;
    let StructuralTypeShape::Reference { referent, access } = result_type.shape else {
        return Err("lease get must return a reference to the published payload");
    };
    if access != expected_access
        || !output.qualifications.is_empty()
        || !output.projected_qualifications.is_empty()
    {
        return Err("lease get result reference access or qualifications are invalid");
    }
    let exact_payload = text(payload)?;
    let exact_reply = text(reply)?;
    let declared_payload = schema_reference_payload(text(source.result_type)?, mutable_access, 0)
        .ok_or("lease get declared result is not a reference in region 0")?;
    let lease_operands = operands(module, lease_type, "SuspensionLease")?;
    let declared_reply = match lease_operands.as_slice() {
        [_, _, _, _, rep, _, _] | [_, _, _, _, _, rep, _, _] | [_, _, _, _, _, _, rep, _, _] => {
            *rep
        }
        _ => return Err("lease get carrier lost its reply operand"),
    };
    let mut type_arguments = [""; 5];
    let argument_count = if let Some(mode_value) = mode_text {
        type_arguments = [
            text(args)?,
            text(out)?,
            mode_value,
            declared_payload,
            declared_reply,
        ];
        5
    } else {
        type_arguments[0] = text(args)?;
        type_arguments[1] = text(out)?;
        type_arguments[2] = declared_payload;
        type_arguments[3] = declared_reply;
        4
    };
    let application = worker_application_commitment(
        text(closed.template_callable)?,
        &type_arguments[..argument_count],
        text(identity)?,
        text(plan)?,
    )?;
    let expected_commitment = reply_application_commitment(
        reply_application_commitment(application, declared_payload, exact_payload)?,
        declared_reply,
        exact_reply,
    )?;
    if expected_commitment != closed.commitment {
        return Err("lease get differs from its checked specialization");
    }
    check_lease_carrier(
        module,
        lease_type,
        ready_type,
        mode,
        declared_payload,
        declared_reply,
    )?;
    let referent_type = module
        .structural_type(referent)
        .ok_or("lease get referent type is absent")?;
    if module.identities.text(referent_type.identity)
        != Some(stored_reply(declared_payload).as_ref())
    {
        return Err("lease get referent differs from the published payload type");
    }
    Ok(LeaseGetShape {
        selected: prepared.selected,
        mode,
        mutable_access,
        lease_owner: lease_param.structural_type,
        result_reference: output.structural_type,
        payload,
        reply,
    })
}

fn reply_param_matches(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    reply: &str,
) -> bool {
    use BoundaryParameterKind::{Scalar, Structural};
    match (
        boundary.parameter_order.as_slice(),
        boundary.scalar_parameters.as_slice(),
        boundary.structural_parameters.as_slice(),
    ) {
        ([Structural, Scalar], [value], [_]) => scalar_identity(*value).as_deref() == Some(reply),
        ([Structural, Structural], [], [_, value]) => {
            value.position == 1
                && value.access == StructuralAccess::Owned
                && module
                    .structural_type(value.structural_type)
                    .is_some_and(|ty| {
                        ty.multiplicity == value.multiplicity
                            && module.identities.text(ty.identity)
                                == Some(stored_reply(reply).as_ref())
                    })
        }
        _ => false,
    }
}

pub fn resume_lease_shape(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    preparation: BoundaryMachineId,
) -> Result<ResumeLeaseShape, &'static str> {
    check_common_lease_boundary(
        module,
        boundary,
        ActivationOperation::ResumeLease,
        "resume_lease",
        "resume_lease::entry",
    )?;
    let declaration = module
        .boundary_machine(preparation)
        .ok_or("SuspensionLease::resume has no originating preparation")?;
    let prepared = prepare_shape(module, declaration)?;
    if !same_preparation(module, boundary, declaration) {
        return Err("SuspensionLease::resume selects a different worker or storage plan");
    }
    let checked = boundary
        .declaration
        .as_ref()
        .ok_or("SuspensionLease::resume has no checked signature")?;
    let source = &checked.source;
    let closed = source
        .specialization
        .as_ref()
        .ok_or("SuspensionLease::resume has no specialization")?;
    let [
        Arg::Type(args),
        Arg::Type(out),
        Arg::Type(mode_id),
        Arg::Type(payload),
        Arg::Type(reply),
        Arg::Machine { identity, .. },
        Arg::Const(plan),
    ] = checked.method_arguments.as_slice()
    else {
        return Err("SuspensionLease::resume lost its closed type arguments");
    };
    let text = |id| {
        module
            .identities
            .text(id)
            .filter(|name| !name.is_empty())
            .ok_or("SuspensionLease::resume has an unresolved binder")
    };
    let mode_text = text(*mode_id)?;
    let mode = LeaseMode::from_type_identity(mode_text)
        .ok_or("SuspensionLease::resume mode must be SharedLease or MutableLease")?;
    let exact_payload = text(*payload)?;
    let exact_reply = text(*reply)?;
    let [_declared_lease, declared_reply_id] = source.parameter_types.as_slice() else {
        return Err("SuspensionLease::resume needs lease and reply value");
    };
    let declared_reply = text(*declared_reply_id)?;
    let [lease_param, ..] = boundary.structural_parameters.as_slice() else {
        return Err("SuspensionLease::resume must consume the linear lease");
    };
    if lease_param.position != 0
        || lease_param.access != StructuralAccess::Owned
        || lease_param.multiplicity != StructuralMultiplicity::Linear
        || !lease_param.qualifications.is_empty()
        || !lease_param.projected_qualifications.is_empty()
        || !lease_param.additional_input_qualifications.is_empty()
        || !reply_param_matches(module, boundary, declared_reply)
    {
        return Err("SuspensionLease::resume has invalid lease or reply parameter");
    }
    let ready_type = module
        .structural_type(prepared.owner_type)
        .ok_or("preparation lost its ready owner")?;
    let lease_type = module
        .structural_type(lease_param.structural_type)
        .ok_or("SuspensionLease::resume lease type is absent")?;
    let lease_operands = operands(module, lease_type, "SuspensionLease")?;
    let declared_payload = match lease_operands.as_slice() {
        [_, _, _, pay, _, _, _] | [_, _, _, _, pay, _, _, _] | [_, _, _, _, _, pay, _, _, _] => {
            *pay
        }
        _ => return Err("SuspensionLease::resume carrier lost its payload operand"),
    };
    let application = worker_application_commitment(
        text(closed.template_callable)?,
        &[
            text(*args)?,
            text(*out)?,
            mode_text,
            declared_payload,
            declared_reply,
        ],
        text(*identity)?,
        text(*plan)?,
    )?;
    let expected_commitment = reply_application_commitment(
        reply_application_commitment(application, declared_payload, exact_payload)?,
        declared_reply,
        exact_reply,
    )?;
    if expected_commitment != closed.commitment {
        return Err("SuspensionLease::resume differs from its checked specialization");
    }
    check_lease_carrier(
        module,
        lease_type,
        ready_type,
        mode,
        declared_payload,
        declared_reply,
    )?;
    let BoundaryMachineResult::Structural(output) = &boundary.result else {
        return Err("SuspensionLease::resume must return ReadyActivation");
    };
    if output.structural_type != prepared.owner_type
        || output.multiplicity != StructuralMultiplicity::Linear
        || !output.qualifications.is_empty()
        || !output.projected_qualifications.is_empty()
    {
        return Err("SuspensionLease::resume must return the exact linear ReadyActivation");
    }
    let _ = field_matches_carrier;
    Ok(ResumeLeaseShape {
        selected: prepared.selected,
        mode,
        lease_owner: lease_param.structural_type,
        ready_owner: prepared.owner_type,
        payload: *payload,
        reply: *reply,
    })
}
