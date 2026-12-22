// Support module for `program_entry` that validates a nominated entry machine's
// checked formals and linear claims against its target slot's visible arrival contract.

use calling_conventions::terminal_layout::NativeGeometry;
use program_entry_contracts::{
    ProgramEntryExtentValueLayout, ProgramEntryVisibleParameterSignature,
    SelectedProgramEntrySignature,
};
use terminal_psi::{
    BoundaryParameterKind, CheckedMachineDeclaration, StructuralTypeDeclaration, TerminalMachine,
    TerminalModule,
};

pub(super) fn from_terminal(
    module: &TerminalModule,
    machine: &TerminalMachine,
    checked: &CheckedMachineDeclaration,
    slot: target::ProgramEntrySlotDeclaration,
) -> Result<Vec<ProgramEntryVisibleParameterSignature>, String> {
    let entry = machine
        .blocks
        .iter()
        .find(|block| block.id == machine.entry)
        .ok_or("the selected entry has no entry block")?;
    if !machine.parameters.is_empty()
        || !entry.parameters.is_empty()
        || !entry.structural_parameters.is_empty()
        || !entry.erased_scalar_formals.is_empty()
        || !entry.erased_proof_formals.is_empty()
    {
        return Err("the selected entry exposes additional arguments outside its slot".into());
    }
    if slot.visible_parameters.is_empty() {
        if !machine.structural_parameters.is_empty()
            || !machine.parameter_order.is_empty()
            || !checked.parameter_types.is_empty()
        {
            return Err(
                "the selected hosted entry exposes arguments its slot does not provide".into(),
            );
        }
        return Ok(Vec::new());
    }
    let contract = module.program_entry_contract(slot.owner.target_name())?;
    if contract.entry != machine.id {
        return Err(
            "the selected storage entry differs from the installed target nomination".into(),
        );
    }
    let schema = module.service_schema(contract.schema_declaration, contract.schema_application)?;
    let surface = &schema.surface;
    let method = surface.entry_requirement(slot.semantic_arrival_requirement)?;
    let ids = &module.identities;
    if service_surface::declared_type_signature(
        checked
            .parameter_types
            .iter()
            .map(|ty| ids.text(*ty).unwrap_or_default()),
        ids.text(checked.result_type).unwrap_or_default(),
    )? != method.declared_type_signature
    {
        return Err(
            "storage entry declared types differ from the installed arrival requirement".into(),
        );
    }
    let arguments = slot.visible_parameters;
    let parameters = &machine.structural_parameters;
    // Linux CLI entries receive one shared borrow of a slice of read-only byte
    // slices (`&[&[u8]]`), passed as a 16-byte `(ptr, len)` descriptor.
    if slot.schema == target::ProgramEntrySchema::LinuxCliApplication {
        let [parameter] = parameters.as_slice() else {
            return Err("Linux CLI entry must receive one argument list".into());
        };
        if machine.parameter_order != [BoundaryParameterKind::Structural]
            || checked.parameter_types.len() != 1
            || parameter.access != terminal_psi::StructuralAccess::SharedBorrow
            || method.has_result
            || !method.entry_claims.is_empty()
            || !machine.entry_claims.is_empty()
        {
            return Err("Linux CLI entry requires a shared list and returns Unit".into());
        }
        let Some(terminal_psi::StructuralTypeShape::ElementView {
            element,
            access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
        }) = module
            .structural_type(parameter.structural_type)
            .map(|carrier| &carrier.shape)
        else {
            return Err("Linux CLI entry requires a shared slice argument".into());
        };
        if !module
            .structural_type(*element)
            .is_some_and(|carrier| carrier.shape.is_shared_readable_byte_view())
        {
            return Err("Linux CLI entry requires read-only byte slices as its elements".into());
        }
        return Ok(vec![SelectedProgramEntrySignature::physical_parameter(
            program_entry_contracts::ProgramStorageEntryRootRole::ProcessArguments,
            0,
            checked.parameter_types[0],
            calling_conventions::ValueShape::integer(16, 8),
            false,
            false,
        )]);
    }
    // UEFI physical images receive an owned 8-byte `EfiBootSession` with a
    // whole-parameter linear claim on param 0, plus a shared `@EfiSystemTable`.
    if slot.schema == target::ProgramEntrySchema::UefiPhysicalImage {
        // Remaining storage-entry slots require one distinct whole-place linear
        // `Extent` grant per visible argument, verified against `ProgramStorageGrant`.
        if parameters.len() != arguments.len()
            || machine.parameter_order.len() != arguments.len()
            || machine
                .parameter_order
                .iter()
                .any(|kind| *kind != BoundaryParameterKind::Structural)
            || checked.parameter_types.len() != arguments.len()
        {
            return Err(format!(
                "UEFI physical entry has unexpected parameter shape (structural={}, order={}, checked={})",
                parameters.len(),
                machine.parameter_order.len(),
                checked.parameter_types.len(),
            ));
        }
        if !method.has_result {
            return Err("UEFI physical entry contract must declare a return value".into());
        }
        if !method.entry_claims.is_empty() {
            return Err(
                "UEFI physical entry contract unexpectedly declares routed method claims".into(),
            );
        }
        let [session_claim] = machine.entry_claims.as_slice() else {
            return Err(format!(
                "UEFI physical entry expects exactly one whole linear claim for EfiBootSession, found {}",
                machine.entry_claims.len()
            ));
        };
        if !session_claim.path.is_empty() || session_claim.input != parameters[0].place {
            return Err(
                "UEFI physical entry linear claim must belong to whole parameter 0 (EfiBootSession)"
                    .into(),
            );
        }
        let geometry = NativeGeometry::new(&module.types.structural_types)
            .map_err(|error| format!("UEFI physical entry has invalid type geometry: {error:?}"))?;
        let word = calling_conventions::ValueShape::integer(8, 8);
        let mut signature = Vec::with_capacity(arguments.len());
        for (ordinal, (argument, parameter)) in arguments.iter().zip(parameters).enumerate() {
            match argument.role {
                program_entry_contracts::ProgramStorageEntryRootRole::EfiBootSession => {
                    if parameter.access != terminal_psi::StructuralAccess::Owned {
                        return Err(
                            "UEFI physical entry parameter 0 must accept owned EfiBootSession"
                                .into(),
                        );
                    }
                    let shape = geometry.shape(parameter.structural_type).map_err(|error| {
                        format!("UEFI physical entry session has invalid geometry: {error:?}")
                    })?;
                    if shape.byte_size != 8 || shape.alignment != 8 {
                        return Err(
                            "UEFI physical entry EfiBootSession must be one 8-byte x86-64 word"
                                .into(),
                        );
                    }
                }
                program_entry_contracts::ProgramStorageEntryRootRole::EfiSystemTable => {
                    if parameter.access != terminal_psi::StructuralAccess::SharedBorrow {
                        return Err(
                            "UEFI physical entry parameter 1 must borrow @EfiSystemTable".into(),
                        );
                    }
                }
                program_entry_contracts::ProgramStorageEntryRootRole::Image
                | program_entry_contracts::ProgramStorageEntryRootRole::InitialStorage
                | program_entry_contracts::ProgramStorageEntryRootRole::ProcessArguments => {
                    return Err("UEFI physical entry declared an unsupported parameter role".into());
                }
            }
            signature.push(SelectedProgramEntrySignature::physical_parameter(
                argument.role,
                ordinal,
                checked.parameter_types[ordinal],
                word,
                false,
                false,
            ));
        }
        return Ok(signature);
    }
    // Remaining storage-entry slots (`uefi_x86_64::ProgramEntry`) require one
    // distinct whole-place linear `AcquiredRegion` carrier per visible argument.
    if parameters.len() != arguments.len()
        || machine.parameter_order.len() != arguments.len()
        || machine
            .parameter_order
            .iter()
            .any(|kind| *kind != BoundaryParameterKind::Structural)
        || checked.parameter_types.len() != arguments.len()
        || method.has_result
        || machine.entry_claims.len() != arguments.len()
        || !method.entry_claims.is_empty()
    {
        return Err("storage entry has extra or missing parameters or claims".into());
    }
    let mut places = Vec::with_capacity(machine.entry_claims.len());
    let mut claim_ids = Vec::with_capacity(machine.entry_claims.len());
    for claim in &machine.entry_claims {
        let is_region_field = matches!(
            claim.path.as_slice(),
            [terminal_psi::StructuralPathSegment::Field(field)]
                if module.identities.text(*field) == Some("region")
        );
        if !is_region_field {
            return Err(
                "storage entry requires a distinct `region` claim for each argument".into(),
            );
        }
        places.push(claim.input);
        claim_ids.push(claim.claim);
    }
    if places.len() > 1 {
        places.sort_unstable();
        claim_ids.sort_unstable();
        if places.windows(2).any(|pair| pair[0] == pair[1])
            || claim_ids.windows(2).any(|pair| pair[0] == pair[1])
        {
            return Err(
                "storage entry requires a distinct `region` claim for each argument".into(),
            );
        }
    }
    let geometry = NativeGeometry::new(&module.types.structural_types)
        .map_err(|error| format!("storage entry has invalid type geometry: {error:?}"))?;
    let mut matched_places = vec![false; places.len()];
    let mut signature = Vec::with_capacity(arguments.len());
    for (ordinal, (argument, parameter)) in arguments.iter().zip(parameters).enumerate() {
        let Ok(place_slot) = places.binary_search(&parameter.place) else {
            return Err("storage entry parameter lacks its own whole claim".into());
        };
        if matched_places[place_slot] {
            return Err("storage entry parameter lacks its own whole claim".into());
        }
        matched_places[place_slot] = true;
        let carrier = module
            .structural_type(parameter.structural_type)
            .ok_or("storage entry lost its structural parameter declaration")?;
        if parameter.position as usize != ordinal
            || parameter.access != terminal_psi::StructuralAccess::Owned
            || parameter.multiplicity != terminal_psi::StructuralMultiplicity::Linear
            || carrier.multiplicity != terminal_psi::StructuralMultiplicity::Linear
        {
            return Err(format!(
                "storage entry parameter {ordinal} must carry an owned linear AcquiredRegion"
            ));
        }
        let layout = acquired_region_layout(module, &geometry, carrier)?;
        signature.push(SelectedProgramEntrySignature::visible_parameter(
            argument.role,
            ordinal,
            checked.parameter_types[ordinal],
            layout.shape(),
            layout,
            false,
            false,
        ));
    }
    Ok(signature)
}

fn acquired_region_layout(
    module: &TerminalModule,
    geometry: &NativeGeometry<'_>,
    carrier: &StructuralTypeDeclaration,
) -> Result<ProgramEntryExtentValueLayout, String> {
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
    let terminal_psi::StructuralTypeShape::Record { fields, .. } = &carrier.shape else {
        return Err("storage entry requires an AcquiredRegion record".into());
    };
    let mut base_field = None;
    let mut length_field = None;
    let mut has_erased_region = false;
    let address_ty = IntegerType::address(64).map_err(|_| "address(64) unavailable")?;
    let length_ty = IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| "u64 unavailable")?;
    for field in fields {
        let name = module.identities.text(field.identity);
        if field.relevance.is_erased() {
            continue;
        }
        match name {
            Some("base")
                if field.field_type
                    == terminal_psi::StructuralFieldType::Scalar(ScalarType::Integer(
                        address_ty,
                    )) =>
            {
                base_field = Some(field);
            }
            Some("length")
                if field.field_type
                    == terminal_psi::StructuralFieldType::Scalar(ScalarType::Integer(
                        length_ty,
                    )) =>
            {
                length_field = Some(field);
            }
            Some("region") => {
                let terminal_psi::StructuralFieldType::Structural(region_ty) = field.field_type
                else {
                    return Err(
                        "storage entry AcquiredRegion `region` field must be structural".into(),
                    );
                };
                let region_carrier = module
                    .structural_type(region_ty)
                    .ok_or("storage entry AcquiredRegion lost its backing Region type")?;
                if !region_carrier.owns_linear_claim
                    || region_carrier.multiplicity != terminal_psi::StructuralMultiplicity::Linear
                {
                    return Err(
                        "storage entry AcquiredRegion `region` field must own a linear claim"
                            .into(),
                    );
                }
                let region_shape = geometry
                    .shape(region_ty)
                    .map_err(|error| format!("storage entry Region geometry invalid: {error:?}"))?;
                if region_shape.byte_size != 0 {
                    return Err(
                        "storage entry AcquiredRegion `region` field must occupy zero runtime bytes"
                            .into(),
                    );
                }
                has_erased_region = true;
            }
            Some("ticket") => {
                if let terminal_psi::StructuralFieldType::Structural(ticket_ty) = field.field_type {
                    let ticket_shape = geometry.shape(ticket_ty).map_err(|error| {
                        format!("storage entry ticket geometry invalid: {error:?}")
                    })?;
                    if ticket_shape.byte_size != 0 {
                        return Err(
                            "storage entry AcquiredRegion `ticket` field must occupy zero runtime bytes"
                                .into(),
                        );
                    }
                } else {
                    return Err(
                        "storage entry AcquiredRegion `ticket` field must be a zero-byte structural ticket"
                            .into(),
                    );
                }
            }
            _ => {
                return Err(
                    "storage entry AcquiredRegion has unexpected runtime field layout".into(),
                );
            }
        }
    }
    let (Some(base), Some(length)) = (base_field, length_field) else {
        return Err("storage entry AcquiredRegion lost its address base or unsigned length".into());
    };
    if !has_erased_region {
        return Err("storage entry AcquiredRegion lost its erased backing Region field".into());
    }
    let geometry_error =
        |error| format!("storage entry AcquiredRegion has invalid geometry: {error:?}");
    let base = geometry
        .field_placement(base, carrier.id, 0)
        .map_err(geometry_error)?;
    let after_base = base
        .byte_offset
        .checked_add(base.shape.byte_size)
        .ok_or("AcquiredRegion base field position overflows")?;
    let length = geometry
        .field_placement(length, carrier.id, after_base)
        .map_err(geometry_error)?;
    ProgramEntryExtentValueLayout::from_checked_record(
        base.byte_offset
            .try_into()
            .map_err(|_| "AcquiredRegion base offset exceeds entry ABI")?,
        base.shape,
        length
            .byte_offset
            .try_into()
            .map_err(|_| "AcquiredRegion length offset exceeds entry ABI")?,
        length.shape,
        geometry.shape(carrier.id).map_err(geometry_error)?,
    )
}
