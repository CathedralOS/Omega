// Validates `calling_signatures`, `calling_abi_signatures` (including callback backing and
// telescope formal/binder ordering), service schemas, entry contracts, provider selections and
// exports, and calling-policy requests.

use crate::codec_error::{CodecError, malformed};
use terminal_psi::{
    BoundaryMachineResult, BoundaryParameterKind, CallingSignatureTelescope, StructuralAccess,
    StructuralTypeShape, TerminalModule,
};

pub(crate) fn validate(module: &TerminalModule) -> Result<(), CodecError> {
    validate_census(module)?;
    super::super::super::super::wire::require_increasing(
        module
            .interfaces
            .calling_signatures
            .iter()
            .map(|row| row.boundary),
        "calling signatures by boundary declaration",
    )?;
    for binding in &module.interfaces.calling_signatures {
        let boundary = module.boundary_machine(binding.boundary).ok_or(
            CodecError::MalformedStructuralFoundation("calling signature lost its exact boundary"),
        )?;
        if boundary.declaration.is_none() {
            return malformed("calling signature lacks its checked declaration");
        }
        let application = match &binding.application {
            Ok(application) => *application,
            Err(reason) if !reason.is_empty() => continue,
            Err(_) => return malformed("calling signature has an empty deferred refusal"),
        };
        let declaration = module.calling_abi_signature(application).ok_or(
            CodecError::MalformedStructuralFoundation(
                "calling signature lost its declaration ABI application",
            ),
        )?;
        let Ok(storage) = &declaration.storage else {
            continue;
        };
        if storage.parameters.len() != boundary.parameter_order.len() {
            return malformed("calling telescope differs from its exact boundary parameter roster");
        }
        let mut scalars = boundary.scalar_parameters.iter();
        let mut structural = boundary.structural_parameters.iter();
        for (kind, formal) in boundary.parameter_order.iter().zip(&storage.parameters) {
            match kind {
                BoundaryParameterKind::Scalar => {
                    let scalar =
                        scalars
                            .next()
                            .ok_or(CodecError::MalformedStructuralFoundation(
                                "calling signature lost a scalar formal",
                            ))?;
                    if *scalar == semantic_vocabulary::ScalarType::UnsizedBoolean {
                        return malformed("calling signature requires an explicit Boolean width");
                    }
                    if formal.access != StructuralAccess::Owned
                        || !matches!(module.structural_type(formal.structural_type).map(|row| &row.shape), Some(StructuralTypeShape::PrimitiveScalar(actual)) if actual == scalar)
                    {
                        return malformed("calling signature substitutes a scalar carrier");
                    }
                }
                BoundaryParameterKind::Structural => {
                    let parameter =
                        structural
                            .next()
                            .ok_or(CodecError::MalformedStructuralFoundation(
                                "calling signature lost a structural formal",
                            ))?;
                    if formal.structural_type != parameter.structural_type
                        || formal.access != parameter.access
                    {
                        return malformed(
                            "calling signature substitutes a structural carrier or access",
                        );
                    }
                }
            }
        }
        match (&boundary.result, storage.result) {
            (BoundaryMachineResult::Unit, None) => {}
            (BoundaryMachineResult::Scalar(result), _)
                if result.scalar_type == semantic_vocabulary::ScalarType::UnsizedBoolean =>
            {
                return malformed("calling signature requires an explicit Boolean width");
            }
            (BoundaryMachineResult::Scalar(result), Some(identity)) if matches!(module.structural_type(identity).map(|row| &row.shape), Some(StructuralTypeShape::PrimitiveScalar(actual)) if *actual == result.scalar_type) =>
                {}
            (BoundaryMachineResult::Structural(result), Some(identity))
                if identity == result.structural_type => {}
            _ => {
                return malformed("calling signature substitutes its exact result carrier");
            }
        }
    }
    Ok(())
}

fn validate_census(module: &TerminalModule) -> Result<(), CodecError> {
    super::super::super::super::wire::require_increasing(
        module
            .interfaces
            .calling_abi_signatures
            .iter()
            .map(|row| row.id),
        "declaration ABI applications",
    )?;
    let mut operands = Vec::new();
    for row in &module.interfaces.calling_abi_signatures {
        if row
            .physical_owner
            .as_ref()
            .is_err_and(|reason| reason.is_empty())
        {
            return malformed("declaration ABI has an empty physical-owner refusal");
        }
        let requirement = module
            .identities
            .text(row.requirement_identity)
            .filter(|text| !text.is_empty())
            .ok_or(CodecError::MalformedStructuralFoundation(
                "declaration ABI lost its exact requirement identity",
            ))?;
        let application = module.identities.text(row.declaring_application).ok_or(
            CodecError::MalformedStructuralFoundation(
                "declaration ABI lost its declaring application",
            ),
        )?;
        if row
            .operands
            .windows(2)
            .any(|pair| pair[0].ordinal >= pair[1].ordinal)
        {
            return malformed(
                "declaration ABI application key differs from its complete static operands",
            );
        }
        operands.clear();
        operands.reserve(row.operands.len());
        for operand in &row.operands {
            let identity = module
                .identities
                .text(operand.identity)
                .filter(|text| !text.is_empty())
                .ok_or(CodecError::MalformedStructuralFoundation(
                    "declaration ABI lost a static operand",
                ))?;
            operands.push((operand.ordinal, operand.kind, identity));
        }
        if semantic_vocabulary::CallingSignatureId::for_application(
            requirement,
            application,
            operands.iter().copied(),
        ) != row.id
        {
            return malformed(
                "declaration ABI application key differs from its complete static operands",
            );
        }
        for (ordinal, formal) in row.formals.iter().enumerate() {
            if usize::try_from(formal.ordinal).ok() != Some(ordinal)
                || formal.callback.is_some()
                    && formal.kind != semantic_vocabulary::CallingOperandKind::Machine
            {
                return malformed(
                    "declaration ABI generic formal roster is not declaration ordered",
                );
            }
        }
        let storage = match &row.storage {
            Ok(storage) => storage,
            Err(reason) if !reason.is_empty() => continue,
            Err(_) => return malformed("declaration ABI has an empty deferred refusal"),
        };
        if application.is_empty()
            || storage.parameters.len() != storage.telescope.parameters.len()
            || storage
                .result
                .is_some_and(|identity| module.structural_type(identity).is_none())
        {
            return malformed("declaration ABI storage lost an exact type or formal");
        }
        for parameter in &storage.parameters {
            // Complete structural types must supply themselves as `callback_backing`; only a
            // borrowed foreign `abstract_opaque` referent is allowed to omit it.
            let backing = parameter.structural_type;
            if module.structural_type(backing).is_some() {
                if parameter.callback_backing != Some(backing) {
                    return malformed(
                        "declaration ABI substitutes or omits its complete callback backing",
                    );
                }
            } else {
                if parameter.access == StructuralAccess::Owned
                    || parameter.callback_backing.is_some()
                    || module.foreign_reference_descriptor(backing).is_none()
                {
                    return malformed("declaration ABI storage lost an exact type or formal");
                }
                if !module
                    .types
                    .structural_referents
                    .iter()
                    .any(|row| row.id == backing && row.abstract_opaque)
                {
                    return malformed(
                        "declaration ABI substitutes or omits its complete callback backing",
                    );
                }
            }
        }
        if !row
            .formals
            .iter()
            .filter(|formal| formal.callback.is_none())
            .map(|formal| (formal.ordinal, formal.kind))
            .eq(row
                .operands
                .iter()
                .map(|actual| (actual.ordinal, actual.kind)))
        {
            return malformed("declaration ABI omits or substitutes a non-callback static operand");
        }
        for (machine_ordinal, formal) in row
            .formals
            .iter()
            .filter(|formal| formal.kind == semantic_vocabulary::CallingOperandKind::Machine)
            .enumerate()
        {
            let Some(callback) = formal.callback else {
                continue;
            };
            let mut matched = 0usize;
            let mut wrong_ordinal = false;
            for binder in &storage.telescope.binders {
                if binder.binder == callback {
                    matched += 1;
                    if usize::try_from(binder.static_machine_ordinal).ok() != Some(machine_ordinal)
                    {
                        wrong_ordinal = true;
                    }
                }
            }
            if matched != 1 {
                return malformed(
                    "declaration ABI generic callback formal lost its universal binder",
                );
            }
            if wrong_ordinal {
                return malformed(
                    "declaration ABI callback binder has the wrong declared machine ordinal",
                );
            }
        }
        for binder in &storage.telescope.binders {
            if row
                .formals
                .iter()
                .filter(|formal| formal.callback == Some(binder.binder))
                .count()
                != 1
            {
                return malformed(
                    "declaration ABI callback binder lost its declared generic formal",
                );
            }
        }
        validate_telescope(module, &storage.telescope)?;
    }
    for row in &module.interfaces.service_schemas {
        module
            .service_schema(row.declaration, row.application)
            .map_err(|_| {
                CodecError::MalformedStructuralFoundation("invalid canonical service schema")
            })?;
    }
    for row in &module.interfaces.program_entry_contracts {
        if row.target.is_empty() {
            return malformed("entry contract has an empty target");
        }
        module.program_entry_contract(&row.target).map_err(|_| {
            CodecError::MalformedStructuralFoundation("invalid canonical program entry contract")
        })?;
    }
    for row in &module.interfaces.provider_selections {
        if row.target.is_empty() {
            return malformed("selected provider has an empty target");
        }
        module
            .provider_selection(&row.target, row.schema_declaration, row.schema_application)
            .map_err(|_| {
                CodecError::MalformedStructuralFoundation("invalid canonical provider selection")
            })?;
    }
    for row in &module.interfaces.provider_exports {
        row.check_member_contracts(module, |id, method| {
            let boundary = module
                .boundary_machine(id)
                .ok_or("unknown exported boundary")?;
            terminal_semantics::validate_boundary_memberships(module, boundary, method)
                .map_err(|_| "exported method changes its requirement's domain membership")
        })
        .map_err(CodecError::MalformedStructuralFoundation)?;
    }
    for request in &module.interfaces.calling_policy_requests {
        match &request.declaration {
            Ok(identity)
                if module
                    .identities
                    .text(*identity)
                    .is_some_and(|text| !text.is_empty()) => {}
            Err(reason) if !reason.is_empty() => {}
            _ => {
                return malformed(
                    "calling policy request lost its exact declaring owner or refusal",
                );
            }
        }
        let instances = match &request.instances {
            Ok(instances) => instances,
            Err(reasons)
                if !reasons.is_empty() && reasons.iter().all(|reason| !reason.is_empty()) =>
            {
                continue;
            }
            Err(_) => {
                return malformed("calling policy request has an empty deferred refusal");
            }
        };
        for instance in instances {
            match &instance.policy_declaration {
                Ok(declaration)
                    if module
                        .scalars
                        .scalar_applications
                        .proof_scope
                        .declaration(*declaration)
                        .is_some() =>
                {
                    if let Ok(callable) = instance.policy
                        && module
                            .scalars
                            .scalar_applications
                            .proof_scope
                            .callable_declaration(callable)
                            != Some(*declaration)
                    {
                        return malformed(
                            "calling policy executable differs from its checked declaration",
                        );
                    }
                }
                Err(reason) if !reason.is_empty() => {}
                _ => {
                    return malformed(
                        "calling policy instance lost its checked declaration or refusal",
                    );
                }
            }
            if !module
                .identities
                .text(instance.declaring_application)
                .is_some_and(|text| !text.is_empty())
            {
                return malformed("calling policy instance lost its exact application");
            }
            match instance.policy {
                Ok(terminal_psi::TargetMachineCallable::Machine(identity))
                    if module.machine(identity).is_some() => {}
                Ok(terminal_psi::TargetMachineCallable::Boundary(identity))
                    if module.boundary_machine(identity).is_some() => {}
                Err(ref reason) if !reason.is_empty() => {}
                _ => {
                    return malformed("calling policy instance lost its exact callable or refusal");
                }
            }
            match &instance.signatures {
                Ok(signatures)
                    if signatures
                        .iter()
                        .all(|identity| module.calling_abi_signature(*identity).is_some()) => {}
                Err(reason) if !reason.is_empty() => {}
                _ => {
                    return malformed(
                        "calling policy instance lost its ordered declaration ABI applications",
                    );
                }
            }
        }
    }
    Ok(())
}

fn validate_telescope(
    module: &TerminalModule,
    telescope: &CallingSignatureTelescope,
) -> Result<(), CodecError> {
    if telescope
        .parameters
        .windows(2)
        .any(|pair| pair[0].native_ordinal >= pair[1].native_ordinal)
        || telescope
            .binders
            .windows(2)
            .any(|pair| pair[0].static_machine_ordinal >= pair[1].static_machine_ordinal)
    {
        return malformed("calling telescope lost its authored formal or binder order");
    }
    for (ordinal, binder) in telescope.binders.iter().enumerate() {
        if telescope.binders[..ordinal]
            .iter()
            .any(|prior| prior.binder == binder.binder)
        {
            return malformed("calling telescope repeats a nominal callback binder");
        }
        let identity = module
            .identities
            .text(binder.requirement_identity)
            .filter(|text| !text.is_empty())
            .ok_or(CodecError::MalformedStructuralFoundation(
                "callback binder lost its requirement identity",
            ))?;
        if semantic_vocabulary::callback_requirement_id(identity) != binder.requirement {
            return malformed("callback binder substitutes another requirement identity");
        }
    }
    if telescope.direct_callbacks.is_empty() {
        for (ordinal, formal) in telescope.parameters.iter().enumerate() {
            if usize::try_from(formal.native_ordinal).ok() != Some(ordinal)
                || telescope.parameters[..ordinal]
                    .iter()
                    .any(|prior| prior.identity == formal.identity)
            {
                return malformed(
                    "calling telescope repeats or omits a native formal identity or position",
                );
            }
        }
        return Ok(());
    }
    let mut positions =
        Vec::with_capacity(telescope.parameters.len() + telescope.direct_callbacks.len());
    for formal in &telescope.parameters {
        positions.push((formal.native_ordinal, formal.identity));
    }
    for callback in &telescope.direct_callbacks {
        if !telescope.binders.iter().any(|binder| {
            binder.binder == callback.binder && binder.requirement == callback.requirement
        }) {
            return malformed("direct callback lost its exact nominal binder requirement");
        }
        positions.push((callback.native_ordinal, callback.identity));
    }
    positions.sort_unstable_by_key(|(position, _)| *position);
    for (ordinal, (position, identity)) in positions.iter().enumerate() {
        if usize::try_from(*position).ok() != Some(ordinal)
            || positions[..ordinal]
                .iter()
                .any(|(_, prior)| prior == identity)
        {
            return malformed(
                "calling telescope repeats or omits a native formal identity or position",
            );
        }
    }
    Ok(())
}

#[cfg(test)]
mod callback_backing_tests {
    use super::*;
    use semantic_vocabulary::{
        CallingAbiIdentity, CallingDeclarationOwner, NativeParameterId, StructuralTypeId,
    };
    use terminal_psi::{
        CallingAbiDeclaration, CallingAbiParameter, CallingAbiStorage, CallingRuntimeFormal,
        StructuralRecordStorage, StructuralReferentIdentity, StructuralTypeDeclaration,
        TerminalIdentityTableBuilder,
    };

    fn fixture() -> TerminalModule {
        let mut module = TerminalModule::declarations();
        let key = CallingAbiIdentity {
            requirement_identity: "Probe::inspect".into(),
            declaring_application: "Probe".into(),
            operands: Vec::new(),
        };
        let mut identities = TerminalIdentityTableBuilder::default();
        let requirement_identity = identities.intern(&key.requirement_identity);
        let declaring_application = identities.intern(&key.declaring_application);
        let identity = identities.intern("Carrier");
        module.identities = identities.build();
        for raw in [1, 2] {
            module
                .types
                .structural_types
                .push(StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralTypeId::new(raw).unwrap(),
                    identity,
                    quotient_carrier: None,
                    owns_linear_claim: false,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: true,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::Record {
                        fields: Vec::new(),
                        storage: StructuralRecordStorage::Packed,
                    },
                    scalar_restriction: None,
                    requires: Vec::new(),
                });
        }
        module
            .interfaces
            .calling_abi_signatures
            .push(CallingAbiDeclaration {
                id: key.id(),
                requirement_identity,
                declaring_application,
                operands: Vec::new(),
                formals: Vec::new(),
                default_eligible: true,
                physical_owner: Ok(CallingDeclarationOwner::BoundaryTrait),
                storage: Ok(CallingAbiStorage {
                    parameters: vec![CallingAbiParameter {
                        structural_type: StructuralTypeId::new(1).unwrap(),
                        callback_backing: Some(StructuralTypeId::new(1).unwrap()),
                        access: StructuralAccess::Owned,
                    }],
                    result: None,
                    telescope: CallingSignatureTelescope {
                        parameters: vec![CallingRuntimeFormal {
                            identity: NativeParameterId::new(1).unwrap(),
                            native_ordinal: 0,
                        }],
                        binders: Vec::new(),
                        direct_callbacks: Vec::new(),
                    },
                }),
            });
        module
    }

    #[test]
    fn complete_owned_and_borrowed_carriers_require_their_exact_callback_backing() {
        for access in [StructuralAccess::Owned, StructuralAccess::SharedBorrow] {
            let mut module = fixture();
            module.interfaces.calling_abi_signatures[0]
                .storage
                .as_mut()
                .unwrap()
                .parameters[0]
                .access = access;
            validate_census(&module).unwrap();
            for missing_or_substituted in [None, Some(StructuralTypeId::new(2).unwrap())] {
                module.interfaces.calling_abi_signatures[0]
                    .storage
                    .as_mut()
                    .unwrap()
                    .parameters[0]
                    .callback_backing = missing_or_substituted;
                assert_eq!(
                    validate_census(&module),
                    malformed("declaration ABI substitutes or omits its complete callback backing")
                );
            }
        }
    }

    #[test]
    fn only_an_abstract_borrowed_referent_can_omit_callback_backing() {
        let mut module = fixture();
        let referent = StructuralTypeId::new(3).unwrap();
        module
            .types
            .structural_referents
            .push(StructuralReferentIdentity {
                id: referent,
                identity: module.types.structural_types[0].identity,
                foreign_descriptor: true,
                abstract_opaque: true,
            });
        let parameter = &mut module.interfaces.calling_abi_signatures[0]
            .storage
            .as_mut()
            .unwrap()
            .parameters[0];
        parameter.structural_type = referent;
        parameter.callback_backing = None;
        parameter.access = StructuralAccess::SharedBorrow;
        validate_census(&module).unwrap();
        module.types.structural_referents[0].abstract_opaque = false;
        assert!(validate_census(&module).is_err());
        module.types.structural_referents[0].abstract_opaque = true;
        module.interfaces.calling_abi_signatures[0]
            .storage
            .as_mut()
            .unwrap()
            .parameters[0]
            .access = StructuralAccess::Owned;
        assert!(validate_census(&module).is_err());
    }
}
