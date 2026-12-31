// Host permissions cover the selected supply and every additional service
// in both the fixed reach and the published installation ceiling.
use calling_conventions::terminal_layout::NativeGeometry;
use calling_conventions::{CallSignature, ValueShape};
use language_core::bundled_files::BundledFile;
use language_core::core_vocabulary::{CoreVocabulary, CoreVocabularyCatalog};
use semantic_vocabulary::ServiceId;
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{TerminalImportSignature, TerminalProgram};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryParameterKind, ByteSequenceCarrier, StructuralAccess,
    StructuralTypeShape, TerminalModule,
};

use super::TerminalRuntimeError;
use crate::execution::TerminalNativeServiceDelegation;

pub(super) fn core_role(
    module: &TerminalModule,
    service: ServiceId,
    file: BundledFile,
) -> Option<CoreVocabulary> {
    // Psi authenticates the revision, declaration, application, and parent
    // before we ask the vocabulary for the role of the retained surface.
    if !module.is_core_operand_bounded_service(service) {
        return None;
    }
    let application = module.service(service)?.identity;
    let schema = module
        .interfaces
        .service_schemas
        .iter()
        .find(|schema| schema.application == application)?;
    let surface = &schema.surface;
    CoreVocabularyCatalog::classify_bundled(file, surface.identity_text(surface.trait_name))
}

pub(super) fn admit_services(
    module: &TerminalModule,
    declaration: &BoundaryMachineDeclaration,
    expected: Option<CoreVocabulary>,
) -> Result<(), TerminalRuntimeError> {
    let invalid =
        TerminalRuntimeError::InvalidProvision("system import has unsupported service reach");
    if !declaration.published_synchronous_entries.is_empty() {
        return Err(invalid);
    }
    let mut found = false;
    for service in declaration.reach_beyond_owning_supply() {
        let matches = match expected {
            Some(
                CoreVocabulary::ProcessArgumentsService
                | CoreVocabulary::StandardInputService
                | CoreVocabulary::StandardOutputService
                | CoreVocabulary::StandardErrorService,
            ) => core_role(module, service, BundledFile::CoreProcessAuthority) == expected,
            Some(CoreVocabulary::FilesystemService(kind)) => {
                module.core_filesystem_service(service) == Ok(kind)
            }
            Some(CoreVocabulary::WaitWakeService) => module
                .service(service)
                .is_some_and(|row| module.is_core_wait_wake_service(row)),
            _ => false,
        };
        if !matches {
            return Err(invalid);
        }
        found = true;
    }
    if found != expected.is_some() {
        return Err(invalid);
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(super) enum PlatformService {
    Gui,
    Network,
}

pub(super) fn is_platform_service_reach(
    module: &TerminalModule,
    service: ServiceId,
    platform: PlatformService,
) -> bool {
    match platform {
        PlatformService::Network => matches!(
            core_role(module, service, BundledFile::CoreNetworkAuthority),
            Some(CoreVocabulary::NetworkService(_))
        ),
        PlatformService::Gui => module.is_core_gui_platform_service(service),
    }
}

pub(super) fn admit_platform_services(
    module: &TerminalModule,
    declaration: &BoundaryMachineDeclaration,
    delegation: TerminalNativeServiceDelegation,
    platform: PlatformService,
) -> Result<(), TerminalRuntimeError> {
    if delegation != TerminalNativeServiceDelegation::MatchingHost {
        return Err(TerminalRuntimeError::InvalidProvision(
            "platform import requires explicit matching-host consent",
        ));
    }
    if !declaration.published_synchronous_entries.is_empty() {
        return Err(TerminalRuntimeError::InvalidProvision(
            "platform import cannot invoke guest entries",
        ));
    }
    for service in declaration.reach_beyond_owning_supply() {
        if !is_platform_service_reach(module, service, platform) {
            return Err(TerminalRuntimeError::InvalidProvision(
                "platform import lacks authority for additional service reach",
            ));
        }
    }
    Ok(())
}

// The platform adapters have already checked each operation's scalar types,
// borrowed storage, and owned aggregate records. Preserve the checked
// interleaving of both kinds and classify owned structural formals with the
// binding's target calling policy.
pub(super) fn admit_platform_call(
    program: &TerminalProgram,
    declaration: &BoundaryMachineDeclaration,
    binding: &NormalizedForeignCallBinding,
) -> Result<TerminalImportSignature, TerminalRuntimeError> {
    let invalid = super::unprovisioned("platform import has unsupported native geometry");
    let mut geometry: Option<NativeGeometry<'_>> = None;
    let mut scalars = declaration.scalar_parameters.iter();
    let mut storage = declaration.structural_parameters.iter();
    let mut parameters = Vec::with_capacity(declaration.parameter_order.len());
    for kind in &declaration.parameter_order {
        parameters.push(match kind {
            BoundaryParameterKind::Scalar => {
                ValueShape::for_scalar(*scalars.next().ok_or_else(invalid)?).ok_or_else(invalid)?
            }
            BoundaryParameterKind::Structural => {
                let formal = storage.next().ok_or_else(invalid)?;
                match formal.access {
                    StructuralAccess::Owned => {
                        let geometry = match &geometry {
                            Some(existing) => existing,
                            None => geometry.insert(
                                NativeGeometry::new(&program.module().types.structural_types)
                                    .map_err(|_| invalid())?,
                            ),
                        };
                        calling_conventions::classified_boundary_shape(
                            formal.structural_type,
                            geometry,
                            binding.boundary_entry_plan.call.policy,
                        )
                        .map_err(|_| invalid())?
                    }
                    StructuralAccess::SharedBorrow
                    | StructuralAccess::MutableBorrow
                    | StructuralAccess::WriteOnlyBorrow => {
                        let shape = &program
                            .structural_type(formal.structural_type)
                            .ok_or_else(invalid)?
                            .shape;
                        if matches!(
                            shape,
                            StructuralTypeShape::ByteSequence(
                                ByteSequenceCarrier::BorrowedView { .. }
                            )
                        ) {
                            ValueShape::integer(16, 8)
                        } else {
                            ValueShape::integer(8, 8)
                        }
                    }
                }
            }
        });
    }
    if scalars.next().is_some() || storage.next().is_some() {
        return Err(invalid());
    }
    let result = if declaration.result.is_unit() {
        None
    } else {
        Some(
            ValueShape::for_scalar(declaration.result.scalar().ok_or_else(invalid)?)
                .ok_or_else(invalid)?,
        )
    };
    let signature = TerminalImportSignature::from(declaration);
    super::admit_exact_foreign_call(
        &signature,
        declaration,
        binding,
        &CallSignature { parameters, result },
    )?;
    Ok(signature)
}

#[cfg(test)]
mod tests {
    use super::*;
    use calling_conventions::CallingPolicy;
    use semantic_vocabulary::{
        BoundaryMachineId, BoundaryRequirementKind, IeeeFloatFormat, IntegerSign, IntegerType,
        PlaceId, ScalarType, StructuralFieldId, StructuralTypeId,
    };
    use target::{ForeignLocatorCandidate, TargetProfile};
    use terminal_psi::{
        BindingRelevance, BoundaryCompletion, BoundaryDeclarationRole, BoundaryMachineResult,
        NominalDeclarationIdentity, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralRecordStorage,
        StructuralTypeDeclaration, ThinList,
    };

    #[test]
    fn admit_platform_call_classifies_owned_aggregate_and_rejects_mismatches() {
        let mut module = TerminalModule::declarations();
        let mut identities = module.identities.into_builder();
        let rect_identity = identities.intern("CocoaRect");
        let opaque_identity = identities.intern("OpaqueHandle");
        let send_rect_identity = identities.intern("MacosX86ObjectiveCRectIo::send_rect");
        let field_names = [
            identities.intern("x"),
            identities.intern("y"),
            identities.intern("w"),
            identities.intern("h"),
        ];
        module.identities = identities.build();

        let rect_type = StructuralTypeId::new(1).unwrap();
        let opaque_type = StructuralTypeId::new(2).unwrap();
        let rect_fields = field_names
            .into_iter()
            .enumerate()
            .map(|(index, identity)| StructuralFieldDeclaration {
                declaration_identity: identity,
                inline_carrier: None,
                id: StructuralFieldId::new((index + 1) as u64).unwrap(),
                identity,
                relevance: BindingRelevance::Relevant,
                field_type: StructuralFieldType::IeeeFloat(IeeeFloatFormat::Binary64),
                storage: None,
            })
            .collect();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: rect_identity,
                quotient_carrier: None,
                id: rect_type,
                identity: rect_identity,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: rect_fields,
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: opaque_identity,
                quotient_carrier: None,
                id: opaque_type,
                identity: opaque_identity,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Affine,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Opaque,
                scalar_restriction: None,
                requires: Vec::new(),
            });

        let closed = terminal_codec::ClosedTerminalModule::new(module).unwrap();
        let record =
            terminal_codec::build_identity_optimization_execution_record(closed.module()).unwrap();
        let artifact =
            terminal_codec::CanonicalTerminalArtifact::from_closed_parts(closed, record, None)
                .unwrap();
        let program = TerminalProgram::retain(artifact.retain_code()).unwrap();

        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let policy = CallingPolicy::SystemVAMD64;
        let geometry = NativeGeometry::new(&program.module().types.structural_types).unwrap();
        let rect_shape =
            calling_conventions::classified_boundary_shape(rect_type, &geometry, policy).unwrap();
        assert_eq!(rect_shape.byte_size, 32);
        assert_eq!(rect_shape.alignment, 8);

        let locator = target::normalize_foreign_locator(
            ForeignLocatorCandidate::MachODylibSymbol {
                install_name: b"/usr/lib/libobjc.A.dylib".to_vec(),
                symbol: b"_objc_msgSend".to_vec(),
            },
            TargetProfile::MacosX64,
        )
        .unwrap();
        let make_binding = |rect_param_shape: ValueShape| NormalizedForeignCallBinding {
            mechanism: target_vocabulary::NormalizedForeignCallMechanism::BuildImport {
                stack: target_vocabulary::NativeBindingStack::Hosted,
                locator: locator.clone(),
                receipt: [7; 32],
                requirement_identity: "MacosX86ObjectiveCRectIo::send_rect".into(),
            },
            boundary_entry_plan: calling_conventions::evaluate_ordinary_boundary_entry_plan(
                policy,
                &CallSignature {
                    parameters: vec![
                        ValueShape::integer(8, 8),
                        ValueShape::integer(8, 8),
                        rect_param_shape,
                        ValueShape::integer(8, 8),
                        ValueShape::integer(8, 8),
                        ValueShape::integer(8, 8),
                    ],
                    result: Some(ValueShape::integer(8, 8)),
                },
            )
            .unwrap()
            .plan()
            .clone(),
        };

        let mut declaration = BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(1).unwrap(),
            declaration: None,
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Machine,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: false,
            identity: send_rect_identity,
            owner: NominalDeclarationIdentity::new(send_rect_identity),
            attachment: None,
            parameter_order: vec![
                BoundaryParameterKind::Scalar,
                BoundaryParameterKind::Scalar,
                BoundaryParameterKind::Structural,
                BoundaryParameterKind::Scalar,
                BoundaryParameterKind::Scalar,
                BoundaryParameterKind::Scalar,
            ],
            scalar_parameters: vec![u64_scalar; 5],
            scalar_secret_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: vec![StructuralParameterDeclaration {
                place: PlaceId::new(1).unwrap(),
                position: 0,
                structural_type: rect_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::Owned,
                qualifications: ThinList::new(),
                projected_qualifications: ThinList::new(),
                additional_input_qualifications: ThinList::new(),
            }],
            result: BoundaryMachineResult::Scalar(u64_scalar.into()),
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        };

        let owned_rect_binding = make_binding(rect_shape);
        let pointer_binding = make_binding(ValueShape::integer(8, 8));

        // Positive: owned 32-byte CocoaRect matches its System V AMD64 aggregate plan.
        assert!(admit_platform_call(&program, &declaration, &owned_rect_binding).is_ok());

        // Negative twin 1: owned 32-byte CocoaRect rejects a pointer-shaped entry plan.
        assert!(admit_platform_call(&program, &declaration, &pointer_binding).is_err());

        // Negative twin 2: borrowed @CocoaRect rejects an owned aggregate entry plan,
        // while still accepting the 8-byte pointer plan.
        declaration.structural_parameters[0].access = StructuralAccess::SharedBorrow;
        assert!(admit_platform_call(&program, &declaration, &owned_rect_binding).is_err());
        assert!(admit_platform_call(&program, &declaration, &pointer_binding).is_ok());

        // Negative twin 3: owned opaque structural parameter fails closed.
        declaration.structural_parameters[0].access = StructuralAccess::Owned;
        declaration.structural_parameters[0].structural_type = opaque_type;
        assert!(admit_platform_call(&program, &declaration, &owned_rect_binding).is_err());
        assert!(admit_platform_call(&program, &declaration, &pointer_binding).is_err());
    }
}
