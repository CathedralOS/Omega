// Host permissions cover the selected supply and every additional service
// in both the fixed reach and the published installation ceiling.
use calling_conventions::{CallSignature, ValueShape};
use language_core::bundled_files::BundledFile;
use language_core::core_vocabulary::{CoreVocabulary, CoreVocabularyCatalog};
use semantic_vocabulary::ServiceId;
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{TerminalImportSignature, TerminalProgram};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryParameterKind, ByteSequenceCarrier, StructuralTypeShape,
    TerminalModule,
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

// The platform adapters have already checked each operation's scalar types
// and borrowed storage. Preserve the checked interleaving of both kinds.
pub(super) fn admit_platform_call(
    program: &TerminalProgram,
    declaration: &BoundaryMachineDeclaration,
    binding: &NormalizedForeignCallBinding,
) -> Result<TerminalImportSignature, TerminalRuntimeError> {
    let invalid = super::unprovisioned("platform import has unsupported native geometry");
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
                let shape = &program
                    .structural_type(formal.structural_type)
                    .ok_or_else(invalid)?
                    .shape;
                if matches!(
                    shape,
                    StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
                ) {
                    ValueShape::integer(16, 8)
                } else {
                    ValueShape::integer(8, 8)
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
