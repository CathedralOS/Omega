//! Highlight the critical services of the selected Product, including capability-only traits.
use super::super::{input::PolicySource, semantic_bindings::checked_service};
use build_providers::acceptance::AcceptedSemanticBindingRole as Role;
use diagnostics::Diagnostic;
use language_core::core_vocabulary::{CoreVocabulary, UnsafeAtom};
use review_evidence::record::{
    PackageReviewDangerousAuthorityClass as Class, PackageReviewServiceIdentity,
};

/// Core vocabulary lookup authenticates the toolchain declaration's full source bytes.
fn critical_class(vocabulary: CoreVocabulary) -> Option<Class> {
    match vocabulary {
        CoreVocabulary::NetworkService(_) => Some(Class::Network),
        CoreVocabulary::FilesystemService(_) => Some(Class::Filesystem),
        CoreVocabulary::StandardInputService
        | CoreVocabulary::StandardOutputService
        | CoreVocabulary::ProcessExitService => Some(Class::Process),
        CoreVocabulary::MachineControlService => Some(Class::MachineControl),
        CoreVocabulary::PortIoService => Some(Class::PortIo),
        CoreVocabulary::InterruptControlService => Some(Class::InterruptControl),
        CoreVocabulary::InterruptEntryService => Some(Class::InterruptEntry),
        CoreVocabulary::RootMemoryAccessService => Some(Class::RootMemory),
        CoreVocabulary::NativeImageLoadService => Some(Class::NativeImageLoad),
        CoreVocabulary::UnsafeAtom(UnsafeAtom::ForeignCodeExecution) => {
            Some(Class::ForeignCodeExecution)
        }
        _ => None,
    }
}

pub(in crate::planning::package_review) fn critical_services(
    input: &PolicySource<'_>,
    selected: &compiler::SelectedProviderResult,
    policy: &review_evidence::record::PackagePolicyBaseline,
) -> Result<Vec<(PackageReviewServiceIdentity, Class)>, Vec<Diagnostic>> {
    let mut classes = Vec::new();
    let source = input.typed();
    let mut classified_declarations: Vec<(
        review_evidence::record::PackageReviewNominalIdentity,
        Class,
    )> = Vec::new();
    for declaration in source.traits().iter().filter(|d| d.is_boundary) {
        if let Some(class) = source
            .core_vocabulary(declaration.symbol)
            .and_then(critical_class)
        {
            let nominal = input.nominal(declaration.symbol)?;
            match classified_declarations.binary_search_by(|entry| entry.0.cmp(&nominal)) {
                Ok(slot) => classified_declarations[slot].1 = class,
                Err(slot) => classified_declarations.insert(slot, (nominal, class)),
            }
        }
    }
    for service in policy
        .callables
        .callables
        .iter()
        .flat_map(|row| row.exposed_services())
    {
        if let Ok(slot) =
            classified_declarations.binary_search_by(|entry| entry.0.cmp(&service.declaration))
        {
            classes.push((service.clone(), classified_declarations[slot].1));
        }
    }
    // Console binds a physical provider. Its requirements declare the core
    // standard-stream services classified above.
    for binding in input.sources().accepted_semantic_bindings() {
        let class = match binding.role() {
            Role::ProcessExitExitProcessI32 => Class::Process,
            Role::FilesystemHostService => Class::Filesystem,
            _ => continue,
        };
        let (symbol, schema) = checked_service(input, selected, binding)?;
        classes.push((
            input.effect_identity(&input.schema_effect_scope(symbol, &schema)?)?,
            class,
        ));
    }
    classes.sort();
    classes.dedup();
    Ok(classes)
}
