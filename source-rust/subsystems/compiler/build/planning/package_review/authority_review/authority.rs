//! Highlight the critical services of the selected Product, including capability-only traits.
use super::super::{input::PolicySource, semantic_bindings::checked_service};
use build_providers::acceptance::AcceptedSemanticBindingRole as Role;
use diagnostics::Diagnostic;
use language_core::core_vocabulary::{CoreVocabulary, NetworkService, UnsafeAtom};
use review_evidence::record::{
    PackageReviewDangerousAuthorityClass as Class, PackageReviewServiceIdentity,
};

/// Core vocabulary lookup authenticates the toolchain declaration's full source bytes.
fn critical_class(vocabulary: CoreVocabulary) -> Option<Class> {
    match vocabulary {
        // Each network operation already contributes its Network parent to
        // normalized reach. Keep the operation itself in the callable report.
        CoreVocabulary::NetworkService(NetworkService::Network) => Some(Class::Network),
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
            classified_declarations.push((input.nominal(declaration.symbol)?, class));
        }
    }
    compact_last_by_key(&mut classified_declarations);
    for service in policy
        .callables
        .callables
        .iter()
        .flat_map(|row| row.exposed_services())
    {
        if let Some(slot) =
            lookup_classified_declaration(&classified_declarations, &service.declaration)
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
    if classes.len() > 1 && !classes.windows(2).all(|pair| pair[0] < pair[1]) {
        if !classes.is_sorted() {
            classes.sort();
        }
        classes.dedup();
    }
    Ok(classes)
}

fn lookup_classified_declaration<K: Ord, V>(entries: &[(K, V)], target: &K) -> Option<usize> {
    let first = entries.first()?;
    match first.0.cmp(target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return None;
    }
    match entries[last_index].0.cmp(target) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return None;
    }
    entries[1..last_index]
        .binary_search_by(|entry| entry.0.cmp(target))
        .ok()
        .map(|offset| offset + 1)
}

/// Stable-sort `(key, value)` pairs by key and keep the last value for each
/// distinct key in O(N log N) without O(N^2) sorted `Vec::insert` shifts.
fn compact_last_by_key<K: Ord, V>(entries: &mut Vec<(K, V)>) {
    if entries.len() <= 1 || entries.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        return;
    }
    if !entries.is_sorted_by(|left, right| left.0 <= right.0) {
        entries.sort_by(|left, right| left.0.cmp(&right.0));
    }
    let mut write = 0usize;
    for read in 1..entries.len() {
        if entries[write].0 == entries[read].0 {
            entries.swap(write, read);
        } else {
            write += 1;
            if write != read {
                entries.swap(write, read);
            }
        }
    }
    entries.truncate(write + 1);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_network_parent_is_a_core_critical_identity() {
        for service in NetworkService::ALL {
            assert_eq!(
                critical_class(CoreVocabulary::NetworkService(service)),
                (service == NetworkService::Network).then_some(Class::Network),
                "{service:?}"
            );
        }
    }

    #[test]
    fn critical_class_maps_expected_core_vocabulary() {
        assert_eq!(
            critical_class(CoreVocabulary::MachineControlService),
            Some(Class::MachineControl)
        );
        assert_eq!(
            critical_class(CoreVocabulary::NativeImageLoadService),
            Some(Class::NativeImageLoad)
        );
        assert_eq!(
            critical_class(CoreVocabulary::UnsafeAtom(UnsafeAtom::ForeignCodeExecution)),
            Some(Class::ForeignCodeExecution)
        );
        assert_eq!(
            critical_class(CoreVocabulary::UnsafeAtom(UnsafeAtom::RawMemoryRead)),
            None
        );
        assert_eq!(critical_class(CoreVocabulary::StandardErrorService), None);
    }

    #[test]
    fn compact_last_by_key_sorts_and_retains_last_value_for_duplicates() {
        let mut entries = vec![
            (3u32, Class::Network),
            (1u32, Class::Process),
            (3u32, Class::Filesystem),
            (2u32, Class::PortIo),
            (1u32, Class::RootMemory),
        ];
        compact_last_by_key(&mut entries);
        assert_eq!(
            entries,
            vec![
                (1u32, Class::RootMemory),
                (2u32, Class::PortIo),
                (3u32, Class::Filesystem),
            ]
        );
    }
}
