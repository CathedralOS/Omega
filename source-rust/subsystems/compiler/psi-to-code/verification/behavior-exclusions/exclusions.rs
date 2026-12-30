// We verify Build's behavior-exclusion policy against a selected native
// composition across three axes: crash causes (`Trap`, `Abort`), semantic
// services, and physical authority classes. Semantic exclusions are checked
// by walking the retained pre-optimization behavior closure (`closure.rs`)
// under the target's selected provider plans, while physical authority class
// exclusions are checked against the reviewed mechanism closure receipt
// (`physical.rs`). Portable, content-addressed receipts (`receipt.rs`) seal a
// verified policy to the exact artifact, semantic Psi identity, target, entry,
// execution scope, provider closure, authority review, and optional native
// realization identity.
//
// Each `BehaviorExclusions` set keeps its vectors strictly sorted and
// deduplicated so membership queries use binary search and set unions merge
// linearly. When projecting a consumer's exclusions onto an independent
// supplier module, service exclusions are resolved by canonical hermetic
// identity via `ModuleServiceIndex`; a service absent from the supplier's
// namespace is recorded as verified-absent rather than dropped, while
// ambiguous declarations always fail closed.
//
// We intentionally do not trust post-optimization IR, producer claims, or
// cached receipts on their own. Native optimization removing a `Trap` does
// not satisfy a `Trap` exclusion because we inspect the unoptimized behavior
// captured at publication, and `verify_saved_publication_exclusions` re-runs
// full verification from scratch after checking receipt integrity and binding.
// Any missing unoptimized behavior, unknown boundary, or unclassified physical
// mechanism leaf is reported as an evidence gap and fails closed.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub mod closure;
mod physical;
pub mod receipt;

use build_model::behavior_exclusions::{
    PublishedBehaviorExclusion, PublishedBehaviorExclusionKind,
};
pub use closure::VerifiedComponentBoundaryExclusion;
use diagnostics::Diagnostic;
pub use receipt::{
    BEHAVIOR_EXCLUSION_SCHEMA_V1, BehaviorExclusionReceipt, BehaviorExclusionVerificationInputs,
    CanonicalBehaviorExclusionSet, verify_behavior_exclusions, verify_saved_publication_exclusions,
    with_exclusion_workers,
};
use semantic_vocabulary::{CrashCause, ServiceId, TerminalAuthorityClass};
pub use terminal_authority_receipts::TerminalAuthorityClosureReviewReceipt;
use terminal_psi::TerminalModule;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BehaviorExclusion {
    CrashCause(CrashCause),
    Service(ServiceId),
    PhysicalAuthorityClass(TerminalAuthorityClass),
}

impl BehaviorExclusion {
    pub fn describe(self, module: &terminal_psi::TerminalModule) -> String {
        match self {
            Self::CrashCause(cause) => {
                format!("crash cause {cause:?}")
            }
            Self::Service(service) => match module.service(service) {
                Some(declaration) => format!(
                    "service `{}`",
                    module
                        .identities
                        .text(declaration.identity)
                        .unwrap_or_default()
                ),
                None => format!("service {service}"),
            },
            Self::PhysicalAuthorityClass(class) => {
                format!("physical authority class {class:?}")
            }
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct BehaviorExclusions {
    crash_causes: Vec<CrashCause>, // Strictly sorted and deduplicated.
    services: Vec<ServiceId>,      // Strictly sorted and deduplicated; queried via binary_search.
    /// Canonical service identities authenticated in a consumer or envelope
    /// that have zero declarations in this module's service namespace.
    absent_service_identities: Vec<std::sync::Arc<str>>, // Strictly sorted and deduplicated.
    physical_authority_classes: Vec<TerminalAuthorityClass>, // Strictly sorted and deduplicated.
}

impl BehaviorExclusions {
    pub(crate) fn from_selections(selections: impl IntoIterator<Item = BehaviorExclusion>) -> Self {
        Self::from_selections_and_absent_services(selections, Vec::new())
    }

    pub(crate) fn from_selections_and_absent_services(
        selections: impl IntoIterator<Item = BehaviorExclusion>,
        absent_service_identities: Vec<std::sync::Arc<str>>,
    ) -> Self {
        let mut exclusions = Self {
            absent_service_identities,
            ..Self::default()
        };
        for selection in selections {
            match selection {
                BehaviorExclusion::CrashCause(cause) => exclusions.crash_causes.push(cause),
                BehaviorExclusion::Service(service) => exclusions.services.push(service),
                BehaviorExclusion::PhysicalAuthorityClass(class) => {
                    exclusions.physical_authority_classes.push(class)
                }
            }
        }
        exclusions.sort_and_deduplicate();
        exclusions
    }

    pub fn union(&mut self, other: &Self) {
        if other.is_empty() {
            return;
        }
        union_sorted_dedup(&mut self.crash_causes, &other.crash_causes);
        union_sorted_dedup(&mut self.services, &other.services);
        union_sorted_dedup(
            &mut self.absent_service_identities,
            &other.absent_service_identities,
        );
        union_sorted_dedup(
            &mut self.physical_authority_classes,
            &other.physical_authority_classes,
        );
    }

    pub fn is_empty(&self) -> bool {
        self.crash_causes.is_empty()
            && self.services.is_empty()
            && self.absent_service_identities.is_empty()
            && self.physical_authority_classes.is_empty()
    }

    pub(crate) fn excludes_crash_cause(&self, cause: CrashCause) -> bool {
        self.crash_causes.contains(&cause)
    }

    pub(crate) fn excludes_service(&self, service: ServiceId) -> bool {
        self.services.binary_search(&service).is_ok()
    }

    pub(crate) fn excludes_physical_authority_class(&self, class: TerminalAuthorityClass) -> bool {
        self.physical_authority_classes.contains(&class)
    }

    pub fn crash_causes(&self) -> &[CrashCause] {
        &self.crash_causes
    }

    pub fn services(&self) -> &[ServiceId] {
        &self.services
    }

    pub fn absent_service_identities(&self) -> &[std::sync::Arc<str>] {
        &self.absent_service_identities
    }

    pub fn physical_authority_classes(&self) -> &[TerminalAuthorityClass] {
        &self.physical_authority_classes
    }

    /// Project this consumer's authenticated exclusions onto an independent
    /// supplier module: crash causes and physical classes always apply; each
    /// consumer service exclusion matches by canonical hermetic identity in
    /// `supplier_module`, and a service absent from `supplier_module` is kept
    /// only when it has zero declarations there (ambiguous declarations reject).
    pub fn project_to_supplier(
        &self,
        consumer_module: &TerminalModule,
        supplier_module: &TerminalModule,
    ) -> Result<Vec<PublishedBehaviorExclusion>, Vec<Diagnostic>> {
        let canonical =
            CanonicalBehaviorExclusionSet::from_behavior_exclusions(self, consumer_module)?;
        let mut projected = Vec::with_capacity(
            canonical.crash_causes().len()
                + canonical.physical_authority_classes().len()
                + canonical.service_identities().len(),
        );
        for &cause in canonical.crash_causes() {
            projected.push(PublishedBehaviorExclusion {
                kind: PublishedBehaviorExclusionKind::CrashCause(cause),
                source_span: Default::default(),
            });
        }
        for &class in canonical.physical_authority_classes() {
            projected.push(PublishedBehaviorExclusion {
                kind: PublishedBehaviorExclusionKind::PhysicalAuthorityClass(class),
                source_span: Default::default(),
            });
        }
        let service_index =
            ModuleServiceIndex::new(supplier_module, canonical.service_identities().len());
        for identity in canonical.service_identities() {
            match service_index.lookup(identity) {
                ServiceMatch::Unique(_) => projected.push(PublishedBehaviorExclusion {
                    kind: PublishedBehaviorExclusionKind::Service(Box::from(identity.as_ref())),
                    source_span: Default::default(),
                }),
                ServiceMatch::Ambiguous => {
                    return Err(vec![Diagnostic::error(format!(
                        "excluded service `{identity}` has ambiguous declarations in the supplier Psi artifact"
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid)]);
                }
                ServiceMatch::Missing => {}
            }
        }
        Ok(projected)
    }

    fn sort_and_deduplicate(&mut self) {
        sort_and_dedup_strict(&mut self.crash_causes);
        sort_and_dedup_strict(&mut self.services);
        sort_and_dedup_strict(&mut self.absent_service_identities);
        sort_and_dedup_strict(&mut self.physical_authority_classes);
    }
}

pub(crate) fn sort_and_dedup_strict<T: Ord>(items: &mut Vec<T>) {
    if items.len() <= 1 || items.windows(2).all(|pair| pair[0] < pair[1]) {
        return;
    }
    if !items.is_sorted() {
        items.sort_unstable();
    }
    items.dedup();
}

pub(crate) fn union_sorted_dedup<T: Ord + Clone>(destination: &mut Vec<T>, right_operand: &[T]) {
    if right_operand.is_empty() {
        return;
    }
    if destination.is_empty() {
        destination.extend_from_slice(right_operand);
        return;
    }
    // Disjoint ascending ranges can append in place without allocating a merge buffer.
    if let (Some(last), Some(first)) = (destination.last(), right_operand.first())
        && last < first
    {
        destination.extend_from_slice(right_operand);
        return;
    }
    let mut merged = Vec::with_capacity(destination.len() + right_operand.len());
    {
        let mut left_iter = destination.drain(..).peekable();
        let mut right_iter = right_operand.iter().peekable();
        loop {
            match (left_iter.peek(), right_iter.peek()) {
                (Some(left), Some(right)) => match left.cmp(right) {
                    std::cmp::Ordering::Less => merged.push(left_iter.next().expect("peeked")),
                    std::cmp::Ordering::Greater => {
                        merged.push(right_iter.next().expect("peeked").clone());
                    }
                    std::cmp::Ordering::Equal => {
                        merged.push(left_iter.next().expect("peeked"));
                        right_iter.next();
                    }
                },
                (Some(_), None) => {
                    merged.extend(left_iter);
                    break;
                }
                (None, Some(_)) => {
                    merged.extend(right_iter.cloned());
                    break;
                }
                (None, None) => break,
            }
        }
    }
    *destination = merged;
}

pub(crate) enum ServiceMatch {
    Missing,
    Unique(ServiceId),
    Ambiguous,
}

pub(crate) enum ModuleServiceIndex<'a> {
    Direct(&'a TerminalModule),
    Sorted(Vec<(&'a str, ServiceId)>),
}

impl<'a> ModuleServiceIndex<'a> {
    // Avoid allocating and sorting an index when a single query or a small
    // service table (<= 8 entries) makes a linear scan cheaper.
    pub(crate) fn new(module: &'a TerminalModule, query_count: usize) -> Self {
        if query_count <= 1 || module.interfaces.services.len() <= 8 {
            return Self::Direct(module);
        }
        let mut rows: Vec<(&'a str, ServiceId)> = module
            .interfaces
            .services
            .iter()
            .filter_map(|service| {
                module
                    .identities
                    .text(service.identity)
                    .map(|text| (text, service.id))
            })
            .collect();
        if rows.len() > 1 && !rows.is_sorted_by_key(|&(text, _)| text) {
            rows.sort_unstable_by_key(|&(text, _)| text);
        }
        Self::Sorted(rows)
    }

    pub(crate) fn lookup(&self, identity: &str) -> ServiceMatch {
        match self {
            Self::Direct(module) => {
                let mut matches = module
                    .interfaces
                    .services
                    .iter()
                    .filter(|service| module.identities.text(service.identity) == Some(identity))
                    .map(|service| service.id);
                match (matches.next(), matches.next()) {
                    (Some(service_id), None) => ServiceMatch::Unique(service_id),
                    (Some(_), Some(_)) => ServiceMatch::Ambiguous,
                    (None, _) => ServiceMatch::Missing,
                }
            }
            Self::Sorted(rows) => {
                let start = rows.partition_point(|&(text, _)| text < identity);
                let Some(&(text, first_id)) = rows.get(start) else {
                    return ServiceMatch::Missing;
                };
                if text != identity {
                    return ServiceMatch::Missing;
                }
                if rows
                    .get(start + 1)
                    .is_some_and(|&(next_text, _)| next_text == identity)
                {
                    ServiceMatch::Ambiguous
                } else {
                    ServiceMatch::Unique(first_id)
                }
            }
        }
    }
}

pub fn authored_behavior_exclusion_set_in(
    requests: &[PublishedBehaviorExclusion],
    module: &TerminalModule,
) -> Result<BehaviorExclusions, Vec<Diagnostic>> {
    let service_request_count = requests
        .iter()
        .filter(|row| matches!(row.kind, PublishedBehaviorExclusionKind::Service(_)))
        .count();
    let service_index = ModuleServiceIndex::new(module, service_request_count);
    let mut resolved = Vec::with_capacity(requests.len());
    for row in requests {
        let exclusion = match &row.kind {
            PublishedBehaviorExclusionKind::CrashCause(cause) => {
                BehaviorExclusion::CrashCause(*cause)
            }
            PublishedBehaviorExclusionKind::PhysicalAuthorityClass(class) => {
                BehaviorExclusion::PhysicalAuthorityClass(*class)
            }
            PublishedBehaviorExclusionKind::Service(identity) => {
                let id = match service_index.lookup(identity) {
                    ServiceMatch::Unique(service_id) => service_id,
                    ServiceMatch::Missing => {
                        return Err(vec![
                            Diagnostic::error(format!(
                                "excluded service `{identity}` has no declaration in the selected Psi artifact"
                            ))
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::BehaviorExclusionInvalid,
                            )
                            .with_source_span(row.source_span),
                        ]);
                    }
                    ServiceMatch::Ambiguous => {
                        return Err(vec![
                            Diagnostic::error(format!(
                                "excluded service `{identity}` has ambiguous declarations in the selected Psi artifact"
                            ))
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::BehaviorExclusionInvalid,
                            )
                            .with_source_span(row.source_span),
                        ]);
                    }
                };
                BehaviorExclusion::Service(id)
            }
        };
        resolved.push(exclusion);
    }
    Ok(BehaviorExclusions::from_selections(resolved))
}

#[cfg(test)]
fn service_for_exclusion(
    module: &TerminalModule,
    identity: &str,
) -> Result<ServiceId, &'static str> {
    match ModuleServiceIndex::Direct(module).lookup(identity) {
        ServiceMatch::Unique(service_id) => Ok(service_id),
        ServiceMatch::Missing => Err("has no declaration in the selected Psi artifact"),
        ServiceMatch::Ambiguous => Err("has ambiguous declarations in the selected Psi artifact"),
    }
}

#[cfg(test)]
mod tests {
    use super::{sort_and_dedup_strict, union_sorted_dedup};

    #[test]
    fn sorted_dedup_and_linear_union_preserve_canonical_sets() {
        let mut strictly_sorted = vec![1u64, 3, 5, 7];
        sort_and_dedup_strict(&mut strictly_sorted);
        assert_eq!(strictly_sorted, vec![1, 3, 5, 7]);

        let mut unsorted = vec![5u64, 1, 5, 3, 1, 7];
        sort_and_dedup_strict(&mut unsorted);
        assert_eq!(unsorted, vec![1, 3, 5, 7]);

        // Disjoint ascending append fast path.
        union_sorted_dedup(&mut strictly_sorted, &[9, 11, 13]);
        assert_eq!(strictly_sorted, vec![1, 3, 5, 7, 9, 11, 13]);

        // Interleaved merge with duplicates.
        union_sorted_dedup(&mut strictly_sorted, &[0, 3, 6, 11, 14]);
        assert_eq!(strictly_sorted, vec![0, 1, 3, 5, 6, 7, 9, 11, 13, 14]);
    }
}
