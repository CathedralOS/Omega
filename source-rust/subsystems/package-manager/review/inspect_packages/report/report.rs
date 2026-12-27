// Bounded text report rendering for observational package inspection (`omega packages`).
//
// Before emitting any text, `render` cross-checks that the accepted lock target,
// fresh source closure, compiler-issued review set, and policy change set all
// agree on the target, fingerprints, and per-occurrence contexts. It then writes
// into a byte-capped `Output` buffer (failing closed on overflow or allocation
// error) using three lookup helpers that avoid hash maps: `PackageDisplayIndex`
// scans canonical `PackageKey` runs once to flag duplicate package names so
// `Name` prints digests only when needed, while `AcceptedOccurrenceLookup` and
// `ReviewLookup` adapt between linear scan (below threshold), direct binary
// search (when already sorted), and an indirect sorted index table.
//
// Scope boundary: this module only renders observational text from already-checked
// inputs. It never mutates lock state or falls back to unverified formatting when
// cross-checks fail.

use crate::Hex;
use crate::declarations::PackageKey;
use crate::lock::PackageLockTarget;
use crate::resolution::graph::CanonicalSourceClosureSubject;
use crate::review::rendering::{GitFields::Labelled, checked_context, package_key, resolution};
use crate::review::{
    CompilerIssuedPackageReview, CompilerIssuedPackageReviewSet, PackagePolicyChangeSet,
    PackagePolicyDependencyPath,
};
use package_compilation::build_execution::BuildObservationSummary;
use review_evidence::record::{PackageReviewNominalIdentity, PackageReviewNominalOwner};
use semantic_vocabulary::PackageKeyIdentity;
use std::fmt::{self, Write};
use target::TargetProfile;

mod policy;

pub(super) fn render(
    target: TargetProfile,
    accepted: Option<&PackageLockTarget>,
    fresh: Option<(
        &CanonicalSourceClosureSubject,
        &CompilerIssuedPackageReviewSet,
        &PackagePolicyChangeSet,
    )>,
    unavailable: Option<&str>,
    maximum_bytes: usize,
    verbose: bool,
) -> Result<String, String> {
    if accepted.is_some_and(|accepted| accepted.target() != target) {
        return Err("package inspection accepted target mismatch".into());
    }
    if fresh.is_some() && unavailable.is_some() {
        return Err(
            "package inspection cannot have fresh findings and unavailable analysis".into(),
        );
    }
    let mut fresh_display_index = None;
    let mut fresh_review_lookup = None;
    if let Some((source, reviews, changes)) = fresh {
        if source.target_profile() != target
            || changes.candidate_source_subject() != source.fingerprint()
            || changes.baseline_source_subject()
                != accepted.map(|accepted| accepted.source().fingerprint())
            || reviews.reviews().len()
                != changes
                    .packages()
                    .iter()
                    .map(|package| package.candidate_occurrence_contexts().len())
                    .sum::<usize>()
        {
            return Err("package inspection fresh analysis context mismatch".into());
        }
        let display_index = PackageDisplayIndex::from_source(source);
        let review_lookup = ReviewLookup::new(reviews);
        let context_mismatch =
            source
                .packages()
                .iter()
                .enumerate()
                .any(|(package_index, package)| {
                    let package_identity = display_index.source_identity(package_index);
                    let contexts = find_change_index(changes, package.key()).map(|change_index| {
                        changes.packages()[change_index].candidate_occurrence_contexts()
                    });
                    contexts.is_none_or(|contexts| {
                        contexts.iter().any(|context| {
                            review_lookup
                                .review_occurrence(reviews, package.key(), context.purpose())
                                .is_none_or(|review| {
                                    review.checked_context() != *context
                                        || review.resolution() != package.resolution()
                                        || review.policy().package() != package_identity
                                        || review.policy().target() != context.target()
                                })
                        })
                    })
                });
        if context_mismatch {
            return Err("package inspection fresh analysis context mismatch".into());
        }
        fresh_display_index = Some(display_index);
        fresh_review_lookup = Some(review_lookup);
    }
    let mut output = Output::new(maximum_bytes);
    let result = contents(
        &mut output,
        target,
        accepted,
        fresh,
        fresh_display_index.as_ref(),
        fresh_review_lookup.as_ref(),
        unavailable,
        verbose,
    );
    result.map_err(|_| {
        output
            .error
            .unwrap_or("package inspection rendering failed")
            .to_owned()
    })?;
    Ok(output.text)
}

fn contents(
    output: &mut Output,
    target: TargetProfile,
    accepted: Option<&PackageLockTarget>,
    fresh: Option<(
        &CanonicalSourceClosureSubject,
        &CompilerIssuedPackageReviewSet,
        &PackagePolicyChangeSet,
    )>,
    fresh_display_index: Option<&PackageDisplayIndex<'_>>,
    fresh_review_lookup: Option<&ReviewLookup>,
    unavailable: Option<&str>,
    verbose: bool,
) -> fmt::Result {
    writeln!(output, "target {}", target.identity().as_str())?;
    if !verbose {
        writeln!(
            output,
            "policy-summary: typed compiler findings; --details shows complete canonical policy, signatures, contracts, and identity payloads"
        )?;
    }
    match fresh {
        Some((_, _, changes)) => {
            writeln!(output, "fresh-analysis complete")?;
            writeln!(output, "requires-review {}", changes.requires_decision())?;
        }
        None => writeln!(
            output,
            "fresh-analysis unavailable: {:?}",
            unavailable.unwrap_or("fresh analysis was not supplied")
        )?,
    }
    if let Some(accepted) = accepted {
        writeln!(
            output,
            "\naccepted lock: historical project record; not proof or fresh compiler findings"
        )?;
        let accepted_identities: Vec<PackageKeyIdentity> = accepted
            .source()
            .packages()
            .iter()
            .map(|package| package.key().identity())
            .collect();
        graph(output, "accepted", accepted.source(), &accepted_identities)?;
        let mut occurrences = accepted.occurrences().iter().peekable();
        for (package_index, package) in accepted.source().packages().iter().enumerate() {
            let package_identity = accepted_identities[package_index];
            package_key(output, "\naccepted package", package.key(), Labelled)?;
            let unchanged = if let Some((_, _, changes)) = fresh {
                let Some(change_index) = find_change_index(changes, package.key()) else {
                    return output
                        .fail("package inspection is missing an accepted dependency path");
                };
                let change = &changes.packages()[change_index];
                path(output, "accepted dependency-path", change.baseline_path())?;
                change.rows().is_empty() && !change.occurrence_contexts_changed()
            } else {
                false
            };
            while occurrences
                .peek()
                .is_some_and(|occurrence| occurrence.acceptance().package() == package_identity)
            {
                let occurrence = occurrences.next().expect("peeked accepted occurrence");
                let baseline = occurrence.acceptance();
                checked_context(output, "accepted", occurrence.context())?;
                if unchanged {
                    writeln!(
                        output,
                        "accepted-policy equal-to-fresh (shown with fresh findings)"
                    )?;
                } else {
                    writeln!(
                        output,
                        "accepted-policy: {} explicit acceptance rows; no historical API snapshot",
                        baseline.rows().len()
                    )?;
                    for row in baseline.rows() {
                        writeln!(output, "  {} (historical meaning)", row.kind().as_str())?;
                        for line in row.canonical_text().lines() {
                            writeln!(output, "    {line}")?;
                        }
                    }
                }
            }
        }
    } else {
        writeln!(output, "accepted none\naccepted-policy none")?;
    }

    let Some((source, reviews, changes)) = fresh else {
        return Ok(());
    };
    let fresh_display_index =
        fresh_display_index.expect("fresh display index built for fresh findings");
    let fresh_review_lookup =
        fresh_review_lookup.expect("fresh review lookup built for fresh findings");
    writeln!(output, "\nfresh compiler findings for current sources")?;
    graph(
        output,
        "fresh",
        source,
        fresh_display_index.source_identities(),
    )?;
    let mut accepted_restricted_domains: Vec<[u8; 32]> = Vec::new();
    let mut accepted_occurrence_lookup: Option<AcceptedOccurrenceLookup> = None;
    for (package_index, package) in source.packages().iter().enumerate() {
        let package_identity = fresh_display_index.source_identity(package_index);
        package_key(output, "\nfresh package", package.key(), Labelled)?;
        let Some(change_index) = find_change_index(changes, package.key()) else {
            return output.fail("package inspection is missing a fresh dependency path");
        };
        let change = &changes.packages()[change_index];
        path(output, "fresh dependency-path", change.candidate_path())?;
        if accepted.is_some() {
            writeln!(output, "source-changed {}", change.source_changed())?;
        } else {
            writeln!(output, "source-changed unknown (no accepted baseline)")?;
        }
        writeln!(output, "audit-recommended {}", change.audit_recommended())?;
        fresh_review_lookup.for_each_review(reviews, package.key(), |review| {
            checked_context(output, "fresh", review.checked_context())?;
            accepted_restricted_domains.clear();
            if let Some(lock) = accepted
                && !review.policy().public_domains().is_empty()
            {
                let occurrences = lock.occurrences();
                let lookup = accepted_occurrence_lookup
                    .get_or_insert_with(|| AcceptedOccurrenceLookup::from_occurrences(occurrences));
                let purpose = review.checked_context().purpose();
                lookup.for_each_package_index(
                    occurrences.len(),
                    package_identity,
                    |index| occurrences[index].acceptance().package(),
                    |index| {
                        let occurrence = &occurrences[index];
                        if occurrence.context().purpose() != purpose {
                            return;
                        }
                        accepted_restricted_domains.extend(
                            occurrence
                                .acceptance()
                                .rows()
                                .iter()
                                .filter(|row| {
                                    row.kind()
                                        == review_evidence::record::PackagePolicyRowKind::DomainIssuance
                                })
                                .filter_map(|row| <[u8; 32]>::try_from(row.key_bytes()).ok()),
                        );
                    },
                );
                if accepted_restricted_domains.len() > 1 {
                    let mut has_duplicate = false;
                    let mut unsorted = false;
                    for pair in accepted_restricted_domains.windows(2) {
                        match pair[0].cmp(&pair[1]) {
                            std::cmp::Ordering::Less => {}
                            std::cmp::Ordering::Equal => has_duplicate = true,
                            std::cmp::Ordering::Greater => {
                                unsorted = true;
                                break;
                            }
                        }
                    }
                    if unsorted {
                        accepted_restricted_domains.sort_unstable();
                        accepted_restricted_domains.dedup();
                    } else if has_duplicate {
                        accepted_restricted_domains.dedup();
                    }
                }
            }
            policy::render(
                output,
                "fresh-policy",
                review.policy(),
                fresh_display_index,
                &accepted_restricted_domains,
                verbose,
            )?;
            policy::native_execution(
                output,
                review.native_execution(),
                review.policy(),
                fresh_display_index,
            )?;
            policy::unsafe_authority(output, review.unsafe_authority(), fresh_display_index)?;
            for stage in review.preparations() {
                writeln!(
                    output,
                    "preparing Build {:?} callable {:?} selected {:?}",
                    stage.file,
                    stage.callable,
                    stage.successor.as_str()
                )?;
                writeln!(
                    output,
                    "preparation concrete-reach {:?}",
                    stage.concrete_reach
                )?;
                for (requirement, upper_bound) in &stage.installation_reach {
                    writeln!(
                        output,
                        "  installed requirement {requirement:?} reach upper-bound {upper_bound:?}"
                    )?;
                }
                build_snapshot(output, Some(&stage.observation), verbose)?;
            }
            if let Some(last) = review.preparations().last() {
                writeln!(
                    output,
                    "final Build {:?} callable {:?}",
                    last.successor.as_str(),
                    review.selected_build_machine_identity()
                )?;
            }
            build_snapshot(output, review.build_observation_summary(), verbose)
        })?;
    }
    Ok(())
}

fn build_snapshot(
    output: &mut Output,
    observation: Option<&BuildObservationSummary>,
    verbose: bool,
) -> fmt::Result {
    let Some(observation) = observation else {
        return writeln!(output, "build-snapshot none (no build machine executed)");
    };
    match observation.captured_source_inventory() {
        Some(inventory) => writeln!(
            output,
            "build-snapshot captured-entries {} captured-file-bytes {}",
            inventory.entry_count(),
            inventory.file_bytes()
        )?,
        None => writeln!(output, "build-snapshot unbound (live source root)")?,
    }
    let settlements = observation.required_output_settlements();
    writeln!(output, "settled-outputs {}", settlements.len())?;
    for settlement in settlements {
        writeln!(
            output,
            "  settled-output {:?}",
            String::from_utf8_lossy(settlement.relative_path())
        )?;
    }
    let Some(staged) = observation.staged_output_tree() else {
        return writeln!(output, "sealed-outputs none");
    };
    let entries = staged.entries();
    if verbose {
        writeln!(output, "sealed-outputs {}", entries.len())?;
        for entry in entries {
            let path = String::from_utf8_lossy(entry.relative_path());
            match entry.kind() {
                build_consent::build_output::BuildStagedOutputEntryKind::Directory => {
                    writeln!(output, "  sealed-output {path:?} directory")?;
                }
                build_consent::build_output::BuildStagedOutputEntryKind::File {
                    bytes,
                    executable,
                } => {
                    writeln!(
                        output,
                        "  sealed-output {path:?} file {} bytes{}",
                        bytes.len(),
                        if executable { " executable" } else { "" }
                    )?;
                }
                build_consent::build_output::BuildStagedOutputEntryKind::Symlink { target } => {
                    writeln!(
                        output,
                        "  sealed-output {path:?} symlink {:?}",
                        String::from_utf8_lossy(target)
                    )?;
                }
            }
        }
        Ok(())
    } else {
        writeln!(
            output,
            "sealed-outputs {}; each sealed entry: --details",
            entries.len()
        )
    }
}

fn graph(
    output: &mut Output,
    label: &str,
    source: &CanonicalSourceClosureSubject,
    source_identities: &[PackageKeyIdentity],
) -> fmt::Result {
    writeln!(
        output,
        "{label} graph ({} packages)",
        source.packages().len()
    )?;
    package_key(output, "root", source.root().selected().key(), Labelled)?;
    writeln!(output, "root-role {:?}", source.root_role())?;
    for package in source.packages() {
        package_key(output, "package", package.key(), Labelled)?;
        resolution(output, "  source", package.resolution())?;
    }
    writeln!(output, "edges {}", source.dependency_requests().len())?;
    for edge in source.dependency_requests() {
        let requester_identity =
            identity_for_package_key(source, source_identities, edge.requester());
        let selected_identity =
            identity_for_package_key(source, source_identities, edge.selected().key());
        writeln!(
            output,
            "edge {:?} {} -- {:?} [{} dependency {}] --> {:?} {}",
            edge.requester().name().as_str(),
            Hex(&requester_identity.digest()),
            edge.alias().as_str(),
            edge.purpose().name(),
            edge.dependency_index(),
            edge.selected().key().name().as_str(),
            Hex(&selected_identity.digest()),
        )?;
        writeln!(output, "  request {:?}", edge.request())?;
    }
    Ok(())
}

fn path(
    output: &mut Output,
    prefix: &str,
    path: Option<&PackagePolicyDependencyPath>,
) -> fmt::Result {
    let Some(path) = path else {
        return output
            .fail("package inspection is missing a dependency path for a present package");
    };
    write!(output, "{prefix} {}", Hex(&path.root().digest()))?;
    for step in path.steps() {
        write!(
            output,
            " -> {:?} [dependency {}] {}",
            step.alias(),
            step.dependency_index(),
            Hex(&step.target().digest())
        )?;
    }
    writeln!(output)
}

struct Output {
    text: String,
    maximum_bytes: usize, // Hard byte cap enforced on every `write_str` call.
    error: Option<&'static str>, // First sticky failure reason; subsequent writes short-circuit.
}

impl Output {
    fn new(maximum_bytes: usize) -> Self {
        Self {
            text: String::new(),
            maximum_bytes,
            error: None,
        }
    }

    fn fail(&mut self, message: &'static str) -> fmt::Result {
        self.error.get_or_insert(message);
        Err(fmt::Error)
    }
}

impl Write for Output {
    fn write_str(&mut self, value: &str) -> fmt::Result {
        if self.error.is_some() {
            return Err(fmt::Error);
        }
        if value.len() > self.maximum_bytes.saturating_sub(self.text.len()) {
            return self.fail("package inspection exceeds its byte limit");
        }
        if self.text.try_reserve(value.len()).is_err() {
            return self.fail("package inspection output allocation failed");
        }
        self.text.push_str(value);
        Ok(())
    }
}

fn lookup_sorted_by<T>(
    entries: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = entries.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&entries[last_index]) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return None;
    }
    entries[1..last_index]
        .binary_search_by(compare)
        .ok()
        .map(|offset| offset + 1)
}

fn partition_point_sorted<T>(entries: &[T], mut predicate: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = entries.first() else {
        return 0;
    };
    if !predicate(first) {
        return 0;
    }
    let last_index = entries.len() - 1;
    if predicate(&entries[last_index]) {
        return entries.len();
    }
    if last_index <= 1 {
        return 1;
    }
    1 + entries[1..last_index].partition_point(predicate)
}

fn find_change_index(changes: &PackagePolicyChangeSet, key: &PackageKey) -> Option<usize> {
    lookup_sorted_by(changes.packages(), |change| change.key().cmp(key))
}

fn identity_for_package_key(
    source: &CanonicalSourceClosureSubject,
    source_identities: &[PackageKeyIdentity],
    key: &PackageKey,
) -> PackageKeyIdentity {
    lookup_sorted_by(source.packages(), |package| package.key().cmp(key))
        .and_then(|package_index| source_identities.get(package_index).copied())
        .unwrap_or_else(|| key.identity())
}

const SORTED_ACCEPTED_OCCURRENCE_THRESHOLD: usize = 8;

enum AcceptedOccurrenceLookup {
    Linear,
    DirectSorted,
    Sorted(Vec<usize>),
}

impl AcceptedOccurrenceLookup {
    fn from_occurrences(occurrences: &[crate::lock::PackagePolicyOccurrence]) -> Self {
        Self::from_keys(occurrences.len(), |index| {
            occurrences[index].acceptance().package()
        })
    }

    fn from_keys(count: usize, key_at: impl Fn(usize) -> PackageKeyIdentity) -> Self {
        if count <= SORTED_ACCEPTED_OCCURRENCE_THRESHOLD {
            return Self::Linear;
        }
        if (1..count).all(|index| key_at(index - 1) <= key_at(index)) {
            return Self::DirectSorted;
        }
        let mut order: Vec<usize> = (0..count).collect();
        order.sort_unstable_by(|&left, &right| {
            key_at(left)
                .cmp(&key_at(right))
                .then_with(|| left.cmp(&right))
        });
        Self::Sorted(order)
    }

    fn for_each_package_index(
        &self,
        count: usize,
        package_identity: PackageKeyIdentity,
        key_at: impl Fn(usize) -> PackageKeyIdentity,
        mut visit: impl FnMut(usize),
    ) {
        match self {
            Self::Linear => {
                for index in 0..count {
                    if key_at(index) == package_identity {
                        visit(index);
                    }
                }
            }
            Self::DirectSorted => {
                if count == 0 {
                    return;
                }
                let start = if key_at(0) >= package_identity {
                    0
                } else {
                    let last_index = count - 1;
                    if key_at(last_index) < package_identity {
                        return;
                    }
                    let mut low = 1;
                    let mut high = last_index;
                    while low < high {
                        let mid = low + (high - low) / 2;
                        if key_at(mid) < package_identity {
                            low = mid + 1;
                        } else {
                            high = mid;
                        }
                    }
                    low
                };
                for index in start..count {
                    if key_at(index) != package_identity {
                        break;
                    }
                    visit(index);
                }
            }
            Self::Sorted(order) => {
                let start =
                    partition_point_sorted(order, |&index| key_at(index) < package_identity);
                for &index in &order[start..] {
                    if key_at(index) != package_identity {
                        break;
                    }
                    visit(index);
                }
            }
        }
    }
}

const SORTED_REVIEW_LOOKUP_THRESHOLD: usize = 16;

enum ReviewLookup {
    Linear,
    DirectSorted,
    Sorted(Vec<usize>),
}

impl ReviewLookup {
    fn new(reviews: &CompilerIssuedPackageReviewSet) -> Self {
        let entries = reviews.reviews();
        if entries.len() <= SORTED_REVIEW_LOOKUP_THRESHOLD {
            return Self::Linear;
        }
        if entries.is_sorted_by(|left, right| left.key() <= right.key()) {
            return Self::DirectSorted;
        }
        let mut review_order: Vec<usize> = (0..entries.len()).collect();
        review_order.sort_unstable_by(|&left, &right| {
            entries[left]
                .key()
                .cmp(entries[right].key())
                .then_with(|| left.cmp(&right))
        });
        Self::Sorted(review_order)
    }

    fn review_occurrence<'a>(
        &self,
        reviews: &'a CompilerIssuedPackageReviewSet,
        key: &PackageKey,
        purpose: crate::declarations::DependencyPurpose,
    ) -> Option<&'a CompilerIssuedPackageReview> {
        match self {
            Self::Linear => reviews.review_occurrence(key, purpose),
            Self::DirectSorted => {
                let entries = reviews.reviews();
                let start = partition_point_sorted(entries, |review| review.key() < key);
                for review in &entries[start..] {
                    if review.key() != key {
                        break;
                    }
                    if review.checked_context().purpose() == purpose {
                        return Some(review);
                    }
                }
                None
            }
            Self::Sorted(review_order) => {
                let entries = reviews.reviews();
                let start = partition_point_sorted(review_order, |&review_index| {
                    entries[review_index].key() < key
                });
                for &review_index in &review_order[start..] {
                    let review = &entries[review_index];
                    if review.key() != key {
                        break;
                    }
                    if review.checked_context().purpose() == purpose {
                        return Some(review);
                    }
                }
                None
            }
        }
    }

    fn for_each_review(
        &self,
        reviews: &CompilerIssuedPackageReviewSet,
        key: &PackageKey,
        mut visit: impl FnMut(&CompilerIssuedPackageReview) -> fmt::Result,
    ) -> fmt::Result {
        match self {
            Self::Linear => {
                for review in reviews.reviews_for(key) {
                    visit(review)?;
                }
                Ok(())
            }
            Self::DirectSorted => {
                let entries = reviews.reviews();
                let start = partition_point_sorted(entries, |review| review.key() < key);
                for review in &entries[start..] {
                    if review.key() != key {
                        break;
                    }
                    visit(review)?;
                }
                Ok(())
            }
            Self::Sorted(review_order) => {
                let entries = reviews.reviews();
                let start = partition_point_sorted(review_order, |&review_index| {
                    entries[review_index].key() < key
                });
                for &review_index in &review_order[start..] {
                    let review = &entries[review_index];
                    if review.key() != key {
                        break;
                    }
                    visit(review)?;
                }
                Ok(())
            }
        }
    }
}

pub(super) struct PackageDisplayEntry<'a> {
    identity: PackageKeyIdentity,
    name: &'a str,
    ambiguous_name: bool, // True when another package in the same closure shares `name` with a different identity.
}

impl<'a> PackageDisplayEntry<'a> {
    pub(super) const fn name(&self) -> &'a str {
        self.name
    }
}

pub(super) struct PackageDisplayIndex<'a> {
    source_identities: Vec<PackageKeyIdentity>, // Indexed in `source.packages()` order.
    by_identity: Vec<PackageDisplayEntry<'a>>,  // Sorted by `identity` for binary search.
}

impl<'a> PackageDisplayIndex<'a> {
    fn from_source(source: &'a CanonicalSourceClosureSubject) -> Self {
        let packages = source.packages();
        Self::from_sorted_keys(packages.len(), |package_index| {
            packages[package_index].key()
        })
    }

    fn from_sorted_keys(
        package_count: usize,
        mut key_at: impl FnMut(usize) -> &'a PackageKey,
    ) -> Self {
        let mut source_identities = Vec::with_capacity(package_count);
        let mut by_identity = Vec::with_capacity(package_count);
        for package_index in 0..package_count {
            let key = key_at(package_index);
            let identity = key.identity();
            source_identities.push(identity);
            by_identity.push(PackageDisplayEntry {
                identity,
                name: key.name().as_str(),
                ambiguous_name: false,
            });
        }
        // `key_at` yields packages in canonical `PackageKey` order (`(name, source_lineage)`),
        // so packages sharing a name occupy one contiguous run `[run_start..run_end)`.
        let mut run_start = 0;
        while run_start < by_identity.len() {
            let run_name = by_identity[run_start].name;
            let first_identity = by_identity[run_start].identity;
            let mut run_end = run_start + 1;
            let mut has_distinct_identity = false;
            while run_end < by_identity.len() && by_identity[run_end].name == run_name {
                if by_identity[run_end].identity != first_identity {
                    has_distinct_identity = true;
                }
                run_end += 1;
            }
            if has_distinct_identity {
                for entry in &mut by_identity[run_start..run_end] {
                    entry.ambiguous_name = true;
                }
            }
            run_start = run_end;
        }
        if !by_identity.is_sorted_by_key(|entry| entry.identity) {
            by_identity.sort_unstable_by_key(|entry| entry.identity);
        }
        Self {
            source_identities,
            by_identity,
        }
    }

    fn source_identities(&self) -> &[PackageKeyIdentity] {
        &self.source_identities
    }

    fn source_identity(&self, package_index: usize) -> PackageKeyIdentity {
        self.source_identities[package_index]
    }

    pub(super) fn entry_by_identity(
        &self,
        identity: PackageKeyIdentity,
    ) -> Option<&PackageDisplayEntry<'a>> {
        let entry_index =
            lookup_sorted_by(&self.by_identity, |entry| entry.identity.cmp(&identity))?;
        Some(&self.by_identity[entry_index])
    }
}

struct Name<'a> {
    packages: &'a PackageDisplayIndex<'a>,
    identity: &'a PackageReviewNominalIdentity,
}

impl fmt::Display for Name<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.identity.owner() {
            PackageReviewNominalOwner::Package(owner) => {
                if let Some(entry) = self.packages.entry_by_identity(owner) {
                    write!(formatter, "{:?}::", entry.name)?;
                    if entry.ambiguous_name {
                        write!(formatter, "[{}]::", Hex(&owner.digest()))?;
                    }
                } else {
                    write!(formatter, "package[{}]::", Hex(&owner.digest()))?;
                }
            }
            PackageReviewNominalOwner::ToolchainSource(owner) => {
                write!(formatter, "toolchain[{}]::", Hex(&owner.digest()))?
            }
            PackageReviewNominalOwner::Unresolved => write!(formatter, "unresolved::")?,
        }
        write!(formatter, "{:?}", self.identity.path())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declarations::PackageName;
    use build_consent::source_acquisition::SourceLineage;

    #[test]
    fn package_display_index_disambiguates_duplicate_names_and_formats_owners() {
        let mut keys = [
            PackageKey::new(
                PackageName::parse("alpha").unwrap(),
                SourceLineage::git("https://github.com/example/alpha_a").unwrap(),
            ),
            PackageKey::new(
                PackageName::parse("alpha").unwrap(),
                SourceLineage::git("https://github.com/example/alpha_b").unwrap(),
            ),
            PackageKey::new(
                PackageName::parse("beta").unwrap(),
                SourceLineage::git("https://github.com/example/beta").unwrap(),
            ),
        ];
        keys.sort();
        let display_index =
            PackageDisplayIndex::from_sorted_keys(keys.len(), |package_index| &keys[package_index]);

        let alpha_a = keys[0].identity();
        let alpha_b = keys[1].identity();
        let beta = keys[2].identity();
        let missing = PackageKey::new(
            PackageName::parse("gamma").unwrap(),
            SourceLineage::git("https://github.com/example/gamma").unwrap(),
        )
        .identity();

        assert!(
            display_index
                .entry_by_identity(alpha_a)
                .unwrap()
                .ambiguous_name
        );
        assert!(
            display_index
                .entry_by_identity(alpha_b)
                .unwrap()
                .ambiguous_name
        );
        assert!(
            !display_index
                .entry_by_identity(beta)
                .unwrap()
                .ambiguous_name
        );
        assert!(display_index.entry_by_identity(missing).is_none());

        let alpha_symbol = PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(alpha_a),
            path: "Run".to_owned(),
        };
        assert_eq!(
            format!(
                "{}",
                Name {
                    packages: &display_index,
                    identity: &alpha_symbol,
                }
            ),
            format!("\"alpha\"::[{}]::\"Run\"", Hex(&alpha_a.digest()))
        );

        let beta_symbol = PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(beta),
            path: "Run".to_owned(),
        };
        assert_eq!(
            format!(
                "{}",
                Name {
                    packages: &display_index,
                    identity: &beta_symbol,
                }
            ),
            "\"beta\"::\"Run\""
        );

        let missing_symbol = PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(missing),
            path: "Run".to_owned(),
        };
        assert_eq!(
            format!(
                "{}",
                Name {
                    packages: &display_index,
                    identity: &missing_symbol,
                }
            ),
            format!("package[{}]::\"Run\"", Hex(&missing.digest()))
        );
    }

    #[test]
    fn accepted_occurrence_lookup_handles_linear_sorted_and_unsorted_slices() {
        let package_identities: Vec<PackageKeyIdentity> = (0..12)
            .map(|package_index| {
                PackageKey::new(
                    PackageName::parse(format!("pkg{package_index}")).unwrap(),
                    SourceLineage::git(&format!("https://github.com/example/pkg{package_index}"))
                        .unwrap(),
                )
                .identity()
            })
            .collect();
        let missing_package = PackageKey::new(
            PackageName::parse("missing").unwrap(),
            SourceLineage::git("https://github.com/example/missing").unwrap(),
        )
        .identity();

        // Linear path (<= 8 entries) with duplicate package identity
        let short_occurrences = [
            package_identities[2],
            package_identities[0],
            package_identities[2],
            package_identities[1],
        ];
        let lookup =
            AcceptedOccurrenceLookup::from_keys(short_occurrences.len(), |occurrence_index| {
                short_occurrences[occurrence_index]
            });
        assert!(matches!(lookup, AcceptedOccurrenceLookup::Linear));
        let mut matching_indices = Vec::new();
        lookup.for_each_package_index(
            short_occurrences.len(),
            package_identities[2],
            |occurrence_index| short_occurrences[occurrence_index],
            |occurrence_index| matching_indices.push(occurrence_index),
        );
        assert_eq!(matching_indices, vec![0, 2]);

        // DirectSorted path (> 8 entries already sorted)
        let mut sorted_occurrences = package_identities.clone();
        sorted_occurrences.push(package_identities[3]);
        sorted_occurrences.sort();
        let lookup =
            AcceptedOccurrenceLookup::from_keys(sorted_occurrences.len(), |occurrence_index| {
                sorted_occurrences[occurrence_index]
            });
        assert!(matches!(lookup, AcceptedOccurrenceLookup::DirectSorted));
        for &target in &package_identities {
            let expected_indices: Vec<usize> = sorted_occurrences
                .iter()
                .enumerate()
                .filter_map(|(occurrence_index, package_identity)| {
                    (*package_identity == target).then_some(occurrence_index)
                })
                .collect();
            let mut actual_indices = Vec::new();
            lookup.for_each_package_index(
                sorted_occurrences.len(),
                target,
                |occurrence_index| sorted_occurrences[occurrence_index],
                |occurrence_index| actual_indices.push(occurrence_index),
            );
            assert_eq!(actual_indices, expected_indices);
        }
        let mut missing_package_indices = Vec::new();
        lookup.for_each_package_index(
            sorted_occurrences.len(),
            missing_package,
            |occurrence_index| sorted_occurrences[occurrence_index],
            |occurrence_index| missing_package_indices.push(occurrence_index),
        );
        assert!(missing_package_indices.is_empty());

        // Sorted indirect index path (> 8 entries in unsorted digest order)
        let mut unsorted_occurrences = sorted_occurrences.clone();
        unsorted_occurrences.reverse();
        let lookup =
            AcceptedOccurrenceLookup::from_keys(unsorted_occurrences.len(), |occurrence_index| {
                unsorted_occurrences[occurrence_index]
            });
        assert!(matches!(lookup, AcceptedOccurrenceLookup::Sorted(_)));
        for &target in &package_identities {
            let expected_indices: Vec<usize> = unsorted_occurrences
                .iter()
                .enumerate()
                .filter_map(|(occurrence_index, package_identity)| {
                    (*package_identity == target).then_some(occurrence_index)
                })
                .collect();
            let mut actual_indices = Vec::new();
            lookup.for_each_package_index(
                unsorted_occurrences.len(),
                target,
                |occurrence_index| unsorted_occurrences[occurrence_index],
                |occurrence_index| actual_indices.push(occurrence_index),
            );
            assert_eq!(actual_indices, expected_indices);
        }
    }
}
