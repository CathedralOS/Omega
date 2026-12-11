// Bounded text report rendering for observational package inspection (`omega packages`), contrasting accepted lock history with fresh compiler findings and build-snapshot settlements.

use crate::Hex;
use crate::lock::PackageLockTarget;
use crate::resolution::graph::CanonicalSourceClosureSubject;
use crate::review::rendering::{GitFields::Labelled, checked_context, package_key, resolution};
use crate::review::{
    CompilerIssuedPackageReviewSet, PackagePolicyChangeSet, PackagePolicyDependencyPath,
};
use package_compilation::build_execution::BuildObservationSummary;
use review_evidence::record::{PackageReviewNominalIdentity, PackageReviewNominalOwner};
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
    if let Some((source, reviews, changes)) = fresh
        && (source.target_profile() != target
            || changes.candidate_source_subject() != source.fingerprint()
            || changes.baseline_source_subject()
                != accepted.map(|accepted| accepted.source().fingerprint())
            || reviews.reviews().len()
                != changes
                    .packages()
                    .iter()
                    .map(|package| package.candidate_occurrence_contexts().len())
                    .sum::<usize>()
            || source.packages().iter().any(|package| {
                let contexts = changes
                    .packages()
                    .iter()
                    .find(|change| change.key() == package.key())
                    .map(|change| change.candidate_occurrence_contexts());
                contexts.is_none_or(|contexts| {
                    contexts.iter().any(|context| {
                        reviews
                            .review_occurrence(package.key(), context.purpose())
                            .is_none_or(|review| {
                                review.checked_context() != *context
                                    || review.resolution() != package.resolution()
                                    || review.policy().package() != package.key().identity()
                                    || review.policy().target() != context.target()
                            })
                    })
                })
            }))
    {
        return Err("package inspection fresh analysis context mismatch".into());
    }
    let mut output = Output::new(maximum_bytes);
    let result = contents(&mut output, target, accepted, fresh, unavailable, verbose);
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
        graph(output, "accepted", accepted.source())?;
        let mut occurrences = accepted.occurrences().iter().peekable();
        for package in accepted.source().packages() {
            package_key(output, "\naccepted package", package.key(), Labelled)?;
            let unchanged = if let Some((_, _, changes)) = fresh {
                let Some(change) = changes
                    .packages()
                    .iter()
                    .find(|change| change.key() == package.key())
                else {
                    return output
                        .fail("package inspection is missing an accepted dependency path");
                };
                path(output, "accepted dependency-path", change.baseline_path())?;
                change.rows().is_empty() && !change.occurrence_contexts_changed()
            } else {
                false
            };
            while occurrences.peek().is_some_and(|occurrence| {
                occurrence.acceptance().package() == package.key().identity()
            }) {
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
    writeln!(output, "\nfresh compiler findings for current sources")?;
    graph(output, "fresh", source)?;
    let mut accepted_restricted_domains: Vec<[u8; 32]> = Vec::new();
    for package in source.packages() {
        package_key(output, "\nfresh package", package.key(), Labelled)?;
        let Some(change) = changes
            .packages()
            .iter()
            .find(|change| change.key() == package.key())
        else {
            return output.fail("package inspection is missing a fresh dependency path");
        };
        path(output, "fresh dependency-path", change.candidate_path())?;
        if accepted.is_some() {
            writeln!(output, "source-changed {}", change.source_changed())?;
        } else {
            writeln!(output, "source-changed unknown (no accepted baseline)")?;
        }
        writeln!(output, "audit-recommended {}", change.audit_recommended())?;
        for review in reviews.reviews_for(package.key()) {
            checked_context(output, "fresh", review.checked_context())?;
            accepted_restricted_domains.clear();
            if let Some(lock) = accepted {
                let package_id = package.key().identity();
                let purpose = review.checked_context().purpose();
                accepted_restricted_domains.extend(
                    lock.occurrences()
                        .iter()
                        .filter(|occurrence| {
                            occurrence.acceptance().package() == package_id
                                && occurrence.context().purpose() == purpose
                        })
                        .flat_map(|occurrence| occurrence.acceptance().rows().iter())
                        .filter(|row| {
                            row.kind()
                                == review_evidence::record::PackagePolicyRowKind::DomainIssuance
                        })
                        .filter_map(|row| <[u8; 32]>::try_from(row.key_bytes()).ok()),
                );
                if accepted_restricted_domains.len() > 1
                    && !accepted_restricted_domains
                        .windows(2)
                        .all(|pair| pair[0] < pair[1])
                {
                    accepted_restricted_domains.sort_unstable();
                    accepted_restricted_domains.dedup();
                }
            }
            policy::render(
                output,
                "fresh-policy",
                review.policy(),
                source,
                &accepted_restricted_domains,
                verbose,
            )?;
            policy::native_execution(output, review.native_execution(), review.policy(), source)?;
            policy::unsafe_authority(output, review.unsafe_authority(), source)?;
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
            build_snapshot(output, review.build_observation_summary(), verbose)?;
        }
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

fn graph(output: &mut Output, label: &str, source: &CanonicalSourceClosureSubject) -> fmt::Result {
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
        writeln!(
            output,
            "edge {:?} {} -- {:?} [{} dependency {}] --> {:?} {}",
            edge.requester().name().as_str(),
            Hex(&edge.requester().identity().digest()),
            edge.alias().as_str(),
            edge.purpose().name(),
            edge.dependency_index(),
            edge.selected().key().name().as_str(),
            Hex(&edge.selected().key().identity().digest()),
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
    maximum_bytes: usize,
    error: Option<&'static str>,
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

struct Name<'a> {
    source: &'a CanonicalSourceClosureSubject,
    identity: &'a PackageReviewNominalIdentity,
}

impl fmt::Display for Name<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.identity.owner() {
            PackageReviewNominalOwner::Package(owner) => {
                let package = self
                    .source
                    .packages()
                    .iter()
                    .find(|package| package.key().identity() == owner);
                if let Some(package) = package {
                    write!(formatter, "{:?}::", package.key().name().as_str())?;
                    if self.source.packages().iter().any(|other| {
                        other.key().name() == package.key().name()
                            && other.key().identity() != owner
                    }) {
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
