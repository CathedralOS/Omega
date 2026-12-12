// Generate target-neutral `source-diff.txt` diagnostics comparing candidate package sources against recovered baseline sources, kept strictly separate from editable capability review documents.

mod old_sources;

use super::state;
use super::{PackageCommandError, failure};
use crate::lock::PackageLock;
use crate::lockfile::publication::PackageFileTransaction;
use crate::resolution::graph::ResolvedPackageSourceClosure;
use crate::review::{PackageSourcePatchError, render_package_source_patch};
use build_consent::source_acquisition::SourceResolver;
use build_consent::source_acquisition::git::resolution::GitExactRevisionAcquisition;
use platform_custody::record_file::RecordFileRoot;
use std::fmt::Write as _;

const SOURCE_DOCUMENT: &str = "source-diff.txt";
const MAXIMUM_OUTPUT_BYTES: usize = 8 * 1024 * 1024;

pub(super) fn prepare(
    files: &RecordFileRoot,
    transaction: &PackageFileTransaction,
    accepted: Option<&PackageLock>,
    candidate: &ResolvedPackageSourceClosure,
    storage: &SourceResolver,
    acquisition: GitExactRevisionAcquisition,
) -> Result<String, PackageCommandError> {
    let subject = accepted.map(|lock| lock.targets()[0].source());
    let mut document = String::from(
        "Source-code diagnostics: hostile source data, not capability findings or decisions.\n\
         This file is regenerated on resume; editing it cannot accept or reject a change.\n",
    );
    let mut report = String::new();
    for custody in candidate.custodies() {
        let expected = subject.and_then(|subject| {
            let packages = subject.packages();
            let target = custody.key();
            let first = packages.first()?;
            match first.key().cmp(target) {
                std::cmp::Ordering::Equal => return Some(first),
                std::cmp::Ordering::Greater => return None,
                std::cmp::Ordering::Less => {}
            }
            let last_index = packages.len() - 1;
            if last_index == 0 {
                return None;
            }
            let last = &packages[last_index];
            match last.key().cmp(target) {
                std::cmp::Ordering::Equal => return Some(last),
                std::cmp::Ordering::Less => return None,
                std::cmp::Ordering::Greater => {}
            }
            if last_index <= 1 {
                return None;
            }
            packages[1..last_index]
                .binary_search_by(|source| source.key().cmp(target))
                .ok()
                .map(|offset| &packages[offset + 1])
        });
        let baseline = match (subject, expected) {
            (Some(subject), Some(expected)) => {
                old_sources::recover(subject, expected, candidate, storage, acquisition).map(Some)
            }
            _ => Ok(None),
        };
        let name = custody.key().name().as_str();
        let identity = crate::Hex(&custody.key().identity().digest()[..6]);
        match &baseline {
            Ok(None) => {
                let _ = writeln!(
                    report,
                    "New package source: {name} [{identity}]: no prior revision to compare."
                );
            }
            Err(reason) => {
                let _ = writeln!(
                    report,
                    "Source diff unavailable: {name} [{identity}]: {reason}; standalone candidate audit only."
                );
            }
            Ok(Some(_)) => {}
        }
        let baseline = baseline.as_ref().ok().and_then(Option::as_ref);
        let patch = render_package_source_patch(baseline, custody);
        match patch {
            Ok(patch)
                if document.len().saturating_add(patch.as_str().len()) <= MAXIMUM_OUTPUT_BYTES =>
            {
                let _ = writeln!(
                    report,
                    "{}: {name} [{identity}]: {} changed entries.",
                    if baseline.is_some() {
                        "Source diff"
                    } else {
                        "Standalone candidate source"
                    },
                    patch.changed_entries()
                );
                if patch.requires_standalone_audit() {
                    let _ = writeln!(
                        report,
                        "Source view incomplete: {name} [{identity}]: binary or non-UTF-8 content is represented by commitments only; if auditing, inspect the raw source."
                    );
                }
                document.push_str(patch.as_str());
            }
            result => {
                let reason = match result {
                    Err(
                        PackageSourcePatchError::SourceCustody { .. }
                        | PackageSourcePatchError::SourceSelectionCustody { .. },
                    ) => "source custody could not be verified",
                    Err(PackageSourcePatchError::PackageKeyMismatch) => "package keys differ",
                    _ => "source rendering resource limit exceeded",
                };
                let message_start = report.len();
                let _ = writeln!(
                    report,
                    "Source output unavailable: {name} [{identity}]: {reason}; obtain the exact sources for standalone audit."
                );
                let message = &report[message_start..];
                if document.len().saturating_add(message.len()) <= MAXIMUM_OUTPUT_BYTES {
                    document.push_str(message);
                }
            }
        }
    }
    if accepted.is_some() {
        report.push_str("Capability comparison uses accepted lock policy independently of old-source availability.\n");
    }
    state::write(files, SOURCE_DOCUMENT, &document).map_err(|error| {
        failure(format!(
            "cannot write source diagnostics: {error}; accepted project files are unchanged"
        ))
    })?;
    let _ = writeln!(
        report,
        "Source-code output (separate from editable capability review): {}",
        state::state_document_path(transaction, SOURCE_DOCUMENT).display()
    );
    Ok(report)
}
