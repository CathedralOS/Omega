// We assemble target-neutral source-code diffs (`build/package-manager/source-diff.txt`)
// comparing every candidate package in a resolved closure against its recovered baseline
// source from the accepted lockfile.
//
// For each candidate `PackageSourceCustody`, `prepare` locates the matching baseline
// package in the accepted lock's source closure, recovers its custody via `old_sources::recover`
// (reusing the candidate directly when resolution and navigation are unchanged), renders
// the bounded patch with `render_package_source_patch`, and appends both the patch document
// (capped at `MAXIMUM_OUTPUT_BYTES`) and a concise human summary report.

// `source-diff.txt` carries untrusted package source text and is strictly diagnostic.
// It is regenerated on every `--resume` and kept separate from the editable capability
// review documents (`review-<target>.txt`, `review-build.txt`) so editing source-diff
// output can never accept or reject a policy decision, and missing old sources never
// block capability comparison against the accepted lock policy.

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
const SOURCE_DIFF_HEADER: &str = "Source-code diagnostics: hostile source data, not capability findings or decisions.\n\
     This file is regenerated on resume; editing it cannot accept or reject a change.\n";

enum SourceReviewBaseline<'a> {
    None,
    Present,
    Unavailable(&'a str),
}

enum SourceReviewPatchOutcome<'a> {
    Rendered {
        text: &'a str,
        changed_entries: usize,
        requires_standalone_audit: bool,
    },
    CustodyError,
    KeyMismatch,
    ResourceLimit,
}

fn append_package_source_review(
    document: &mut String,
    report: &mut String,
    name: &str,
    identity_prefix: &[u8; 6],
    baseline: SourceReviewBaseline<'_>,
    patch: SourceReviewPatchOutcome<'_>,
    maximum_output_bytes: usize,
) {
    let identity = crate::Hex(identity_prefix);
    let has_baseline = match baseline {
        SourceReviewBaseline::None => {
            let _ = writeln!(
                report,
                "New package source: {name} [{identity}]: no prior revision to compare."
            );
            false
        }
        SourceReviewBaseline::Unavailable(reason) => {
            let _ = writeln!(
                report,
                "Source diff unavailable: {name} [{identity}]: {reason}; standalone candidate audit only."
            );
            false
        }
        SourceReviewBaseline::Present => true,
    };
    match patch {
        SourceReviewPatchOutcome::Rendered {
            text,
            changed_entries,
            requires_standalone_audit,
        } if document.len().saturating_add(text.len()) <= maximum_output_bytes => {
            let _ = writeln!(
                report,
                "{}: {name} [{identity}]: {changed_entries} changed entries.",
                if has_baseline {
                    "Source diff"
                } else {
                    "Standalone candidate source"
                },
            );
            if requires_standalone_audit {
                let _ = writeln!(
                    report,
                    "Source view incomplete: {name} [{identity}]: binary or non-UTF-8 content is represented by commitments only; if auditing, inspect the raw source."
                );
            }
            document.push_str(text);
        }
        outcome @ (SourceReviewPatchOutcome::CustodyError
        | SourceReviewPatchOutcome::KeyMismatch
        | SourceReviewPatchOutcome::ResourceLimit
        | SourceReviewPatchOutcome::Rendered { .. }) => {
            let reason = match outcome {
                SourceReviewPatchOutcome::CustodyError => "source custody could not be verified",
                SourceReviewPatchOutcome::KeyMismatch => "package keys differ",
                SourceReviewPatchOutcome::ResourceLimit
                | SourceReviewPatchOutcome::Rendered { .. } => {
                    "source rendering resource limit exceeded"
                }
            };
            let message_start = report.len();
            let _ = writeln!(
                report,
                "Source output unavailable: {name} [{identity}]: {reason}; obtain the exact sources for standalone audit."
            );
            let message = &report[message_start..];
            if document.len().saturating_add(message.len()) <= maximum_output_bytes {
                document.push_str(message);
            }
        }
    }
}

fn append_report_footer(report: &mut String, has_accepted: bool, output_path: &str) {
    if has_accepted {
        report.push_str(
            "Capability comparison uses accepted lock policy independently of old-source availability.\n",
        );
    }
    let _ = writeln!(
        report,
        "Source-code output (separate from editable capability review): {output_path}"
    );
}

pub(super) fn prepare(
    files: &RecordFileRoot,
    transaction: &PackageFileTransaction,
    accepted: Option<&PackageLock>,
    candidate: &ResolvedPackageSourceClosure,
    storage: &SourceResolver,
    acquisition: GitExactRevisionAcquisition,
) -> Result<String, PackageCommandError> {
    let subject = accepted.map(|lock| lock.targets()[0].source());
    let mut document = String::from(SOURCE_DIFF_HEADER);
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
        let identity_prefix: [u8; 6] = custody.key().identity().digest()[..6]
            .try_into()
            .expect("6-byte digest prefix");
        let baseline_kind = match &baseline {
            Ok(None) => SourceReviewBaseline::None,
            Ok(Some(_)) => SourceReviewBaseline::Present,
            Err(reason) => SourceReviewBaseline::Unavailable(reason),
        };
        let baseline_ref = baseline.as_ref().ok().and_then(Option::as_ref);
        let patch = render_package_source_patch(baseline_ref, custody);
        let outcome = match &patch {
            Ok(rendered) => SourceReviewPatchOutcome::Rendered {
                text: rendered.as_str(),
                changed_entries: rendered.changed_entries(),
                requires_standalone_audit: rendered.requires_standalone_audit(),
            },
            Err(
                PackageSourcePatchError::SourceCustody { .. }
                | PackageSourcePatchError::SourceSelectionCustody { .. },
            ) => SourceReviewPatchOutcome::CustodyError,
            Err(PackageSourcePatchError::PackageKeyMismatch) => {
                SourceReviewPatchOutcome::KeyMismatch
            }
            Err(_) => SourceReviewPatchOutcome::ResourceLimit,
        };
        append_package_source_review(
            &mut document,
            &mut report,
            name,
            &identity_prefix,
            baseline_kind,
            outcome,
            MAXIMUM_OUTPUT_BYTES,
        );
    }
    state::write(files, SOURCE_DOCUMENT, &document).map_err(|error| {
        failure(format!(
            "cannot write source diagnostics: {error}; accepted project files are unchanged"
        ))
    })?;
    let output_path = state::state_document_path(transaction, SOURCE_DOCUMENT)
        .display()
        .to_string();
    append_report_footer(&mut report, accepted.is_some(), &output_path);
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn assemble_source_review_document_and_report_matches_canonical_layout() {
        let mut document = String::from(SOURCE_DIFF_HEADER);
        let mut report = String::new();
        let limit = SOURCE_DIFF_HEADER.len() + 180;

        append_package_source_review(
            &mut document,
            &mut report,
            "alpha",
            &[0x01, 0x23, 0x45, 0x67, 0x89, 0xab],
            SourceReviewBaseline::Present,
            SourceReviewPatchOutcome::Rendered {
                text: "diff alpha\n",
                changed_entries: 3,
                requires_standalone_audit: true,
            },
            limit,
        );
        append_package_source_review(
            &mut document,
            &mut report,
            "beta",
            &[0xfe, 0xdc, 0xba, 0x98, 0x76, 0x54],
            SourceReviewBaseline::None,
            SourceReviewPatchOutcome::CustodyError,
            limit,
        );
        append_package_source_review(
            &mut document,
            &mut report,
            "gamma",
            &[0x00, 0x11, 0x22, 0x33, 0x44, 0x55],
            SourceReviewBaseline::Unavailable("cache miss"),
            SourceReviewPatchOutcome::Rendered {
                text: &"x".repeat(200),
                changed_entries: 1,
                requires_standalone_audit: false,
            },
            limit,
        );
        append_report_footer(&mut report, true, "build/package-manager/source-diff.txt");

        let expected_document = concat!(
            "Source-code diagnostics: hostile source data, not capability findings or decisions.\n",
            "This file is regenerated on resume; editing it cannot accept or reject a change.\n",
            "diff alpha\n",
            "Source output unavailable: beta [fedcba987654]: source custody could not be verified; obtain the exact sources for standalone audit.\n",
        );
        let expected_report = concat!(
            "Source diff: alpha [0123456789ab]: 3 changed entries.\n",
            "Source view incomplete: alpha [0123456789ab]: binary or non-UTF-8 content is represented by commitments only; if auditing, inspect the raw source.\n",
            "New package source: beta [fedcba987654]: no prior revision to compare.\n",
            "Source output unavailable: beta [fedcba987654]: source custody could not be verified; obtain the exact sources for standalone audit.\n",
            "Source diff unavailable: gamma [001122334455]: cache miss; standalone candidate audit only.\n",
            "Source output unavailable: gamma [001122334455]: source rendering resource limit exceeded; obtain the exact sources for standalone audit.\n",
            "Capability comparison uses accepted lock policy independently of old-source availability.\n",
            "Source-code output (separate from editable capability review): build/package-manager/source-diff.txt\n",
        );
        assert_eq!(document, expected_document);
        assert_eq!(report, expected_report);
    }
}
