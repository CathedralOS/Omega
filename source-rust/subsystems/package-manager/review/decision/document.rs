// Renders restartable, byte-bounded package review documents and recovers edited
// decisions by streaming the canonical template against user text.

use super::{
    PackagePolicyDecision, PackagePolicyDecisionError, PackagePolicyDecisionSubject,
    PackagePolicyResolution, ReviewOnlyRootPolicyDisposition, resolve_package_policy_decisions,
};
use crate::Hex;
use crate::lock::{PackageAcceptanceRow, PackageCheckedContext};
use crate::review::rendering::{
    GitFields::Positional, checked_context, package_key, resolution, source_lineage,
};
use crate::review::timings;
use crate::review::{
    PackagePolicyChangeKind, PackagePolicyChangeSet, PackagePolicyDependencyPath,
    PackagePolicyReplacementSite,
};
use build_consent::source_acquisition::SourceLineage;
use package_compilation::build_execution::RestrictedBuildRequest;
use std::fmt::{self, Write};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PackagePolicyReviewError {
    ByteLimit,
    AllocationFailed,
    ChangedFindings,
    InvalidDecision,
    UnresolvedDecision(PackagePolicyDecisionSubject),
    Decisions(PackagePolicyDecisionError),
}

impl fmt::Display for PackagePolicyReviewError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ByteLimit => formatter.write_str("package review document exceeds its byte limit"),
            Self::AllocationFailed => formatter.write_str("package review document allocation failed"),
            Self::ChangedFindings => formatter.write_str(
                "package review findings or framing changed; regenerate the document and edit only decisions",
            ),
            Self::InvalidDecision => formatter.write_str("package review decision must be accept or reject"),
            Self::UnresolvedDecision(subject) => write!(formatter, "package review decision remains pending: {subject:?}"),
            Self::Decisions(error) => error.fmt(formatter),
        }
    }
}

impl std::error::Error for PackagePolicyReviewError {}

pub(crate) fn render_package_policy_review(
    changes: &PackagePolicyChangeSet,
    maximum_bytes: usize,
) -> Result<String, PackagePolicyReviewError> {
    let _stage = timings::stage("review_document_rendering");
    let mut output = Output::new(maximum_bytes);
    let result = render(&mut output, changes);
    Ok(output.finish(result)?.text)
}

pub(crate) fn recover_package_policy_review(
    changes: &PackagePolicyChangeSet,
    text: &str,
    maximum_bytes: usize,
) -> Result<PackagePolicyResolution, PackagePolicyReviewError> {
    let _stage = timings::stage("review_document_recovery");
    use PackagePolicyReviewError as Error;
    if text.len() > maximum_bytes {
        return Err(Error::ByteLimit);
    }
    // We require canonical LF line endings and a terminating newline so CRLF
    // rewrites or truncated files fail as changed findings rather than matching
    // partial lines.
    if !text.ends_with('\n') || text.as_bytes().contains(&b'\r') {
        return Err(Error::ChangedFindings);
    }
    let mut verifier = RecoveryVerifier::new(text, maximum_bytes);
    let result = render(&mut verifier, changes);
    verifier.finish(result, changes)
}

trait ReviewSink: Write {
    fn choice(&mut self, subject: PackagePolicyDecisionSubject) -> fmt::Result;
}

struct Output {
    text: String,
    maximum_bytes: usize,
    error: Option<PackagePolicyReviewError>, // Carries the concrete cause past `fmt::Write`'s unit `fmt::Error`.
}

impl Output {
    fn new(maximum_bytes: usize) -> Self {
        Self {
            text: String::new(),
            maximum_bytes,
            error: None,
        }
    }

    fn finish(self, result: fmt::Result) -> Result<Self, PackagePolicyReviewError> {
        result.map_err(|_| {
            self.error
                .unwrap_or(PackagePolicyReviewError::AllocationFailed)
        })?;
        Ok(self)
    }
}

impl ReviewSink for Output {
    fn choice(&mut self, subject: PackagePolicyDecisionSubject) -> fmt::Result {
        use PackagePolicyDecisionSubject as Subject;
        match subject {
            Subject::RootRole => self.write_str("decision root-role pending\n"),
            Subject::SourceReplacement(digest) => {
                writeln!(self, "decision source-replacement {} pending", Hex(&digest))
            }
            Subject::Row(digest) => writeln!(self, "decision row {} pending", Hex(&digest)),
        }
    }
}

impl Write for Output {
    fn write_str(&mut self, value: &str) -> fmt::Result {
        if value.len() > self.maximum_bytes.saturating_sub(self.text.len()) {
            self.error = Some(PackagePolicyReviewError::ByteLimit);
            return Err(fmt::Error);
        }
        self.text.try_reserve(value.len()).map_err(|_| {
            self.error = Some(PackagePolicyReviewError::AllocationFailed);
            fmt::Error
        })?;
        self.text.push_str(value);
        Ok(())
    }
}

/// Streams rendered review lines directly against the user-edited document
/// without allocating the canonical template string or a separate subject list.
struct RecoveryVerifier<'a> {
    remaining: &'a str, // Unconsumed LF-delimited suffix of the user-edited document.
    current_line: String, // Buffers partial `write_str` fragments until the next `\n`.
    generated_bytes: usize, // Counts canonical template bytes (with `pending`), not edited text length.
    maximum_bytes: usize,
    decisions: Vec<PackagePolicyDecision>,
    unresolved: Option<PackagePolicyDecisionSubject>, // First `pending` subject; kept so structural mismatches still take priority.
    error: Option<PackagePolicyReviewError>, // Carries the concrete cause past `fmt::Write`'s unit `fmt::Error`.
}

impl<'a> RecoveryVerifier<'a> {
    fn new(text: &'a str, maximum_bytes: usize) -> Self {
        Self {
            remaining: text,
            current_line: String::new(),
            generated_bytes: 0,
            maximum_bytes,
            decisions: Vec::new(),
            unresolved: None,
            error: None,
        }
    }

    fn charge_generated(&mut self, length: usize) -> fmt::Result {
        if length > self.maximum_bytes.saturating_sub(self.generated_bytes) {
            self.error = Some(PackagePolicyReviewError::ByteLimit);
            return Err(fmt::Error);
        }
        self.generated_bytes += length;
        Ok(())
    }

    fn next_actual_line(&mut self) -> Result<&'a str, fmt::Error> {
        let Some((line, rest)) = self.remaining.split_once('\n') else {
            self.error = Some(PackagePolicyReviewError::ChangedFindings);
            return Err(fmt::Error);
        };
        self.remaining = rest;
        Ok(line)
    }

    fn verify_expected_line(&mut self, final_fragment: &str) -> fmt::Result {
        let fragmented = !self.current_line.is_empty();
        if fragmented {
            self.push_fragment(final_fragment)?;
        }
        let actual_line = self.next_actual_line()?;
        let expected = if fragmented {
            self.current_line.as_str()
        } else {
            final_fragment
        };
        // A mismatched `comparison ` line means the user is resuming a review
        // for a different change set, which callers report distinctly from
        // edited findings within the same comparison.
        if actual_line != expected {
            self.error = Some(if expected.starts_with("comparison ") {
                PackagePolicyReviewError::Decisions(PackagePolicyDecisionError::WrongComparison)
            } else {
                PackagePolicyReviewError::ChangedFindings
            });
            return Err(fmt::Error);
        }
        self.current_line.clear();
        Ok(())
    }

    fn push_fragment(&mut self, fragment: &str) -> fmt::Result {
        self.current_line.try_reserve(fragment.len()).map_err(|_| {
            self.error = Some(PackagePolicyReviewError::AllocationFailed);
            fmt::Error
        })?;
        self.current_line.push_str(fragment);
        Ok(())
    }

    fn finish(
        self,
        result: fmt::Result,
        changes: &PackagePolicyChangeSet,
    ) -> Result<PackagePolicyResolution, PackagePolicyReviewError> {
        use PackagePolicyReviewError as Error;
        result.map_err(|_| self.error.unwrap_or(Error::AllocationFailed))?;
        debug_assert!(self.current_line.is_empty());
        if !self.remaining.is_empty() {
            return Err(Error::ChangedFindings);
        }
        if let Some(subject) = self.unresolved {
            return Err(Error::UnresolvedDecision(subject));
        }
        resolve_package_policy_decisions(changes, changes.fingerprint().digest(), &self.decisions)
            .map_err(Error::Decisions)
    }
}

impl Write for RecoveryVerifier<'_> {
    fn write_str(&mut self, mut value: &str) -> fmt::Result {
        self.charge_generated(value.len())?;
        while let Some((line_part, rest)) = value.split_once('\n') {
            self.verify_expected_line(line_part)?;
            value = rest;
        }
        if !value.is_empty() {
            self.push_fragment(value)?;
        }
        Ok(())
    }
}

impl ReviewSink for RecoveryVerifier<'_> {
    fn choice(&mut self, subject: PackagePolicyDecisionSubject) -> fmt::Result {
        use PackagePolicyDecisionSubject as Subject;
        debug_assert!(self.current_line.is_empty());
        let (kind_prefix, digest_bytes, template_len) = match subject {
            Subject::RootRole => (
                "decision root-role ",
                None,
                "decision root-role pending\n".len(),
            ),
            Subject::SourceReplacement(digest) => (
                "decision source-replacement ",
                Some(digest),
                "decision source-replacement ".len() + 64 + " pending\n".len(),
            ),
            Subject::Row(digest) => (
                "decision row ",
                Some(digest),
                "decision row ".len() + 64 + " pending\n".len(),
            ),
        };
        // Charge the canonical `pending` template length rather than the user's
        // edited line so recovery enforces the exact same byte ceiling as rendering.
        self.charge_generated(template_len)?;
        let actual_line = self.next_actual_line()?;
        let Some(after_kind) = actual_line.strip_prefix(kind_prefix) else {
            self.error = Some(PackagePolicyReviewError::ChangedFindings);
            return Err(fmt::Error);
        };
        let token = if let Some(digest) = digest_bytes {
            let encoded = crate::lock::hex::encode_hex_digest(&digest);
            let Some(after_digest) = after_kind.as_bytes().strip_prefix(&encoded) else {
                self.error = Some(PackagePolicyReviewError::ChangedFindings);
                return Err(fmt::Error);
            };
            let Some(after_space) = after_digest.strip_prefix(b" ") else {
                self.error = Some(PackagePolicyReviewError::ChangedFindings);
                return Err(fmt::Error);
            };
            std::str::from_utf8(after_space).map_err(|_| {
                self.error = Some(PackagePolicyReviewError::InvalidDecision);
                fmt::Error
            })?
        } else {
            after_kind
        };
        let disposition = match token {
            "accept" => ReviewOnlyRootPolicyDisposition::AcceptCandidateChange,
            "reject" => ReviewOnlyRootPolicyDisposition::RejectCandidateChange,
            "pending" => {
                self.unresolved.get_or_insert(subject);
                return Ok(());
            }
            _ => {
                self.error = Some(PackagePolicyReviewError::InvalidDecision);
                return Err(fmt::Error);
            }
        };
        self.decisions.try_reserve(1).map_err(|_| {
            self.error = Some(PackagePolicyReviewError::AllocationFailed);
            fmt::Error
        })?;
        self.decisions.push(PackagePolicyDecision {
            subject,
            disposition,
        });
        Ok(())
    }
}

fn render<S: ReviewSink>(output: &mut S, changes: &PackagePolicyChangeSet) -> fmt::Result {
    writeln!(
        output,
        "omega-package-review 1\ncomparison {}",
        Hex(&changes.fingerprint().digest())
    )?;
    writeln!(
        output,
        "# Edit each pending decision to accept or reject. Findings are generated."
    )?;
    writeln!(
        output,
        "# Decisions record project acceptance, not proof that an audit occurred."
    )?;
    match changes.baseline_source_subject() {
        Some(subject) => writeln!(output, "baseline {}", Hex(subject.as_bytes()))?,
        None => writeln!(output, "baseline none")?,
    }
    writeln!(
        output,
        "candidate {}",
        Hex(changes.candidate_source_subject().as_bytes())
    )?;
    writeln!(output, "audit-recommended {}", changes.audit_recommended())?;

    if let Some(change) = changes.root_role_change() {
        writeln!(
            output,
            "\nroot-role-change {}",
            change.broken_contract().as_str()
        )?;
        package_key(output, "root", change.root(), Positional)?;
        writeln!(
            output,
            "- role {}\n+ role {}",
            role(change.baseline_role()),
            role(change.candidate_role())
        )?;
        output.choice(PackagePolicyDecisionSubject::RootRole)?;
    }
    for replacement in changes.source_replacements() {
        writeln!(output, "\nsource-replacement")?;
        match replacement.site() {
            PackagePolicyReplacementSite::Root => writeln!(output, "binding root")?,
            PackagePolicyReplacementSite::Dependency {
                requester,
                purpose,
                alias,
            } => {
                package_key(output, "requester", requester, Positional)?;
                writeln!(output, "purpose {}", purpose.name())?;
                writeln!(output, "binding {:?}", alias.as_str())?;
            }
        }
        package_key(output, "- package", replacement.baseline(), Positional)?;
        package_key(output, "+ package", replacement.candidate(), Positional)?;
        output.choice(PackagePolicyDecisionSubject::SourceReplacement(
            replacement.fingerprint().digest(),
        ))?;
    }
    for package in changes.packages() {
        writeln!(output)?;
        package_key(output, "package", package.key(), Positional)?;
        optional(
            output,
            "- source",
            package.baseline_resolution(),
            |output, value| resolution(output, "- source", value),
        )?;
        optional(
            output,
            "+ source",
            package.candidate_resolution(),
            |output, value| resolution(output, "+ source", value),
        )?;
        path(output, "- path", package.baseline_path())?;
        path(output, "+ path", package.candidate_path())?;
        purposes(output, "-", package.baseline_occurrence_contexts())?;
        purposes(output, "+", package.candidate_occurrence_contexts())?;
        for context in package.baseline_occurrence_contexts() {
            checked_context(output, "-", *context)?;
        }
        for context in package.candidate_occurrence_contexts() {
            checked_context(output, "+", *context)?;
        }
        writeln!(
            output,
            "occurrence-contexts-changed {}",
            package.occurrence_contexts_changed()
        )?;
        writeln!(output, "source-changed {}", package.source_changed())?;
        writeln!(
            output,
            "source-association-changed {}",
            package.source_association_changed()
        )?;
        writeln!(output, "audit-recommended {}", package.audit_recommended())?;
        for request in package.restricted_build_requests() {
            build_request(output, request)?;
        }
        for row in package.rows() {
            let change = match row.change() {
                PackagePolicyChangeKind::Added => "added",
                PackagePolicyChangeKind::Removed => "removed",
                PackagePolicyChangeKind::Changed => "changed",
            };
            writeln!(output, "change {} {change}", row.kind().as_str())?;
            optional(
                output,
                "- occurrence",
                row.baseline_context(),
                |output, context| checked_context(output, "-", context),
            )?;
            optional(
                output,
                "+ occurrence",
                row.candidate_context(),
                |output, context| checked_context(output, "+", context),
            )?;
            writeln!(output, "audit-recommended {}", row.audit_recommended())?;
            policy(output, "-", row.baseline())?;
            policy(output, "+", row.candidate())?;
            if row.requires_decision() {
                output.choice(PackagePolicyDecisionSubject::Row(
                    row.fingerprint().digest(),
                ))?;
            }
        }
        writeln!(output, "end-package")?;
    }
    writeln!(output, "end-review")
}

fn purposes<W: Write>(
    output: &mut W,
    prefix: &str,
    values: &[PackageCheckedContext],
) -> fmt::Result {
    write!(output, "{prefix} purposes")?;
    if values.is_empty() {
        write!(output, " none")?;
    } else {
        for value in values {
            write!(output, " {}", value.purpose().name())?;
        }
    }
    writeln!(output)
}

pub(crate) fn render_build_request(
    request: &RestrictedBuildRequest,
    maximum_bytes: usize,
) -> Result<String, PackagePolicyReviewError> {
    let mut output = Output::new(maximum_bytes);
    let result = build_request(&mut output, request);
    Ok(output.finish(result)?.text)
}

fn build_request<W: Write>(output: &mut W, request: &RestrictedBuildRequest) -> fmt::Result {
    use package_compilation::build_execution::{
        RestrictedBuildGrant, RestrictedBuildGrantRoot, RestrictedBuildOperation,
    };
    let operation = match request.operation() {
        RestrictedBuildOperation::ProgramLaunch(_) => "program-launch",
        RestrictedBuildOperation::SendDatagram { .. } => "send-datagram",
        RestrictedBuildOperation::ReceiveDatagram { .. } => "receive-datagram-reply",
        RestrictedBuildOperation::ScopedFilesystemExecution => "scoped-filesystem-execution",
        RestrictedBuildOperation::UnscopedFilesystemExecution => "unscoped-filesystem-execution",
    };
    writeln!(output, "build-request {operation}")?;
    if let Some(path) = request.call_path() {
        writeln!(output, "call-path {}", path.escape_debug())?;
    }
    if let Some(peer) = request.operation().datagram_peer() {
        writeln!(
            output,
            "network-peer {} max-datagram-bytes {}",
            peer.address(),
            peer.max_datagram_bytes()
        )?;
        for class in peer.physical_authority() {
            writeln!(output, "physical-authority {class:?}")?;
        }
    }
    if let RestrictedBuildOperation::ProgramLaunch(program) = request.operation() {
        writeln!(
            output,
            "program {:?} sha256 {} timeout-ms {}",
            program.logical_path,
            Hex(&program.image_sha256),
            program.timeout_ms
        )?;
        for (access, paths) in [("read", &program.readable), ("write", &program.writable)] {
            for path in paths {
                writeln!(
                    output,
                    "program-{access} {:?}",
                    String::from_utf8_lossy(path)
                )?;
            }
        }
    }
    let grant = |output: &mut W, access: &str, grant: &RestrictedBuildGrant| {
        write!(output, "{access} ")?;
        match grant.root() {
            RestrictedBuildGrantRoot::SourceInventory => write!(output, "source-inventory")?,
            RestrictedBuildGrantRoot::StagedOutput => write!(output, "staged-output")?,
            RestrictedBuildGrantRoot::Other(identity) => write!(output, "grant-root-{identity}")?,
        }
        if grant.narrowed() {
            write!(output, " narrowed")?;
        }
        if let Some(captured) = grant.captured() {
            write!(
                output,
                " captured entries={} bytes={}",
                captured.entry_count(),
                captured.file_bytes()
            )?;
        }
        writeln!(output)
    };
    for entry in request.read_grants() {
        grant(output, "read", entry)?;
    }
    for entry in request.write_grants() {
        grant(output, "write", entry)?;
    }
    let bounds = request.bounds();
    match bounds.filesystem_sponsor_limits() {
        Some(limits) => writeln!(
            output,
            "bounds filesystem-sponsor entries={} logical-bytes={} extent={}",
            limits.maximum_entries,
            limits.maximum_total_logical_bytes,
            limits.maximum_object_extent
        )?,
        None => writeln!(output, "bounds filesystem-sponsor none")?,
    }
    match bounds.evaluation_sponsor_limits() {
        Some(limits) => writeln!(
            output,
            "bounds evaluation-sponsor work={} log-bytes={} filesystem-attempts={} \
             filesystem-handles={} live-cells={} live-text-bytes={} result-cells={} \
             result-text-bytes={}",
            limits.work_budget(),
            limits.maximum_build_log_bytes(),
            limits.maximum_filesystem_operation_attempts(),
            limits.maximum_live_filesystem_handles(),
            limits.maximum_live_cells(),
            limits.maximum_live_text_bytes(),
            limits.maximum_result_cells(),
            limits.maximum_result_text_bytes()
        )?,
        None => writeln!(output, "bounds evaluation-sponsor none")?,
    }
    for name in bounds.required_outputs() {
        writeln!(output, "required-output {}", String::from_utf8_lossy(name))?;
    }
    writeln!(output, "artifact-only {}", bounds.artifact_only())?;
    let profile = |profile: Option<target::TargetProfile>| {
        profile
            .map(|profile| profile.target_name())
            .unwrap_or("none")
    };
    writeln!(
        output,
        "build-profile {}",
        profile(request.build_execution_profile())
    )?;
    writeln!(
        output,
        "target {}",
        profile(request.selected_target_profile())
    )?;
    writeln!(output, "end-build-request")
}

fn role(role: crate::declarations::BuildDeclarationKind) -> &'static str {
    use crate::declarations::BuildDeclarationKind;
    match role {
        BuildDeclarationKind::Package => "package",
        BuildDeclarationKind::Application => "application",
        BuildDeclarationKind::SharedLibrary => "shared_library",
        BuildDeclarationKind::Workspace => "workspace",
    }
}

fn policy<W: Write>(
    output: &mut W,
    prefix: &str,
    row: Option<&PackageAcceptanceRow>,
) -> fmt::Result {
    match row {
        Some(row) => {
            for line in row.canonical_text().lines() {
                writeln!(output, "{prefix} {line}")?;
            }
            Ok(())
        }
        None => writeln!(output, "{prefix} none"),
    }
}

pub(crate) fn render_build_lineage(
    lineage: &SourceLineage,
    maximum_bytes: usize,
) -> Result<String, PackagePolicyReviewError> {
    let mut output = Output::new(maximum_bytes);
    let result = source_lineage(&mut output, lineage, Positional);
    Ok(output.finish(result)?.text)
}

fn path<W: Write>(
    output: &mut W,
    prefix: &str,
    path: Option<&PackagePolicyDependencyPath>,
) -> fmt::Result {
    let Some(path) = path else {
        return writeln!(output, "{prefix} none");
    };
    write!(output, "{prefix} {}", Hex(&path.root().digest()))?;
    for step in path.steps() {
        write!(
            output,
            " -> {:?} {}",
            step.alias(),
            Hex(&step.target().digest())
        )?;
    }
    writeln!(output)
}

// An absent value renders as `{prefix} none`.
fn optional<W: Write, T>(
    output: &mut W,
    prefix: &str,
    value: Option<T>,
    render: impl FnOnce(&mut W, T) -> fmt::Result,
) -> fmt::Result {
    match value {
        Some(value) => render(output, value),
        None => writeln!(output, "{prefix} none"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn complete_and_fragmented_review_lines_report_the_same_mismatch() {
        for (line, expected_error) in [
            (
                "comparison 07\n",
                PackagePolicyReviewError::Decisions(PackagePolicyDecisionError::WrongComparison),
            ),
            (
                "finding original\n",
                PackagePolicyReviewError::ChangedFindings,
            ),
        ] {
            for split in [0, 4, line.len() - 1] {
                let mut verifier = RecoveryVerifier::new("changed\n", 4096);
                verifier.write_str(&line[..split]).unwrap();
                assert!(verifier.write_str(&line[split..]).is_err());
                assert_eq!(verifier.error.as_ref(), Some(&expected_error));
            }
        }
    }

    #[test]
    fn streaming_recovery_verifier_matches_split_writes_and_refusals() {
        let row_subject = PackagePolicyDecisionSubject::Row([0x2a; 32]);
        let hex_row = "2a".repeat(32);
        let edited = format!(
            "omega-package-review 1\ncomparison 07\nfinding part-a part-b\ndecision root-role accept\ndecision row {hex_row} reject\n"
        );
        let mut verifier = RecoveryVerifier::new(&edited, 4096);
        writeln!(verifier, "omega-package-review 1").unwrap();
        writeln!(verifier, "comparison 07").unwrap();
        write!(verifier, "finding part-a ").unwrap();
        writeln!(verifier, "part-b").unwrap();
        verifier
            .choice(PackagePolicyDecisionSubject::RootRole)
            .unwrap();
        verifier.choice(row_subject).unwrap();
        assert!(verifier.remaining.is_empty());
        assert!(verifier.unresolved.is_none());
        assert_eq!(verifier.decisions.len(), 2);
        assert_eq!(
            verifier.decisions[0].disposition,
            ReviewOnlyRootPolicyDisposition::AcceptCandidateChange
        );
        assert_eq!(
            verifier.decisions[1].disposition,
            ReviewOnlyRootPolicyDisposition::RejectCandidateChange
        );

        let wrong_comparison = "omega-package-review 1\ncomparison 99\n";
        let mut bad = RecoveryVerifier::new(wrong_comparison, 4096);
        writeln!(bad, "omega-package-review 1").unwrap();
        assert!(writeln!(bad, "comparison 07").is_err());
        assert_eq!(
            bad.error,
            Some(PackagePolicyReviewError::Decisions(
                PackagePolicyDecisionError::WrongComparison
            ))
        );

        let invalid_token = format!("decision row {hex_row} maybe\n");
        let mut bad_tok = RecoveryVerifier::new(&invalid_token, 4096);
        assert!(bad_tok.choice(row_subject).is_err());
        assert_eq!(
            bad_tok.error,
            Some(PackagePolicyReviewError::InvalidDecision)
        );
    }
}
