//! Check each engine's observation against test expectations, then compare Psi and native.

// We evaluate each available engine (`Psi interpreter` and optionally `native`)
// independently against `TestExpectations` (normal return, exact stdout/stderr
// byte sequences, and declared file presence/contents), then under
// `TestExecution::Compare` cross-check the two observations for agreement.
//
// Notice the ordering in `compare_observations`: we check definite termination
// disagreement, stream byte differences, and file differences *before* returning
// `None` for an ambiguous native exit (`can_exit == true` with exit 0). That way
// a known stdout/stderr/file mismatch is never hidden behind an "ambiguous
// termination" error.

use super::TestExecution;
use super::observation::{
    EngineError, EngineRun, FileObservation, TestObservation, TestTermination,
};
mod streams;

use source_compiler::registered_tests::{TestExpectations, TestFileExpectation};
use streams::{ProgramStream, ProgramStreams, first_byte_difference};

fn check_expectations(run: &EngineRun, expected: &TestExpectations) -> Result<(), EngineError> {
    let observed = run.as_ref().map_err(Clone::clone)?;
    let termination = observed.termination.expect_return();
    let mut mismatches = Vec::new();
    for (stream, wanted, actual) in [
        (
            ProgramStream::Stdout,
            expected.stdout.as_deref(),
            &observed.stdout,
        ),
        (
            ProgramStream::Stderr,
            expected.stderr.as_deref(),
            &observed.stderr,
        ),
    ] {
        if let Some(bytes) = wanted
            && let Some(offset) = first_byte_difference(bytes, actual)
        {
            let show = |bytes: &[u8]| match bytes.get(offset) {
                Some(byte) => format!("{byte:#04x}"),
                None => "end of stream".into(),
            };
            mismatches.push(format!(
                "{} byte {offset}: expected {}, observed {}",
                stream.name(),
                show(bytes),
                show(actual)
            ));
        }
    }
    for (path, wanted) in &expected.files {
        let name = String::from_utf8_lossy(path);
        let Some(actual) = lookup_observed_file_index(&observed.files, path.as_slice())
            .map(|index| &observed.files[index].1)
        else {
            mismatches.push(format!("file `{name}` has no observation"));
            continue;
        };
        let difference = match wanted {
            TestFileExpectation::Observe => None,
            TestFileExpectation::Missing => expect_file_difference(None, actual),
            TestFileExpectation::Bytes(bytes) => expect_file_difference(Some(bytes), actual),
        };
        if let Some(difference) = difference {
            mismatches.push(format!("file `{name}` {difference}"));
        }
    }
    if mismatches.is_empty() {
        return termination;
    }
    if let Err(
        EngineError::Failed(reason)
        | EngineError::Incomplete(reason)
        | EngineError::Unavailable(reason),
    ) = termination
    {
        mismatches.push(reason.to_string());
    }
    Err(EngineError::Failed(mismatches.join("; ").into()))
}

// Fast-path endpoints before binary search because observed file rosters are
// sorted by path and typically have 1-2 entries.
fn lookup_observed_file_index<T>(files: &[(Vec<u8>, T)], path: &[u8]) -> Option<usize> {
    let first = files.first()?;
    match first.0.as_slice().cmp(path) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = files.len() - 1;
    if last_index == 0 {
        return None;
    }
    match files[last_index].0.as_slice().cmp(path) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return None;
    }
    files[1..last_index]
        .binary_search_by(|(entry_path, _)| entry_path.as_slice().cmp(path))
        .ok()
        .map(|offset| offset + 1)
}

fn format_byte(bytes: &[u8], offset: usize) -> String {
    bytes
        .get(offset)
        .map_or_else(|| "end of file".to_owned(), |byte| format!("{byte:#04x}"))
}

fn expect_file_difference(expected: Option<&[u8]>, observed: &FileObservation) -> Option<String> {
    match (expected, observed.as_bytes()) {
        (None, None) => None,
        (None, Some(bytes)) => Some(format!("expected missing, observed {} bytes", bytes.len())),
        (Some(bytes), None) => Some(format!("expected {} bytes, observed missing", bytes.len())),
        (Some(expected), Some(actual)) => first_byte_difference(expected, actual).map(|offset| {
            format!(
                "differs at byte {offset}: expected {}, observed {}",
                format_byte(expected, offset),
                format_byte(actual, offset)
            )
        }),
    }
}

fn compare_files(psi: &FileObservation, native: &FileObservation) -> Option<String> {
    match (psi, native) {
        (FileObservation::Absent, FileObservation::Absent) => None,
        (FileObservation::Absent, FileObservation::Present(_))
        | (FileObservation::Present(_), FileObservation::Absent) => Some(format!(
            "Psi observed {}, native observed {}",
            psi.describe(),
            native.describe()
        )),
        (FileObservation::Present(psi_bytes), FileObservation::Present(native_bytes)) => {
            first_byte_difference(psi_bytes, native_bytes).map(|offset| {
                format!(
                    "differs at byte {offset}: Psi {}, native {}",
                    format_byte(psi_bytes, offset),
                    format_byte(native_bytes, offset)
                )
            })
        }
    }
}

fn compare_observations(psi: &TestObservation, native: &TestObservation) -> Result<(), String> {
    let termination = match (&psi.termination, &native.termination) {
        (TestTermination::Psi(psi_term), TestTermination::Native(native_term)) => {
            native_term.matches(psi_term)
        }
        _ => {
            return Err(
                "native/Psi comparison unavailable because the two observations do not come from Psi and native"
                    .into(),
            );
        }
    };
    if termination == Some(false) {
        return Err("native/Psi comparison differs in termination".into());
    }
    let psi_streams = ProgramStreams {
        stdout: &psi.stdout,
        stderr: &psi.stderr,
    };
    let native_streams = ProgramStreams {
        stdout: &native.stdout,
        stderr: &native.stderr,
    };
    if let Some((stream, offset)) = native_streams.first_difference(psi_streams) {
        return Err(format!(
            "native/Psi comparison differs at {} byte {}",
            stream.name(),
            offset
        ));
    }
    if psi.files.len() != native.files.len()
        || psi
            .files
            .iter()
            .zip(&native.files)
            .any(|((psi_path, _), (native_path, _))| psi_path != native_path)
    {
        return Err(
            "native/Psi comparison unavailable because the observed file names differ".into(),
        );
    }
    for ((path, psi_file), (_, native_file)) in psi.files.iter().zip(&native.files) {
        if let Some(difference) = compare_files(psi_file, native_file) {
            return Err(format!(
                "native/Psi comparison for file `{}`: {difference}",
                String::from_utf8_lossy(path)
            ));
        }
    }
    if termination.is_none() {
        return Err(
            "native/Psi comparison unavailable because the host cannot distinguish the exact termination"
                .into(),
        );
    }
    Ok(())
}

fn compare(psi: &EngineRun, native: Option<&EngineRun>) -> Result<(), String> {
    let (Ok(psi), Some(Ok(native))) = (psi, native) else {
        return Err(
            "native/Psi comparison unavailable because both observations are required".into(),
        );
    };
    compare_observations(psi, native)
}

pub(super) fn assess(
    psi: EngineRun,
    native: Option<EngineRun>,
    execution: TestExecution,
    expected: &TestExpectations,
) -> Result<String, String> {
    let mut passed = Vec::new();
    let mut unavailable = Vec::new();
    let mut failures = Vec::new();
    let psi_verdict = ("Psi interpreter", check_expectations(&psi, expected));
    let native_verdict = native
        .as_ref()
        .map(|run| ("native", check_expectations(run, expected)));
    for (engine, result) in std::iter::once(psi_verdict).chain(native_verdict) {
        match result {
            Ok(()) => passed.push(engine),
            Err(EngineError::Failed(reason)) => {
                failures.push(format!("failed on the {engine} engine: {reason}"))
            }
            Err(EngineError::Incomplete(reason)) => failures.push(format!(
                "has an incomplete result on the {engine} engine: {reason}"
            )),
            Err(EngineError::Unavailable(reason)) => {
                unavailable.push(format!("{engine}: {reason}"))
            }
        }
    }
    let mut rows = failures;
    let mut failed = !rows.is_empty() || passed.is_empty();
    if !passed.is_empty() {
        rows.push(format!("passed on {}", passed.join(", ")));
    }
    if !unavailable.is_empty() {
        if passed.is_empty() && rows.is_empty() {
            rows.push(format!(
                "has no runnable engine ({}); the test run is incomplete",
                unavailable.join("; ")
            ));
        } else {
            rows.push(format!("not run on {}", unavailable.join("; ")));
        }
    }
    if execution == TestExecution::Compare {
        match compare(&psi, native.as_ref()) {
            Ok(()) => rows.push("native/Psi comparison agrees".into()),
            Err(reason) => {
                rows.push(reason);
                failed = true;
            }
        }
    }
    let summary = rows.join("; ");
    if failed { Err(summary) } else { Ok(summary) }
}

#[cfg(test)]
mod tests {
    use super::super::observation::{NativeTermination, PsiTermination};
    use super::*;
    use crate::observations::ProcessExitObservation;
    use std::sync::Arc;

    fn psi_run(
        termination: PsiTermination,
        stdout: &[u8],
        stderr: &[u8],
        files: impl IntoIterator<Item = (&'static [u8], FileObservation)>,
    ) -> EngineRun {
        let mut files: Vec<_> = files
            .into_iter()
            .map(|(path, state)| (path.to_vec(), state))
            .collect();
        files.sort_by(|left, right| left.0.cmp(&right.0));
        Ok(TestObservation {
            termination: TestTermination::Psi(termination),
            stdout: stdout.to_vec(),
            stderr: stderr.to_vec(),
            files,
        })
    }

    fn native_run(
        status: ProcessExitObservation,
        can_exit: bool,
        stdout: &[u8],
        stderr: &[u8],
        files: impl IntoIterator<Item = (&'static [u8], FileObservation)>,
    ) -> EngineRun {
        let mut files: Vec<_> = files
            .into_iter()
            .map(|(path, state)| (path.to_vec(), state))
            .collect();
        files.sort_by(|left, right| left.0.cmp(&right.0));
        Ok(TestObservation {
            termination: TestTermination::Native(NativeTermination {
                target: target::TargetProfile::LinuxX64,
                status,
                can_exit,
            }),
            stdout: stdout.to_vec(),
            stderr: stderr.to_vec(),
            files,
        })
    }

    #[test]
    fn equal_returns_cannot_hide_binary_stream_differences() {
        let psi = psi_run(PsiTermination::Returned, &[4, 0, 255], &[9], []);
        let native = native_run(
            ProcessExitObservation::Exited(0),
            false,
            &[4, 0, 254],
            &[8],
            [],
        );
        let error = assess(
            psi,
            Some(native),
            TestExecution::Compare,
            &Default::default(),
        )
        .unwrap_err();
        assert!(
            error.contains("passed on Psi interpreter, native"),
            "{error}"
        );
        assert!(error.contains("differs at stdout byte 2"), "{error}");
    }

    #[test]
    fn identical_wrong_stdout_reports_agreement_and_fails_both_engines() {
        let expected = TestExpectations {
            stdout: Some(Arc::from(&b"42"[..])),
            stderr: None,
            files: Vec::new(),
        };
        let psi = psi_run(PsiTermination::Returned, b"99", b"", []);
        let native = native_run(ProcessExitObservation::Exited(0), false, b"99", b"", []);
        let error = assess(psi, Some(native), TestExecution::Compare, &expected).unwrap_err();
        assert!(
            error.contains(
                "failed on the Psi interpreter engine: stdout byte 0: expected 0x34, observed 0x39"
            ),
            "{error}"
        );
        assert!(
            error.contains(
                "failed on the native engine: stdout byte 0: expected 0x34, observed 0x39"
            ),
            "{error}"
        );
        assert!(error.contains("native/Psi comparison agrees"), "{error}");
    }

    #[test]
    fn absent_and_empty_files_are_distinct_in_both_comparison_and_expectations() {
        let path = b"disk.img".as_slice();
        let observe = TestExpectations {
            stdout: None,
            stderr: None,
            files: vec![(path.to_vec(), TestFileExpectation::Observe)],
        };
        let psi_missing = psi_run(
            PsiTermination::Returned,
            b"",
            b"",
            [(path, FileObservation::Absent)],
        );
        let native_empty = native_run(
            ProcessExitObservation::Exited(0),
            false,
            b"",
            b"",
            [(path, FileObservation::Present(Vec::new()))],
        );
        let error = assess(
            psi_missing,
            Some(native_empty),
            TestExecution::Compare,
            &observe,
        )
        .unwrap_err();
        assert!(
            error.contains("passed on Psi interpreter, native"),
            "{error}"
        );
        assert!(
            error.contains(
                "native/Psi comparison for file `disk.img`: Psi observed missing, native observed empty file (0 bytes)"
            ),
            "{error}"
        );

        let psi_empty = psi_run(
            PsiTermination::Returned,
            b"",
            b"",
            [(path, FileObservation::Present(Vec::new()))],
        );
        let native_missing = native_run(
            ProcessExitObservation::Exited(0),
            false,
            b"",
            b"",
            [(path, FileObservation::Absent)],
        );
        let error = assess(
            psi_empty.clone(),
            Some(native_missing),
            TestExecution::Compare,
            &observe,
        )
        .unwrap_err();
        assert!(
            error.contains(
                "native/Psi comparison for file `disk.img`: Psi observed empty file (0 bytes), native observed missing"
            ),
            "{error}"
        );

        let expect_missing = TestExpectations {
            stdout: None,
            stderr: None,
            files: vec![(path.to_vec(), TestFileExpectation::Missing)],
        };
        let native_empty = native_run(
            ProcessExitObservation::Exited(0),
            false,
            b"",
            b"",
            [(path, FileObservation::Present(Vec::new()))],
        );
        let error = assess(
            psi_empty,
            Some(native_empty),
            TestExecution::Compare,
            &expect_missing,
        )
        .unwrap_err();
        assert!(
            error.contains("failed on the Psi interpreter engine: file `disk.img` expected missing, observed 0 bytes"),
            "{error}"
        );
        assert!(
            error.contains(
                "failed on the native engine: file `disk.img` expected missing, observed 0 bytes"
            ),
            "{error}"
        );
        assert!(error.contains("native/Psi comparison agrees"), "{error}");

        let psi_bytes = psi_run(
            PsiTermination::Returned,
            b"",
            b"",
            [(path, FileObservation::Present(b"abC".to_vec()))],
        );
        let native_bytes = native_run(
            ProcessExitObservation::Exited(0),
            false,
            b"",
            b"",
            [(path, FileObservation::Present(b"abD".to_vec()))],
        );
        let error = assess(
            psi_bytes,
            Some(native_bytes),
            TestExecution::Compare,
            &observe,
        )
        .unwrap_err();
        assert!(
            error.contains("native/Psi comparison for file `disk.img`: differs at byte 2: Psi 0x43, native 0x44"),
            "{error}"
        );
    }

    #[test]
    fn empty_stderr_requires_silence_even_when_engines_agree() {
        let compare = |stderr| {
            assess(
                psi_run(PsiTermination::Returned, b"", b"\0", []),
                Some(native_run(
                    ProcessExitObservation::Exited(0),
                    false,
                    b"",
                    b"\0",
                    [],
                )),
                TestExecution::Compare,
                &TestExpectations {
                    stderr,
                    ..Default::default()
                },
            )
        };
        compare(None).unwrap();
        let error = compare(Some(Arc::from(&b""[..]))).unwrap_err();
        assert_eq!(
            error
                .matches("stderr byte 0: expected end of stream, observed 0x00")
                .count(),
            2,
            "{error}"
        );
        assert!(error.contains("comparison agrees"), "{error}");
    }

    #[test]
    fn each_declared_output_needs_its_own_observation_and_exact_bytes() {
        let expected = TestExpectations {
            files: vec![
                (b"a".to_vec(), TestFileExpectation::Missing),
                (
                    b"b".to_vec(),
                    TestFileExpectation::Bytes(Arc::from(&b"\0\xff"[..])),
                ),
                (b"c".to_vec(), TestFileExpectation::Observe),
            ],
            ..Default::default()
        };
        let files = [
            (b"a".as_slice(), FileObservation::Absent),
            (b"b".as_slice(), FileObservation::Present(vec![0, 255])),
            (b"c".as_slice(), FileObservation::Absent),
        ];
        let compare = |observations: &[(&'static [u8], FileObservation)]| {
            assess(
                psi_run(PsiTermination::Returned, b"", b"", files.clone()),
                Some(native_run(
                    ProcessExitObservation::Exited(0),
                    false,
                    b"",
                    b"",
                    observations.iter().cloned(),
                )),
                TestExecution::Compare,
                &expected,
            )
        };
        compare(&files).unwrap();
        let missing = compare(&files[..2]).unwrap_err();
        assert!(missing.contains("file `c` has no observation"), "{missing}");
        assert!(missing.contains("observed file names differ"), "{missing}");
        let mut truncated = files.clone();
        truncated[1].1 = FileObservation::Present(vec![0]);
        let error = compare(&truncated).unwrap_err();
        assert!(error.contains("failed on the native engine: file `b` differs at byte 1: expected 0xff, observed end of file"), "{error}");
        assert!(error.contains("passed on Psi interpreter"), "{error}");
        assert!(error.contains("Psi 0xff, native end of file"), "{error}");
    }

    #[test]
    fn identical_output_cannot_prove_a_return_when_exit_zero_is_possible() {
        let compare = |can_exit| {
            assess(
                psi_run(PsiTermination::Returned, b"done", b"", []),
                Some(native_run(
                    ProcessExitObservation::Exited(0),
                    can_exit,
                    b"done",
                    b"",
                    [],
                )),
                TestExecution::Compare,
                &Default::default(),
            )
        };
        compare(false).unwrap();
        let error = compare(true).unwrap_err();
        assert!(
            error.contains("incomplete result on the native engine"),
            "{error}"
        );
        assert!(error.contains("comparison unavailable"), "{error}");
    }

    #[test]
    fn a_different_visible_exit_status_proves_disagreement() {
        let native = NativeTermination {
            target: target::TargetProfile::LinuxX64,
            status: ProcessExitObservation::Exited(7),
            can_exit: true,
        };
        assert_eq!(native.matches(&PsiTermination::Exited(23)), Some(false));
        assert_eq!(native.matches(&PsiTermination::Returned), Some(false));
    }

    #[test]
    fn an_ambiguous_exit_cannot_hide_a_known_stream_difference() {
        let native = native_run(ProcessExitObservation::Exited(0), true, &[], b"1", []);
        let psi = psi_run(PsiTermination::Returned, &[], b"2", []);
        let error = assess(
            psi,
            Some(native),
            TestExecution::Compare,
            &Default::default(),
        )
        .unwrap_err();
        assert!(error.contains("differs at stderr byte 0"), "{error}");
    }

    #[test]
    fn a_single_pass_is_incomplete_only_when_both_engines_were_requested() {
        let run = |mode| {
            assess(
                psi_run(PsiTermination::Returned, &[], &[], []),
                Some(Err(EngineError::Unavailable("cross target".into()))),
                mode,
                &Default::default(),
            )
        };
        assert!(
            run(TestExecution::Available)
                .unwrap()
                .contains("cross target")
        );
        let incomplete = run(TestExecution::Compare).unwrap_err();
        assert!(
            incomplete.contains("comparison unavailable"),
            "{incomplete}"
        );
        assert!(incomplete.contains("cross target"), "{incomplete}");
    }
}
