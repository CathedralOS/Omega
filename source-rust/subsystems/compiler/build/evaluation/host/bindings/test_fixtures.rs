// Support module for `host::bindings` that validates and retains test-group
// stream and file fixtures while the registering Build's byte views are live.

use super::*;
use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use source_compiler::registered_tests::{
    TestExpectations, TestFileExpectation, TestInvocationInputs,
};

#[derive(Default)]
pub(super) struct TestFixture {
    stdin: Option<Retained<Arc<[u8]>>>,
    stdout: Option<Retained<Arc<[u8]>>>,
    stderr: Option<Retained<Arc<[u8]>>>,
    initial_files: Vec<(Vec<u8>, Retained<Arc<[u8]>>)>, // Sorted ascending by relative path; last write wins.
    expected_files: Vec<(Vec<u8>, Retained<TestFileExpectation>)>, // Sorted ascending by relative path; last write wins.
}

// Check the tail first before binary-searching: Build scripts usually register
// fixture paths in ascending order, so appending avoids shifting and search.
fn lookup_sorted_tail_first_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(last) = slice.last() else {
        return Err(0);
    };
    let last_index = slice.len() - 1;
    match compare(last) {
        std::cmp::Ordering::Less => return Err(slice.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match compare(&slice[0]) {
        std::cmp::Ordering::Greater => Err(0),
        std::cmp::Ordering::Equal => Ok(0),
        std::cmp::Ordering::Less => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by(compare) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

fn upsert_sorted<T>(entries: &mut Vec<(Vec<u8>, T)>, path: &[u8], value: T) {
    match lookup_sorted_tail_first_by(entries, |(existing, _)| existing.as_slice().cmp(path)) {
        Ok(index) => entries[index].1 = value,
        Err(index) if index == entries.len() => entries.push((path.to_vec(), value)),
        Err(index) => entries.insert(index, (path.to_vec(), value)),
    }
}

struct Retained<T> {
    value: T,
    size: u64,
    _storage: Option<EvaluationStorageLease>,
}

impl<T> Retained<T> {
    fn publish(self, account: Option<&EvaluationInvocationAccount>) -> Result<T, String> {
        if let Some(account) = account {
            account
                .charge_result_custody(1, self.size)
                .map_err(|error| error.to_string())?;
        }
        Ok(self.value)
    }
}

impl TestFixture {
    pub(super) fn finish(
        self,
        private_filesystem: bool,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<(TestInvocationInputs, TestExpectations), String> {
        let stream = |bytes: Option<Retained<Arc<[u8]>>>| {
            bytes.map(|retained| retained.publish(account)).transpose()
        };
        let inputs = TestInvocationInputs {
            private_filesystem,
            stdin: stream(self.stdin)?,
            files: self
                .initial_files
                .into_iter()
                .map(|(path, file)| Ok((path, file.publish(account)?)))
                .collect::<Result<_, String>>()?,
        };
        let expected = TestExpectations {
            stdout: stream(self.stdout)?,
            stderr: stream(self.stderr)?,
            files: self
                .expected_files
                .into_iter()
                .map(|(path, file)| Ok((path, file.publish(account)?)))
                .collect::<Result<_, String>>()?,
        };
        Ok((inputs, expected))
    }
}

// Setting codes: 0=stdin, 1=stdout, 2=stderr (no path allowed), 3=initial file,
// 4=observe file (no bytes), 5=missing file (no bytes), 6=expected file bytes.
fn validate_fixture_request(setting: u128, path: &[u8], bytes: &[u8]) -> Result<u8, &'static str> {
    let setting = u8::try_from(setting).map_err(|_| "unknown test fixture setting")?;
    if setting > 6 {
        return Err("unknown test fixture setting");
    }
    if setting <= 2 {
        if !path.is_empty() {
            return Err("a standard stream cannot name a file");
        }
    } else if path.len() >= 4096
        || !build_consent::filesystem_authority::canonical_filesystem_metadata_path_is_canonical(
            path, false,
        )
        || path
            .split(|byte| *byte == b'/')
            .any(|segment| segment.len() > 255)
    {
        return Err("test fixture path must be a normalized relative file name");
    }
    if (setting == 4 || setting == 5) && !bytes.is_empty() {
        return Err("only a file byte expectation accepts contents");
    }
    Ok(setting)
}

impl TerminalBuildBindingAdapter {
    pub(super) fn configure_test_fixture(
        &mut self,
        group: usize,
        effect: &TerminalEffect,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        let TerminalEffect::BoundaryCall {
            arguments,
            byte_sequence_arguments,
            result,
            ..
        } = effect
        else {
            return Err(refuse(
                "test fixture configuration requires a boundary call",
            ));
        };
        let [
            TerminalScalarValue::Integer {
                value: semantic_vocabulary::IntegerValue::Unsigned(setting),
                ..
            },
        ] = arguments.as_slice()
        else {
            return Err(refuse("test fixture configuration lost its selector"));
        };
        let [None, Some(path), Some(bytes)] = byte_sequence_arguments.as_slice() else {
            return Err(refuse("test fixture configuration lost its byte views"));
        };
        if *result != terminal_psi::BoundaryMachineResult::Unit {
            return Err(refuse(
                "test fixture configuration must return to the Build",
            ));
        }
        let setting = validate_fixture_request(*setting, path, bytes).map_err(refuse)?;
        let size = (path.len() as u64)
            .checked_add(bytes.len() as u64)
            .ok_or_else(|| refuse("test fixture is too large"))?;
        let lease = self
            .host
            .account
            .as_ref()
            .map(|account| account.reserve_storage(1, size))
            .transpose()
            .map_err(|error| {
                TerminalEffectRejection::new(format!("test fixture storage: {error}"))
            })?;
        let mut state = lock_state(&self.host.state).map_err(refuse)?;
        let Some(ActivationSelection::TestGroup(group)) = state.executed.get_mut(group) else {
            return Err(refuse(
                "test fixture configuration lost its registered group",
            ));
        };
        let fixture = &mut group.fixture;
        match setting {
            0..=3 => {
                let retained = Retained {
                    value: Arc::from(bytes.as_slice()),
                    size,
                    _storage: lease,
                };
                match setting {
                    0 => fixture.stdin = Some(retained),
                    1 => fixture.stdout = Some(retained),
                    2 => fixture.stderr = Some(retained),
                    _ => {
                        upsert_sorted(&mut fixture.initial_files, path, retained);
                    }
                }
            }
            4..=6 => {
                let value = match setting {
                    4 => TestFileExpectation::Observe,
                    5 => TestFileExpectation::Missing,
                    _ => TestFileExpectation::Bytes(Arc::from(bytes.as_slice())),
                };
                upsert_sorted(
                    &mut fixture.expected_files,
                    path,
                    Retained {
                        value,
                        size,
                        _storage: lease,
                    },
                );
            }
            _ => unreachable!("validated setting is within 0..=6"),
        }
        Ok(TerminalEffectResult::Unit)
    }
}

#[cfg(test)]
mod tests {
    use super::{upsert_sorted, validate_fixture_request};

    #[test]
    fn validate_fixture_request_enforces_setting_path_and_payload_rules() {
        assert_eq!(validate_fixture_request(0, b"", b"in"), Ok(0));
        assert!(validate_fixture_request(1, b"out.txt", b"x").is_err());
        assert_eq!(validate_fixture_request(3, b"dir/file.txt", b"data"), Ok(3));
        assert!(validate_fixture_request(3, b"../escape", b"data").is_err());
        assert_eq!(validate_fixture_request(4, b"dir/file.txt", b""), Ok(4));
        assert!(validate_fixture_request(4, b"dir/file.txt", b"unexpected").is_err());
        assert_eq!(
            validate_fixture_request(6, b"dir/file.txt", b"bytes"),
            Ok(6)
        );
        assert!(validate_fixture_request(7, b"dir/file.txt", b"").is_err());
    }

    #[test]
    fn upsert_sorted_inserts_in_order_and_replaces_existing_entry() {
        let mut entries = Vec::new();
        upsert_sorted(&mut entries, b"b.txt", 2u32);
        upsert_sorted(&mut entries, b"a.txt", 1u32);
        upsert_sorted(&mut entries, b"b.txt", 20u32);
        assert_eq!(
            entries,
            vec![(b"a.txt".to_vec(), 1u32), (b"b.txt".to_vec(), 20u32)]
        );
    }
}
