// Bounded in-memory reuse of encoded dependency Build handoffs across a single offline check batch.
//! One offline check batch may reuse target handoffs. Every root still runs
//! Build, opens its own Products, settles rechecks and validates the final graph.
//! Keep only bounded encoded handoffs, never live compiler sessions or approvals.
use super::{CheckSubject, RootBuildInputs, SettledSource, workspace_check};
use build_consent::source_acquisition::{SourceLineage, bundled_store::DomainSha256};
use diagnostics::Diagnostic;
use package_compilation::bundled_record::{read_build_handoff, write_build_handoff};
use package_compilation::{PackageBuildHandoff, PackageCompilationInputs};
use record_storage::{Record, RecordLimits, RecordReader, RecordWriter};
use std::collections::VecDeque;
use std::path::Path;
use std::sync::{Arc, Mutex};
use target::TargetProfile;

const MAX_BYTES: usize = 32 * 1024 * 1024;
const MAX_ENTRIES: usize = 4096;
const MAX_RECORD: usize = 8 * 1024 * 1024;
type Key = [u8; 32];

/// Reuse is confined to this sequence of offline checks. A workspace catalog
/// still streams independent members through the regular check path.
#[derive(Default)]
pub struct OfflineCheckBatch {
    state: Arc<Mutex<State>>,
}

impl OfflineCheckBatch {
    /// The evaluated boundary audit reports reuse across roots and targets.
    pub fn reused_handoffs(&self) -> usize {
        self.state.lock().map_or(0, |state| state.reused)
    }

    pub fn open<'a>(
        &'a mut self,
        root: &Path,
        profiles: &'a [TargetProfile],
        directory: &'a Path,
        inputs: RootBuildInputs,
        write_log: &'a dyn Fn(&[u8]) -> std::io::Result<()>,
    ) -> Result<impl Iterator<Item = CheckSubject> + 'a, Vec<Diagnostic>> {
        if let Ok(mut state) = self.state.lock() {
            state.discard_pending();
        }
        let handoffs = Handoffs::new(Arc::clone(&self.state));
        workspace_check::check_subjects(
            root,
            profiles,
            (true, handoffs),
            false,
            directory,
            inputs,
            write_log,
        )
    }
}

#[derive(Clone)]
pub(super) struct Handoffs {
    state: Arc<Mutex<State>>,
    toolchain: Key,
}

#[derive(Default)]
struct State {
    entries: VecDeque<(Key, Box<[u8]>)>, // Prefix `[..published]` is visible to later roots; suffix `[published..]` is staged for the current root.
    bytes: usize, // Sum of encoded payload lengths across all entries (bounded by `MAX_BYTES`).
    published: usize, // Count of committed entries at the front of `entries`; decremented on front eviction.
    reused: usize,    // Count only complete handoffs decoded from published records.
}

impl State {
    fn discard_pending(&mut self) {
        while self.entries.len() > self.published {
            if let Some((_, data)) = self.entries.pop_back() {
                self.bytes -= data.len();
            }
        }
    }

    fn stage(&mut self, key: Key, data: Box<[u8]>) {
        if data.len() > MAX_RECORD {
            return;
        }
        while self.bytes + data.len() > MAX_BYTES || self.entries.len() >= MAX_ENTRIES {
            if let Some((_, old)) = self.entries.pop_front() {
                self.bytes -= old.len();
                self.published = self.published.saturating_sub(1);
            }
        }
        self.bytes += data.len();
        self.entries.push_back((key, data));
    }

    fn published_bytes(&self, key: Key) -> Option<&[u8]> {
        self.entries
            .iter()
            .take(self.published)
            .rev()
            .find(|(stored, _)| *stored == key)
            .map(|(_, data)| data.as_ref())
    }
}

fn limits() -> RecordLimits {
    RecordLimits {
        bytes: MAX_RECORD,
        allocation: MAX_BYTES,
        ..RecordLimits::default()
    }
}

impl Handoffs {
    fn new(state: Arc<Mutex<State>>) -> Option<Self> {
        let mut digest = DomainSha256::new(b"omega-check-toolchain-v1");
        digest.update_bytes(
            package_compilation::toolchain_library::identity()
                .ok()?
                .as_bytes(),
        );
        let root = package_compilation::toolchain_library::root().ok()?;
        digest.update_bytes(root.to_str()?.as_bytes());
        Some(Self {
            state,
            toolchain: digest.finish(),
        })
    }

    pub(super) fn publish(&self) {
        if let Ok(mut state) = self.state.lock() {
            state.published = state.entries.len();
        }
    }

    pub(super) fn request(
        &self,
        child: &SettledSource,
        inputs: &PackageCompilationInputs,
        host: TargetProfile,
        deployment: TargetProfile,
    ) -> Option<Request<'_>> {
        let evaluated = child.build.evaluated();
        if !matches!(child.source.lineage(), SourceLineage::ExternalLocal(_))
            || !evaluated.restricted_build_requests.is_empty()
            || !evaluated.preparations.is_empty()
            || !evaluated.dependency_validation.is_empty()
            || !child.declaration.backings_are_empty()
            || !child
                .registrations
                .iter()
                .all(|registration| registration.matches(&Default::default()))
        {
            return None;
        }
        // Include all incoming handoffs. A transitive change must invalidate
        // the parent even when its own captured bytes have not changed.
        let mut writer = RecordWriter::new(limits());
        host.write(&mut writer).ok()?;
        deployment.write(&mut writer).ok()?;
        child.build.write_handoff_observations(&mut writer)?;
        let mut digest = DomainSha256::new(b"omega-check-handoff-v1");
        digest.update_bytes(&self.toolchain);
        digest.update_bytes(&writer.finish());
        let capture = child.source.source_capture();
        digest.update_bytes(capture.requested_root().as_os_str().as_encoded_bytes());
        let normalized = capture.normalized();
        digest.update_bytes(normalized.root.as_os_str().as_encoded_bytes());
        digest.update_u64(normalized.file_count as u64);
        digest.update_u64(normalized.byte_count);
        digest.update_bytes(normalized.content_identity.as_bytes());
        digest.update_bytes(&capture.tree().tree_digest());
        digest.update_bytes(capture.selection_identity());
        digest.update_bytes(&inputs.structural_content_digest());
        Some(Request {
            batch: self,
            key: digest.finish(),
        })
    }
}

pub(super) struct Request<'a> {
    batch: &'a Handoffs,
    key: Key,
}

impl Request<'_> {
    pub(super) fn lookup(&self) -> Option<PackageBuildHandoff> {
        let mut state = self.batch.state.lock().ok()?;
        let mut reader =
            RecordReader::<()>::new(state.published_bytes(self.key)?, limits()).ok()?;
        let handoff = read_build_handoff(&mut reader).ok()?;
        reader.finish().ok()?;
        state.reused += 1;
        Some(handoff)
    }

    pub(super) fn stage(self, handoff: &PackageBuildHandoff) {
        let mut writer = RecordWriter::new(limits());
        if write_build_handoff(handoff, &mut writer).is_ok()
            && let Ok(mut state) = self.batch.state.lock()
        {
            state.stage(self.key, writer.finish().into_boxed_slice());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pending_records_are_private_and_eviction_respects_both_limits() {
        let mut state = State::default();
        state.stage([1; 32], Box::new([1]));
        assert!(state.published_bytes([1; 32]).is_none());
        state.published = 1;
        state.stage([2; 32], Box::new([2]));
        state.discard_pending();
        assert_eq!(state.bytes, 1);
        assert_eq!(state.published_bytes([1; 32]), Some([1].as_slice()));
        for _ in 0..MAX_ENTRIES {
            state.stage([3; 32], Box::new([3]));
        }
        assert_eq!(state.entries.len(), MAX_ENTRIES);
        assert_eq!(state.published, 0);
        for _ in 0..(MAX_BYTES / MAX_RECORD + 1) {
            state.stage([4; 32], vec![0; MAX_RECORD].into_boxed_slice());
        }
        assert_eq!(state.bytes, MAX_BYTES);
        state.discard_pending();
        assert_eq!(state.bytes, 0);
    }
}
