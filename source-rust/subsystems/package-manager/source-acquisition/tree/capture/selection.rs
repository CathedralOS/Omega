// Scoped source-namespace selection and single-pool parallel tree capture over a shared `WorkQueue`.

use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use crate::source_acquisition::selection::{
    SourceCaptureObligation, SourceCaptureRequest, SourceSelectionError,
};
use platform_custody::capability::fs::Dir as CapabilityDirectory;

use super::traversal::{
    BoundedBudgetStack, BudgetHelperGuard, CapturedDirectoryObservation, CapturedMemberObservation,
    CapturedTreeObservations, MAX_CAPTURE_WORKERS, OpenDirectoryHandles, WorkQueue,
    canonical_relative_path_bytes, capture_worker_count, excluded_from_capture,
    open_verified_child, push_entry, read_and_validate_symlink_target,
};
use super::traversal_observations::{SourceEntry, SourceEntryKind, SourceTreePolicy};
use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::error::{local_source_changed, too_many_bytes, too_many_files};
use crate::source_acquisition::limits::{LocalSourceLimits, SOURCE_BYTE_ABSOLUTE_LIMIT};
use crate::source_acquisition::tree::filesystem::{
    IoResultAt, io_error, read_capability_file_observed,
};

struct SharedBudget<'a> {
    root: &'a Path,
    reads: Option<crate::source_acquisition::capture::reads::SourceReads>, // Present only for `LocalPackage` captures to reuse already-verified `.omg` text.
    max_entries: usize,
    row_limit: usize, // `max_entries + 1` because the root occupies row 0.
    path_byte_limit: usize,
    rows: AtomicUsize,
    path_bytes: AtomicUsize,
    captured_bytes: AtomicU64,
    max_bytes: u64,
}

impl<'a> SharedBudget<'a> {
    fn new(root: &'a Path, limits: LocalSourceLimits, policy: SourceTreePolicy) -> Self {
        Self {
            root,
            reads: match policy {
                SourceTreePolicy::LocalPackage => {
                    crate::source_acquisition::capture::reads::current()
                }
                SourceTreePolicy::ExactMaterialized => None,
            },
            max_entries: limits.max_entries,
            row_limit: limits.max_entries.saturating_add(1),
            path_byte_limit: SOURCE_BYTE_ABSOLUTE_LIMIT as usize,
            rows: AtomicUsize::new(1), // Root occupies row 0.
            path_bytes: AtomicUsize::new(0),
            captured_bytes: AtomicU64::new(0),
            max_bytes: limits.max_bytes,
        }
    }

    fn admit_path(&self, relative_bytes: &[u8]) -> Result<(), SourceResolveError> {
        let mut current = self.rows.load(Ordering::Relaxed);
        loop {
            if current >= self.row_limit {
                return Err(too_many_files(self.max_entries));
            }
            match self.rows.compare_exchange_weak(
                current,
                current + 1,
                Ordering::AcqRel,
                Ordering::Relaxed,
            ) {
                Ok(_) => break,
                Err(actual) => current = actual,
            }
        }
        if !native_capture_path_is_canonical(relative_bytes) {
            return Err(selection_io_error(
                self.root,
                SourceSelectionError::NoncanonicalPath {
                    path: relative_bytes.to_vec(),
                },
            ));
        }
        let add = relative_bytes.len();
        let mut bytes = self.path_bytes.load(Ordering::Relaxed);
        loop {
            let next = bytes
                .checked_add(add)
                .filter(|total| *total <= self.path_byte_limit)
                .ok_or_else(|| {
                    selection_io_error(
                        self.root,
                        SourceSelectionError::PathByteLimit {
                            limit: self.path_byte_limit,
                        },
                    )
                })?;
            match self.path_bytes.compare_exchange_weak(
                bytes,
                next,
                Ordering::AcqRel,
                Ordering::Relaxed,
            ) {
                Ok(_) => return Ok(()),
                Err(actual) => bytes = actual,
            }
        }
    }

    fn reserve_file_bytes(&self, expected_len: u64) -> Result<u64, SourceResolveError> {
        let mut current = self.captured_bytes.load(Ordering::Relaxed);
        loop {
            let next = current
                .checked_add(expected_len)
                .filter(|total| *total <= self.max_bytes)
                .ok_or(too_many_bytes(self.max_bytes))?;
            match self.captured_bytes.compare_exchange_weak(
                current,
                next,
                Ordering::AcqRel,
                Ordering::Relaxed,
            ) {
                Ok(_) => return Ok(self.max_bytes - current),
                Err(actual) => current = actual,
            }
        }
    }
}

fn selection_io_error(root: &Path, reason: SourceSelectionError) -> SourceResolveError {
    SourceResolveError::Io {
        path: root.to_path_buf(),
        message: reason.to_string(),
    }
}

struct ActiveDirectory {
    relative_path: PathBuf,
    relative_bytes: Vec<u8>, // Canonical `/`-separated relative path bytes.
    depth: usize,            // 0 at the capture root; checked against `limits.max_depth`.
    directory: Arc<CapabilityDirectory>,
    metadata: platform_custody::capability::fs::Metadata, // Opening metadata verified during the closing sweep.
}

#[derive(Clone, Copy)]
enum ChildKindHint {
    File,
    Directory,
    Other,
}

struct ChildWork {
    parent_directory: Arc<CapabilityDirectory>,
    parent_relative: PathBuf,
    relative_path: PathBuf,
    relative_bytes: Vec<u8>,
    depth: usize,
    leaf_name: OsString,
    hint: ChildKindHint, // Best-effort `d_type` hint from `read_dir`; `Other` falls back to `symlink_metadata`.
    expected_opening: Option<platform_custody::capability::fs::Metadata>, // Set for explicitly requested leaves already `lstat`'d during scope setup.
}

enum CaptureTask {
    Directory(ActiveDirectory),
    Child(ChildWork),
    LeafBatch(Vec<ChildWork>),
}

enum CaptureSink<'q> {
    Local(&'q mut Vec<CaptureTask>),
    Shared(&'q WorkQueue<CaptureTask>),
}

impl CaptureSink<'_> {
    fn push(&mut self, task: CaptureTask) {
        match self {
            Self::Local(stack) => stack.push(task),
            Self::Shared(queue) => queue.push(task),
        }
    }

    fn push_many(&mut self, items: impl IntoIterator<Item = CaptureTask>) {
        match self {
            Self::Local(stack) => stack.extend(items),
            Self::Shared(queue) => queue.push_many(items),
        }
    }
}

#[derive(Default)]
struct WorkerOutput {
    entries: Vec<SourceEntry>,
    directories: Vec<CapturedDirectoryObservation>,
    members: Vec<CapturedMemberObservation>,
}

// Sorted flat map of `(canonical_relative_path, is_partial_ancestor)` used while
// resolving explicit scoped requests without enumerating unselected siblings.
// Checking the tail and head first avoids binary search when requests arrive sorted.
struct SeenScopedPaths<'a> {
    entries: Vec<(&'a [u8], bool)>,
}

impl<'a> SeenScopedPaths<'a> {
    fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(capacity),
        }
    }

    fn lookup(&self, path: &[u8]) -> Result<usize, usize> {
        let Some(&(last_path, _)) = self.entries.last() else {
            return Err(0);
        };
        let last_index = self.entries.len() - 1;
        match last_path.cmp(path) {
            std::cmp::Ordering::Less => return Err(self.entries.len()),
            std::cmp::Ordering::Equal => return Ok(last_index),
            std::cmp::Ordering::Greater => {}
        }
        if last_index == 0 {
            return Err(0);
        }
        match self.entries[0].0.cmp(path) {
            std::cmp::Ordering::Equal => return Ok(0),
            std::cmp::Ordering::Greater => return Err(0),
            std::cmp::Ordering::Less => {}
        }
        if last_index <= 1 {
            return Err(1);
        }
        match self.entries[1..last_index].binary_search_by(|(seen, _)| seen.cmp(&path)) {
            Ok(offset) => Ok(offset + 1),
            Err(offset) => Err(offset + 1),
        }
    }

    fn get(&self, path: &[u8]) -> Option<bool> {
        self.lookup(path).ok().map(|index| self.entries[index].1)
    }

    fn insert_if_absent(&mut self, path: &'a [u8], is_partial_ancestor: bool) -> bool {
        match self.lookup(path) {
            Ok(_) => false,
            Err(insert_at) => {
                self.entries.insert(insert_at, (path, is_partial_ancestor));
                true
            }
        }
    }
}

pub(super) fn capture_members(
    root_directory: &CapabilityDirectory,
    root: &Path,
    limits: LocalSourceLimits,
    policy: SourceTreePolicy,
    request: &SourceCaptureRequest,
    entries: &mut Vec<SourceEntry>,
    observations: &mut CapturedTreeObservations,
) -> Result<(), SourceResolveError> {
    let root_metadata = root_directory.dir_metadata().at(root)?;
    if !root_metadata.is_dir() {
        return Err(selection_io_error(
            root,
            SourceSelectionError::RootNotDirectory,
        ));
    }
    let root_arc = Arc::new(root_directory.try_clone().at(root)?);
    let budget = SharedBudget::new(root, limits, policy);
    let mut seen_scoped = SeenScopedPaths::with_capacity(request.entries().size_hint().0);
    let mut partial_ancestors: Vec<(PathBuf, platform_custody::capability::fs::Metadata)> =
        Vec::new();
    let mut initial_dirs: Vec<ActiveDirectory> = Vec::new();
    let mut explicit_leaves: Vec<ChildWork> = Vec::new();
    let mut enumerated_root = false;

    let mut open_dirs = OpenDirectoryHandles::new(root_directory, root)?;
    for (declared, obligation) in request.entries() {
        if declared.is_empty() {
            enumerated_root = true;
            initial_dirs.push(ActiveDirectory {
                relative_path: PathBuf::new(),
                relative_bytes: Vec::new(),
                depth: 0,
                directory: Arc::clone(&root_arc),
                metadata: root_metadata.clone(),
            });
            continue;
        }

        let declared_path = source_path(declared, root)?;
        if path_is_excluded(policy, &declared_path) {
            if obligation == SourceCaptureObligation::Required {
                return Err(selection_io_error(
                    root,
                    SourceSelectionError::MissingRequired {
                        path: declared.to_vec(),
                    },
                ));
            }
            continue;
        }

        let mut reachable = true;
        let mut ancestor_depth = 0usize;
        for (end, _) in declared
            .iter()
            .enumerate()
            .filter(|(_, byte)| **byte == b'/')
        {
            ancestor_depth += 1;
            let ancestor_bytes = &declared[..end];
            if let Some(is_partial_ancestor) = seen_scoped.get(ancestor_bytes) {
                if !is_partial_ancestor {
                    reachable = false;
                    break;
                }
                continue;
            }
            let ancestor_path = source_path(ancestor_bytes, root)?;
            let parent = ancestor_path.parent().unwrap_or(Path::new(""));
            let leaf = ancestor_path
                .file_name()
                .expect("nonempty ancestor relative path");
            let parent_dir = open_dirs.open(parent, root)?;
            let metadata = match parent_dir.symlink_metadata(leaf) {
                Ok(metadata) => metadata,
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                    reachable = false;
                    break;
                }
                Err(error) => return Err(io_error(&root.join(&ancestor_path), error)),
            };
            if !metadata.is_dir() {
                reachable = false;
                break;
            }
            if ancestor_depth > limits.max_depth {
                return Err(SourceResolveError::TooDeep {
                    path: root.join(&ancestor_path),
                    limit: limits.max_depth,
                });
            }
            budget.admit_path(ancestor_bytes)?;
            seen_scoped.insert_if_absent(ancestor_bytes, true);
            observations.members.push(CapturedMemberObservation {
                relative_path: ancestor_path.clone(),
                metadata: metadata.clone(),
            });
            partial_ancestors.push((ancestor_path.clone(), metadata));
            push_entry(
                entries,
                ancestor_path,
                ancestor_bytes.to_vec(),
                SourceEntryKind::Directory,
                limits,
            )?;
        }

        let declared_depth = ancestor_depth + 1;
        let metadata = if reachable {
            let parent = declared_path.parent().unwrap_or(Path::new(""));
            let leaf = declared_path
                .file_name()
                .expect("nonempty declared relative path");
            let parent_dir = open_dirs.open(parent, root)?;
            match parent_dir.symlink_metadata(leaf) {
                Ok(metadata) => Some((
                    parent_dir,
                    parent.to_path_buf(),
                    leaf.to_os_string(),
                    metadata,
                )),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
                Err(error) => return Err(io_error(&root.join(&declared_path), error)),
            }
        } else {
            None
        };

        match metadata {
            Some((parent_dir, parent_relative, leaf_name, opening)) => {
                if opening.is_dir() && declared_depth > limits.max_depth {
                    return Err(SourceResolveError::TooDeep {
                        path: root.join(&declared_path),
                        limit: limits.max_depth,
                    });
                }
                if !seen_scoped.insert_if_absent(declared, false) {
                    return Err(selection_io_error(
                        root,
                        SourceSelectionError::DuplicatePath {
                            path: declared.to_vec(),
                        },
                    ));
                }
                budget.admit_path(declared)?;
                if opening.is_dir() {
                    let display = root.join(&declared_path);
                    let child_dir = open_verified_child(&parent_dir, &leaf_name, &display)?;
                    let dir_meta = child_dir.dir_metadata().at(&display)?;
                    policy.verify_entry(&opening, &dir_meta, &display)?;
                    observations.members.push(CapturedMemberObservation {
                        relative_path: declared_path.clone(),
                        metadata: dir_meta.clone(),
                    });
                    push_entry(
                        entries,
                        declared_path.clone(),
                        declared.to_vec(),
                        SourceEntryKind::Directory,
                        limits,
                    )?;
                    initial_dirs.push(ActiveDirectory {
                        relative_path: declared_path,
                        relative_bytes: declared.to_vec(),
                        depth: declared_depth,
                        directory: child_dir,
                        metadata: dir_meta,
                    });
                } else {
                    let hint = if opening.is_file() {
                        ChildKindHint::File
                    } else {
                        ChildKindHint::Other
                    };
                    explicit_leaves.push(ChildWork {
                        parent_directory: parent_dir,
                        parent_relative,
                        relative_path: declared_path,
                        relative_bytes: declared.to_vec(),
                        depth: declared_depth,
                        leaf_name,
                        hint,
                        expected_opening: Some(opening),
                    });
                }
            }
            None if obligation == SourceCaptureObligation::Required => {
                return Err(selection_io_error(
                    root,
                    SourceSelectionError::MissingRequired {
                        path: declared.to_vec(),
                    },
                ));
            }
            None => {}
        }
    }
    drop(open_dirs);

    if !enumerated_root {
        partial_ancestors.push((PathBuf::new(), root_metadata));
    }
    for (relative_path, metadata) in partial_ancestors {
        observations.directories.push(CapturedDirectoryObservation {
            relative_path,
            metadata,
            listed_names: None,
        });
    }

    // Seed the queue by expanding a single root directory on the calling thread
    // so tiny fixtures never pay thread-spawn overhead, while larger trees fan
    // out immediately across one persistent worker pool.
    let mut initial_tasks: Vec<CaptureTask> = Vec::new();
    let mut seed_output = WorkerOutput::default();
    let has_nested_dirs;
    let mut pending_leaves = explicit_leaves.len();

    if !explicit_leaves.is_empty() {
        push_leaf_batches(explicit_leaves, &mut initial_tasks);
    }

    if initial_dirs.len() == 1 {
        let dir = initial_dirs.pop().unwrap();
        let (child_dirs, leaves) =
            list_and_partition_directory(dir, root, limits, policy, &budget, &mut seed_output)?;
        has_nested_dirs = !child_dirs.is_empty();
        pending_leaves += leaves.len();
        if !leaves.is_empty() {
            push_leaf_batches(leaves, &mut initial_tasks);
        }
        for child_dir in child_dirs {
            initial_tasks.push(CaptureTask::Child(child_dir));
        }
    } else {
        has_nested_dirs = !initial_dirs.is_empty();
        for dir in initial_dirs {
            initial_tasks.push(CaptureTask::Directory(dir));
        }
    }

    let wants_parallel = has_nested_dirs || pending_leaves >= 16;
    let use_budget_scope =
        wants_parallel && worker_budget::on_budget_worker() && worker_budget::current_workers() > 1;
    let workers = if !wants_parallel || use_budget_scope {
        1
    } else {
        capture_worker_count(usize::MAX)
    };

    if use_budget_scope {
        let failed = AtomicBool::new(false);
        let errors: Mutex<Vec<SourceResolveError>> = Mutex::new(Vec::new());
        let collected: Mutex<Vec<WorkerOutput>> = Mutex::new(Vec::new());
        let worker_limit = MAX_CAPTURE_WORKERS.min(worker_budget::current_workers());
        let initial_len = initial_tasks.len();
        let stack = BoundedBudgetStack::new(initial_tasks, worker_limit);
        let context = BudgetCaptureContext {
            root_directory,
            root,
            limits,
            policy,
            budget: &budget,
            failed: &failed,
            errors: &errors,
            collected: &collected,
            stack: &stack,
        };
        worker_budget::scope(|scope| {
            let helpers = stack.claim_helpers(initial_len.saturating_sub(1));
            for _ in 0..helpers {
                let guard = BudgetHelperGuard(context.stack);
                let context_ref = &context;
                scope.spawn(move |inner_scope| {
                    let _guard = guard;
                    run_budget_capture(inner_scope, context_ref);
                });
            }
            run_budget_capture(scope, &context);
        });
        let mut errors = errors.into_inner().expect("error lock poisoned");
        if !errors.is_empty() {
            return Err(errors.remove(0));
        }
        merge_worker_output(seed_output, entries, observations);
        for output in collected.into_inner().expect("output lock poisoned") {
            merge_worker_output(output, entries, observations);
        }
    } else if workers <= 1 {
        let mut scratch = Vec::new();
        while let Some(task) = initial_tasks.pop() {
            let mut sink = CaptureSink::Local(&mut initial_tasks);
            run_capture_task(
                task,
                root_directory,
                root,
                limits,
                policy,
                &budget,
                &mut sink,
                &mut scratch,
                &mut seed_output,
                false,
            )?;
        }
        merge_worker_output(seed_output, entries, observations);
    } else {
        let queue = WorkQueue::new(initial_tasks);
        let failed = AtomicBool::new(false);
        let errors: Mutex<Vec<SourceResolveError>> = Mutex::new(Vec::new());
        let worker_outputs = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..workers)
                .map(|_| {
                    scope.spawn(|| {
                        let mut scratch = Vec::new();
                        let mut output = WorkerOutput::default();
                        while let Some((task, _guard)) = queue.pop() {
                            let mut sink = CaptureSink::Shared(&queue);
                            if !failed.load(Ordering::Relaxed)
                                && let Err(error) = run_capture_task(
                                    task,
                                    root_directory,
                                    root,
                                    limits,
                                    policy,
                                    &budget,
                                    &mut sink,
                                    &mut scratch,
                                    &mut output,
                                    true,
                                )
                            {
                                failed.store(true, Ordering::Relaxed);
                                queue.cancel();
                                errors.lock().expect("error lock poisoned").push(error);
                            }
                        }
                        output
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|handle| handle.join().expect("source capture worker panicked"))
                .collect::<Vec<_>>()
        });
        let mut errors = errors.into_inner().expect("error lock poisoned");
        if !errors.is_empty() {
            return Err(errors.remove(0));
        }
        merge_worker_output(seed_output, entries, observations);
        for output in worker_outputs {
            merge_worker_output(output, entries, observations);
        }
    }

    if entries.len() > limits.max_entries {
        return Err(too_many_files(limits.max_entries));
    }
    Ok(())
}

struct BudgetCaptureContext<'a> {
    root_directory: &'a CapabilityDirectory,
    root: &'a Path,
    limits: LocalSourceLimits,
    policy: SourceTreePolicy,
    budget: &'a SharedBudget<'a>,
    failed: &'a AtomicBool,
    errors: &'a Mutex<Vec<SourceResolveError>>,
    collected: &'a Mutex<Vec<WorkerOutput>>,
    stack: &'a BoundedBudgetStack<CaptureTask>,
}

fn run_budget_capture<'scope>(
    scope: &worker_budget::Scope<'scope>,
    context: &'scope BudgetCaptureContext<'scope>,
) {
    let mut scratch = Vec::new();
    let mut output = WorkerOutput::default();
    let mut spawned = Vec::new();
    let mut current_task = context.stack.pop();
    while let Some(task) = current_task.take() {
        if context.failed.load(Ordering::Relaxed) {
            break;
        }
        spawned.clear();
        let mut sink = CaptureSink::Local(&mut spawned);
        if let Err(error) = run_capture_task(
            task,
            context.root_directory,
            context.root,
            context.limits,
            context.policy,
            context.budget,
            &mut sink,
            &mut scratch,
            &mut output,
            true,
        ) {
            context.failed.store(true, Ordering::Relaxed);
            context.stack.clear();
            context
                .errors
                .lock()
                .expect("error lock poisoned")
                .push(error);
            return;
        }
        current_task = spawned.pop();
        if !spawned.is_empty() {
            let queued = context.stack.push_many(spawned.drain(..));
            let helpers = context.stack.claim_helpers(queued);
            for _ in 0..helpers {
                let guard = BudgetHelperGuard(context.stack);
                scope.spawn(move |inner_scope| {
                    let _guard = guard;
                    run_budget_capture(inner_scope, context);
                });
            }
        }
        if current_task.is_none() {
            current_task = context.stack.pop();
        }
    }
    if !output.entries.is_empty() || !output.directories.is_empty() || !output.members.is_empty() {
        context
            .collected
            .lock()
            .expect("output lock poisoned")
            .push(output);
    }
}

fn merge_worker_output(
    output: WorkerOutput,
    entries: &mut Vec<SourceEntry>,
    observations: &mut CapturedTreeObservations,
) {
    entries.extend(output.entries);
    observations.directories.extend(output.directories);
    observations.members.extend(output.members);
}

fn push_leaf_batches(mut items: Vec<ChildWork>, target: &mut Vec<CaptureTask>) {
    const BATCH_SIZE: usize = 8;
    while !items.is_empty() {
        let split_at = items.len().saturating_sub(BATCH_SIZE);
        let batch = items.split_off(split_at);
        target.push(CaptureTask::LeafBatch(batch));
    }
}

fn list_and_partition_directory(
    dir: ActiveDirectory,
    root: &Path,
    limits: LocalSourceLimits,
    policy: SourceTreePolicy,
    budget: &SharedBudget<'_>,
    output: &mut WorkerOutput,
) -> Result<(Vec<ChildWork>, Vec<ChildWork>), SourceResolveError> {
    let display = root.join(&dir.relative_path);
    let mut raw_entries: Vec<(OsString, Option<platform_custody::capability::fs::FileType>)> =
        Vec::new();
    for member in dir.directory.entries().at(&display)? {
        let entry = member.at(&display)?;
        let name = entry.file_name();
        if excluded_from_capture(policy, &dir.relative_path, &name) {
            continue;
        }
        if raw_entries.len() >= limits.max_entries {
            return Err(too_many_files(limits.max_entries));
        }
        let file_type = entry.file_type().ok();
        raw_entries.push((name, file_type));
    }
    if !raw_entries.is_sorted_by(|(left, _), (right, _)| left <= right) {
        raw_entries.sort_unstable_by(|(left, _), (right, _)| left.cmp(right));
    }
    for pair in raw_entries.windows(2) {
        if pair[0].0 == pair[1].0 {
            let child_bytes = canonical_relative_path_bytes(&dir.relative_path.join(&pair[0].0));
            return Err(selection_io_error(
                root,
                SourceSelectionError::DuplicatePath { path: child_bytes },
            ));
        }
    }
    let all_names: Vec<OsString> = raw_entries.iter().map(|(name, _)| name.clone()).collect();
    output.directories.push(CapturedDirectoryObservation {
        relative_path: dir.relative_path.clone(),
        metadata: dir.metadata,
        listed_names: Some(all_names),
    });

    let child_depth = dir.depth + 1;
    let mut child_dirs = Vec::new();
    let mut child_leaves = Vec::with_capacity(raw_entries.len());
    for (name, file_type) in raw_entries {
        let child_path = dir.relative_path.join(&name);
        let child_bytes = join_canonical_child_bytes(&dir.relative_bytes, &child_path, &name);
        budget.admit_path(&child_bytes)?;
        let hint = match file_type {
            Some(ft) if ft.is_symlink() => ChildKindHint::Other,
            Some(ft) if ft.is_dir() => {
                if child_depth > limits.max_depth {
                    return Err(SourceResolveError::TooDeep {
                        path: root.join(&child_path),
                        limit: limits.max_depth,
                    });
                }
                ChildKindHint::Directory
            }
            Some(ft) if ft.is_file() => ChildKindHint::File,
            _ => ChildKindHint::Other,
        };
        let work = ChildWork {
            parent_directory: Arc::clone(&dir.directory),
            parent_relative: dir.relative_path.clone(),
            relative_path: child_path,
            relative_bytes: child_bytes,
            depth: child_depth,
            leaf_name: name,
            hint,
            expected_opening: None,
        };
        if matches!(hint, ChildKindHint::Directory) {
            child_dirs.push(work);
        } else {
            child_leaves.push(work);
        }
    }
    Ok((child_dirs, child_leaves))
}

fn run_capture_task(
    task: CaptureTask,
    root_directory: &CapabilityDirectory,
    root: &Path,
    limits: LocalSourceLimits,
    policy: SourceTreePolicy,
    budget: &SharedBudget<'_>,
    sink: &mut CaptureSink<'_>,
    scratch: &mut Vec<u8>,
    output: &mut WorkerOutput,
    parallel: bool,
) -> Result<(), SourceResolveError> {
    match task {
        CaptureTask::Directory(dir) => {
            let (child_dirs, leaves) =
                list_and_partition_directory(dir, root, limits, policy, budget, output)?;
            if parallel && leaves.len() >= 16 {
                let mut batches = Vec::with_capacity(leaves.len().div_ceil(8));
                push_leaf_batches(leaves, &mut batches);
                sink.push_many(batches);
            } else {
                for leaf in leaves {
                    process_child(
                        leaf,
                        root_directory,
                        root,
                        limits,
                        policy,
                        budget,
                        sink,
                        scratch,
                        output,
                    )?;
                }
            }
            for child_dir in child_dirs {
                process_child(
                    child_dir,
                    root_directory,
                    root,
                    limits,
                    policy,
                    budget,
                    sink,
                    scratch,
                    output,
                )?;
            }
            Ok(())
        }
        CaptureTask::Child(item) => process_child(
            item,
            root_directory,
            root,
            limits,
            policy,
            budget,
            sink,
            scratch,
            output,
        ),
        CaptureTask::LeafBatch(items) => {
            for item in items {
                process_child(
                    item,
                    root_directory,
                    root,
                    limits,
                    policy,
                    budget,
                    sink,
                    scratch,
                    output,
                )?;
            }
            Ok(())
        }
    }
}

fn process_child(
    item: ChildWork,
    root_directory: &CapabilityDirectory,
    root: &Path,
    limits: LocalSourceLimits,
    policy: SourceTreePolicy,
    budget: &SharedBudget<'_>,
    sink: &mut CaptureSink<'_>,
    scratch: &mut Vec<u8>,
    output: &mut WorkerOutput,
) -> Result<(), SourceResolveError> {
    let display = root.join(&item.relative_path);
    match item.hint {
        ChildKindHint::File => {
            let (metadata, bytes, executable) = read_capability_file_observed(
                &item.parent_directory,
                &item.leaf_name,
                &display,
                item.expected_opening.as_ref(),
                budget.reads.as_ref(),
                |len| budget.reserve_file_bytes(len),
                limits.max_bytes,
                scratch,
            )?;
            output.members.push(CapturedMemberObservation {
                relative_path: item.relative_path.clone(),
                metadata,
            });
            output.entries.push(SourceEntry {
                relative_bytes: item.relative_bytes,
                relative_path: item.relative_path,
                kind: SourceEntryKind::File { bytes, executable },
            });
            Ok(())
        }
        ChildKindHint::Directory => {
            let child_dir = open_verified_child(&item.parent_directory, &item.leaf_name, &display)?;
            let dir_meta = child_dir.dir_metadata().at(&display)?;
            if let Some(opening) = &item.expected_opening {
                policy.verify_entry(opening, &dir_meta, &display)?;
            }
            output.members.push(CapturedMemberObservation {
                relative_path: item.relative_path.clone(),
                metadata: dir_meta.clone(),
            });
            output.entries.push(SourceEntry {
                relative_bytes: item.relative_bytes.clone(),
                relative_path: item.relative_path.clone(),
                kind: SourceEntryKind::Directory,
            });
            sink.push(CaptureTask::Directory(ActiveDirectory {
                relative_path: item.relative_path,
                relative_bytes: item.relative_bytes,
                depth: item.depth,
                directory: child_dir,
                metadata: dir_meta,
            }));
            Ok(())
        }
        ChildKindHint::Other => {
            let opening = match item.parent_directory.symlink_metadata(&item.leaf_name) {
                Ok(metadata) => metadata,
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                    return Err(local_source_changed(&display));
                }
                Err(error) => return Err(io_error(&display, error)),
            };
            if let Some(expected) = &item.expected_opening {
                policy.verify_entry(expected, &opening, &display)?;
            }
            if opening.file_type().is_symlink() {
                let target = read_and_validate_symlink_target(
                    root_directory,
                    root,
                    &item.parent_directory,
                    &item.parent_relative,
                    &item.leaf_name,
                    &display,
                    policy,
                )?;
                output.members.push(CapturedMemberObservation {
                    relative_path: item.relative_path.clone(),
                    metadata: opening,
                });
                output.entries.push(SourceEntry {
                    relative_bytes: item.relative_bytes,
                    relative_path: item.relative_path,
                    kind: SourceEntryKind::Symlink {
                        target_bytes: crate::source_acquisition::tree::filesystem::raw_os_bytes(
                            target.as_os_str(),
                        ),
                    },
                });
                Ok(())
            } else if opening.is_dir() {
                if item.depth > limits.max_depth {
                    return Err(SourceResolveError::TooDeep {
                        path: display,
                        limit: limits.max_depth,
                    });
                }
                let child_dir =
                    open_verified_child(&item.parent_directory, &item.leaf_name, &display)?;
                let dir_meta = child_dir.dir_metadata().at(&display)?;
                policy.verify_entry(&opening, &dir_meta, &display)?;
                output.members.push(CapturedMemberObservation {
                    relative_path: item.relative_path.clone(),
                    metadata: dir_meta.clone(),
                });
                output.entries.push(SourceEntry {
                    relative_bytes: item.relative_bytes.clone(),
                    relative_path: item.relative_path.clone(),
                    kind: SourceEntryKind::Directory,
                });
                sink.push(CaptureTask::Directory(ActiveDirectory {
                    relative_path: item.relative_path,
                    relative_bytes: item.relative_bytes,
                    depth: item.depth,
                    directory: child_dir,
                    metadata: dir_meta,
                }));
                Ok(())
            } else if opening.is_file() {
                let (metadata, bytes, executable) = read_capability_file_observed(
                    &item.parent_directory,
                    &item.leaf_name,
                    &display,
                    Some(&opening),
                    budget.reads.as_ref(),
                    |len| budget.reserve_file_bytes(len),
                    limits.max_bytes,
                    scratch,
                )?;
                output.members.push(CapturedMemberObservation {
                    relative_path: item.relative_path.clone(),
                    metadata,
                });
                output.entries.push(SourceEntry {
                    relative_bytes: item.relative_bytes,
                    relative_path: item.relative_path,
                    kind: SourceEntryKind::File { bytes, executable },
                });
                Ok(())
            } else {
                Err(SourceResolveError::UnsupportedFileType { path: display })
            }
        }
    }
}

#[cfg(unix)]
fn join_canonical_child_bytes(
    parent_bytes: &[u8],
    _child_path: &Path,
    leaf_name: &OsStr,
) -> Vec<u8> {
    use std::os::unix::ffi::OsStrExt;
    let leaf_bytes = leaf_name.as_bytes();
    let mut encoded = Vec::with_capacity(
        parent_bytes.len() + usize::from(!parent_bytes.is_empty()) + leaf_bytes.len(),
    );
    if !parent_bytes.is_empty() {
        encoded.extend_from_slice(parent_bytes);
        encoded.push(b'/');
    }
    encoded.extend_from_slice(leaf_bytes);
    encoded
}

#[cfg(not(unix))]
fn join_canonical_child_bytes(
    _parent_bytes: &[u8],
    child_path: &Path,
    _leaf_name: &OsStr,
) -> Vec<u8> {
    canonical_relative_path_bytes(child_path)
}

fn path_is_excluded(policy: SourceTreePolicy, path: &Path) -> bool {
    if policy != SourceTreePolicy::LocalPackage {
        return false;
    }
    let mut components = path.components();
    let Some(first) = components.next() else {
        return false;
    };
    if excluded_from_capture(policy, Path::new(""), first.as_os_str()) {
        return true;
    }
    components.any(|component| component.as_os_str() == ".git")
}

fn native_capture_path_is_canonical(path: &[u8]) -> bool {
    #[cfg(unix)]
    {
        if path.is_empty() {
            return false;
        }
        let mut comp_len: usize = 0;
        let mut dot_count: usize = 0;
        for &byte in path {
            if byte == 0 {
                return false;
            }
            if byte == b'/' {
                if comp_len == 0 || (dot_count == comp_len && (comp_len == 1 || comp_len == 2)) {
                    return false;
                }
                comp_len = 0;
                dot_count = 0;
            } else {
                comp_len += 1;
                if byte == b'.' {
                    dot_count += 1;
                }
            }
        }
        comp_len > 0 && !(dot_count == comp_len && (comp_len == 1 || comp_len == 2))
    }
    #[cfg(not(unix))]
    crate::source_acquisition::selection::canonical_filesystem_metadata_path_is_canonical(
        path, false,
    )
}

#[cfg(unix)]
fn source_path(bytes: &[u8], _root: &Path) -> Result<PathBuf, SourceResolveError> {
    use std::os::unix::ffi::OsStringExt;
    Ok(std::ffi::OsString::from_vec(bytes.to_vec()).into())
}

#[cfg(not(unix))]
fn source_path(bytes: &[u8], root: &Path) -> Result<PathBuf, SourceResolveError> {
    String::from_utf8(bytes.to_vec())
        .map(PathBuf::from)
        .map_err(|error| {
            io_error(
                root,
                std::io::Error::new(std::io::ErrorKind::InvalidData, error),
            )
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_acquisition::selection::SourceCaptureObligation;
    use crate::source_acquisition::tree::capture::traversal::verify_captured_tree;
    use crate::source_acquisition::tree::filesystem::open_canonical_source_root;

    fn observed_selection(name: &str) -> (PathBuf, CapabilityDirectory, CapturedTreeObservations) {
        let root = crate::source_acquisition::test_support::temp_root(name);
        std::fs::create_dir_all(root.join("private")).unwrap();
        std::fs::write(root.join("private/main.omg"), "selected source").unwrap();
        std::fs::write(root.join("private/unselected.txt"), "outside capture").unwrap();
        let directory = open_canonical_source_root(&root).unwrap();
        let request = SourceCaptureRequest::new([(
            b"private/main.omg".to_vec(),
            SourceCaptureObligation::Required,
        )])
        .unwrap();
        let mut observations = CapturedTreeObservations::default();
        capture_members(
            &directory,
            &root,
            LocalSourceLimits::default(),
            SourceTreePolicy::LocalPackage,
            &request,
            &mut Vec::new(),
            &mut observations,
        )
        .unwrap();
        (root, directory, observations)
    }

    #[test]
    fn closing_sweep_rejects_selected_file_drift() {
        let (root, directory, observations) = observed_selection("selected-file-drift");
        std::fs::write(
            root.join("private/main.omg"),
            "different selected source bytes",
        )
        .unwrap();
        assert!(matches!(
            verify_captured_tree(
                &directory,
                &root,
                &observations,
                SourceTreePolicy::LocalPackage
            ),
            Err(SourceResolveError::LocalSourceChanged { .. })
        ));
        drop(directory);
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn closing_sweep_preserves_capture_when_only_unselected_file_contents_change() {
        let (root, directory, observations) = observed_selection("unselected-file-drift");
        std::fs::write(
            root.join("private/unselected.txt"),
            "changed outside source inventory",
        )
        .unwrap();
        verify_captured_tree(
            &directory,
            &root,
            &observations,
            SourceTreePolicy::LocalPackage,
        )
        .unwrap();
        drop(directory);
        std::fs::remove_dir_all(root).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn closing_sweep_rejects_replaced_partial_ancestor_without_following_it() {
        let (root, directory, observations) = observed_selection("selected-ancestor-drift");
        std::fs::rename(root.join("private"), root.join("retained")).unwrap();
        std::os::unix::fs::symlink("retained", root.join("private")).unwrap();
        assert!(matches!(
            verify_captured_tree(
                &directory,
                &root,
                &observations,
                SourceTreePolicy::LocalPackage
            ),
            Err(SourceResolveError::LocalSourceChanged { .. })
        ));
        drop(directory);
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn seen_scoped_paths_tracks_sorted_ancestors_and_rejects_duplicates() {
        let mut seen = SeenScopedPaths::with_capacity(4);
        assert!(seen.insert_if_absent(b"a", true));
        assert!(seen.insert_if_absent(b"a/b", true));
        assert!(seen.insert_if_absent(b"a/b/main.omg", false));
        assert!(seen.insert_if_absent(b"b/mod.omg", false));
        // Out-of-order insertion triggers binary search + sorted shift.
        assert!(seen.insert_if_absent(b"a/a", true));
        // Duplicate preserves existing partial-ancestor vs declared flag.
        assert!(!seen.insert_if_absent(b"a/b", false));
        assert!(!seen.insert_if_absent(b"b/mod.omg", true));

        assert_eq!(seen.get(b"a"), Some(true));
        assert_eq!(seen.get(b"a/a"), Some(true));
        assert_eq!(seen.get(b"a/b"), Some(true));
        assert_eq!(seen.get(b"a/b/main.omg"), Some(false));
        assert_eq!(seen.get(b"b/mod.omg"), Some(false));
        assert_eq!(seen.get(b"missing"), None);
    }
}
