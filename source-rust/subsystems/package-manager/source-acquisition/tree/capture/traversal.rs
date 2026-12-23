// No-follow capability directory traversal helpers, `WorkQueue`, and closing drift sweeps (`verify_captured_tree`).

use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};

use platform_custody::capability::fs::Dir as CapabilityDirectory;

use super::traversal_observations::{SourceEntry, SourceEntryKind, SourceTreePolicy};
use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::error::{local_source_changed, too_many_files};
use crate::source_acquisition::limits::{DEFAULT_BUILD_OUTPUT_DIRECTORY, LocalSourceLimits};
#[cfg(test)]
use crate::source_acquisition::tree::filesystem::{
    CapturedEntryObservation, require_unchanged_entry,
};
use crate::source_acquisition::tree::filesystem::{IoResultAt, io_error, open_captured_directory};

/// Cap retained capability directory handles so deep or wide trees never press
/// against host file-descriptor limits while still avoiding per-file root walks.
pub(super) const MAX_OPEN_DIRECTORIES: usize = 256;

/// Cap parallel filesystem workers. On Windows (NT file-object creation) and
/// macOS (APFS VFS inode locks), throughput peaks at 4 workers and regresses
/// past 4 threads due to kernel lock contention.
#[cfg(any(windows, target_os = "macos"))]
pub(super) const MAX_CAPTURE_WORKERS: usize = 4;
#[cfg(not(any(windows, target_os = "macos")))]
pub(super) const MAX_CAPTURE_WORKERS: usize = 8;

pub(super) fn capture_worker_count(work_items: usize) -> usize {
    if work_items < 2 || worker_budget::on_budget_worker() {
        return 1;
    }
    std::thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(1)
        .clamp(1, MAX_CAPTURE_WORKERS)
        .min(work_items)
}

/// Non-blocking work stack shared by up to `worker_limit` `worker_budget::scope`
/// workers. Workers never block on a condvar; if the stack drains, a helper
/// exits and decrements `active_workers`, and any worker pushing fresh tasks
/// spawns replacements up to `worker_limit`.
pub(super) struct BoundedBudgetStack<T> {
    items: Mutex<Vec<T>>,
    active_workers: AtomicUsize,
    worker_limit: usize,
}

impl<T> BoundedBudgetStack<T> {
    pub(super) fn new(initial: Vec<T>, worker_limit: usize) -> Self {
        Self {
            items: Mutex::new(initial),
            active_workers: AtomicUsize::new(1),
            worker_limit: worker_limit.max(1),
        }
    }

    pub(super) fn pop(&self) -> Option<T> {
        self.items
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .pop()
    }

    pub(super) fn push_many(&self, incoming: impl IntoIterator<Item = T>) -> usize {
        let mut guard = self
            .items
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        guard.extend(incoming);
        guard.len()
    }

    pub(super) fn clear(&self) {
        self.items
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
            .clear();
    }

    pub(super) fn claim_helpers(&self, queued_items: usize) -> usize {
        let mut claimed = 0;
        while claimed < queued_items {
            let current = self.active_workers.load(Ordering::Relaxed);
            if current >= self.worker_limit {
                break;
            }
            if self
                .active_workers
                .compare_exchange_weak(current, current + 1, Ordering::AcqRel, Ordering::Relaxed)
                .is_ok()
            {
                claimed += 1;
            }
        }
        claimed
    }

    pub(super) fn release_worker(&self) {
        self.active_workers.fetch_sub(1, Ordering::Release);
    }
}

pub(super) struct BudgetHelperGuard<'a, T>(pub(super) &'a BoundedBudgetStack<T>);

impl<T> Drop for BudgetHelperGuard<'_, T> {
    fn drop(&mut self) {
        self.0.release_worker();
    }
}

/// Shared dynamic work stack for single-scope parallel tree traversal.
/// Workers pop work, push newly discovered children, and exit once no items
/// remain and no other worker is active.
pub(super) struct WorkQueue<T> {
    state: Mutex<QueueState<T>>,
    ready: Condvar,
}

struct QueueState<T> {
    items: Vec<T>,
    active: usize, // Number of popped items currently held by `WorkGuard`s.
    closed: bool,  // Set once all work drains or any worker cancels/panics.
}

impl<T> WorkQueue<T> {
    pub(super) fn new(initial: Vec<T>) -> Self {
        Self {
            state: Mutex::new(QueueState {
                items: initial,
                active: 0,
                closed: false,
            }),
            ready: Condvar::new(),
        }
    }

    pub(super) fn push(&self, item: T) {
        let mut state = self.state.lock().expect("work queue lock poisoned");
        if !state.closed {
            state.items.push(item);
            self.ready.notify_one();
        }
    }

    pub(super) fn push_many(&self, items: impl IntoIterator<Item = T>) {
        let mut state = self.state.lock().expect("work queue lock poisoned");
        if !state.closed {
            let before = state.items.len();
            state.items.extend(items);
            let added = state.items.len() - before;
            if added == 1 {
                self.ready.notify_one();
            } else if added > 1 {
                self.ready.notify_all();
            }
        }
    }

    pub(super) fn cancel(&self) {
        let mut state = self.state.lock().expect("work queue lock poisoned");
        state.closed = true;
        state.items.clear();
        self.ready.notify_all();
    }

    pub(super) fn pop(&self) -> Option<(T, WorkGuard<'_, T>)> {
        let mut state = self.state.lock().expect("work queue lock poisoned");
        loop {
            if state.closed {
                return None;
            }
            if let Some(item) = state.items.pop() {
                state.active += 1;
                return Some((item, WorkGuard { queue: self }));
            }
            if state.active == 0 {
                state.closed = true;
                self.ready.notify_all();
                return None;
            }
            state = self.ready.wait(state).expect("work queue lock poisoned");
        }
    }

    fn finish_one(&self, panicked: bool) {
        let mut state = self
            .state
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        state.active = state.active.saturating_sub(1);
        if panicked {
            state.closed = true;
            state.items.clear();
            self.ready.notify_all();
        } else if state.active == 0 && state.items.is_empty() {
            state.closed = true;
            self.ready.notify_all();
        }
    }
}

/// Decrements `WorkQueue::active` on drop (including unwind) so a panicking
/// worker cannot leave sibling threads blocked forever in `WorkQueue::pop`.
pub(super) struct WorkGuard<'a, T> {
    queue: &'a WorkQueue<T>,
}

impl<T> Drop for WorkGuard<'_, T> {
    fn drop(&mut self) {
        self.queue.finish_one(std::thread::panicking());
    }
}

// Bounded cache of open capability directory handles keyed by sorted relative path.
// Clears on reaching `MAX_OPEN_DIRECTORIES` so deep trees stay below host FD limits.
pub(super) struct OpenDirectoryHandles {
    root: Arc<CapabilityDirectory>,
    entries: Vec<(PathBuf, Arc<CapabilityDirectory>)>,
}

impl OpenDirectoryHandles {
    pub(super) fn new(
        root_directory: &CapabilityDirectory,
        root_display: &Path,
    ) -> Result<Self, SourceResolveError> {
        Ok(Self {
            root: Arc::new(root_directory.try_clone().at(root_display)?),
            entries: Vec::new(),
        })
    }

    pub(super) fn open(
        &mut self,
        relative_path: &Path,
        root_display: &Path,
    ) -> Result<Arc<CapabilityDirectory>, SourceResolveError> {
        if relative_path.as_os_str().is_empty() {
            return Ok(Arc::clone(&self.root));
        }
        if let Ok(existing_index) = find_sorted_dir_entry(&self.entries, relative_path) {
            return Ok(Arc::clone(&self.entries[existing_index].1));
        }
        if self.entries.len() >= MAX_OPEN_DIRECTORIES {
            self.entries.clear();
        }
        let parent = relative_path.parent().unwrap_or(Path::new(""));
        let parent_directory = self.open(parent, root_display)?;
        let leaf = relative_path
            .file_name()
            .expect("nonempty directory relative path");
        let display_path = root_display.join(relative_path);
        let child = open_verified_child(&parent_directory, leaf, &display_path)?;
        match self.entries.last_mut() {
            None => self
                .entries
                .push((relative_path.to_path_buf(), Arc::clone(&child))),
            Some((last_path, last_dir)) => match last_path.as_path().cmp(relative_path) {
                std::cmp::Ordering::Less => self
                    .entries
                    .push((relative_path.to_path_buf(), Arc::clone(&child))),
                std::cmp::Ordering::Equal => *last_dir = Arc::clone(&child),
                std::cmp::Ordering::Greater => {
                    match find_sorted_dir_entry(&self.entries, relative_path) {
                        Ok(existing_index) => {
                            self.entries[existing_index].1 = Arc::clone(&child);
                        }
                        Err(insert_index) => {
                            self.entries.insert(
                                insert_index,
                                (relative_path.to_path_buf(), Arc::clone(&child)),
                            );
                        }
                    }
                }
            },
        }
        Ok(child)
    }
}

fn find_sorted_dir_entry(
    entries: &[(PathBuf, Arc<CapabilityDirectory>)],
    relative_path: &Path,
) -> Result<usize, usize> {
    let Some((first_path, _)) = entries.first() else {
        return Err(0);
    };
    match first_path.as_path().cmp(relative_path) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match entries[last_index].0.as_path().cmp(relative_path) {
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Less => return Err(entries.len()),
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return Err(1);
    }
    match entries[1..last_index]
        .binary_search_by(|(existing_path, _)| existing_path.as_path().cmp(relative_path))
    {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

fn open_verified_child_lazy(
    parent_directory: &CapabilityDirectory,
    leaf: &OsStr,
    display_path: impl FnOnce() -> PathBuf,
) -> Result<Arc<CapabilityDirectory>, SourceResolveError> {
    match open_captured_directory(parent_directory, leaf, Path::new("")) {
        Ok(child) => Ok(Arc::new(child)),
        Err(error)
            if matches!(
                error.kind(),
                std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
            ) =>
        {
            Err(local_source_changed(&display_path()))
        }
        Err(error) => Err(io_error(&display_path(), error)),
    }
}

fn rebind_verify_error(error: SourceResolveError, display_path: PathBuf) -> SourceResolveError {
    if matches!(error, SourceResolveError::LocalSourceChanged { .. }) {
        local_source_changed(&display_path)
    } else if let SourceResolveError::Io { message, .. } = error {
        SourceResolveError::Io {
            path: display_path,
            message,
        }
    } else {
        error
    }
}

pub(super) fn open_verified_child(
    parent_directory: &CapabilityDirectory,
    leaf: &OsStr,
    display_path: &Path,
) -> Result<Arc<CapabilityDirectory>, SourceResolveError> {
    match open_captured_directory(parent_directory, leaf, display_path) {
        Ok(child) => Ok(Arc::new(child)),
        Err(error)
            if matches!(
                error.kind(),
                std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
            ) =>
        {
            Err(local_source_changed(display_path))
        }
        Err(error) => Err(io_error(display_path, error)),
    }
}

fn open_from_root(
    root_directory: &CapabilityDirectory,
    relative_path: &Path,
    display_path: &Path,
) -> Result<Arc<CapabilityDirectory>, SourceResolveError> {
    let mut opened = root_directory.try_clone().at(display_path)?;
    for component in relative_path.components() {
        opened = match open_captured_directory(&opened, component.as_os_str(), display_path) {
            Ok(child) => child,
            Err(error)
                if matches!(
                    error.kind(),
                    std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
                ) =>
            {
                return Err(local_source_changed(display_path));
            }
            Err(error) => return Err(io_error(display_path, error)),
        };
    }
    Ok(Arc::new(opened))
}

pub(super) struct CapturedDirectoryObservation {
    pub(super) relative_path: PathBuf,
    pub(super) metadata: platform_custody::capability::fs::Metadata,
    pub(super) listed_names: Option<Vec<OsString>>, // `Some` for enumerated directories; `None` for partial ancestors of scoped leaves.
}

pub(super) struct CapturedMemberObservation {
    pub(super) relative_path: PathBuf,
    pub(super) metadata: platform_custody::capability::fs::Metadata,
}

#[derive(Default)]
pub(super) struct CapturedTreeObservations {
    pub(super) directories: Vec<CapturedDirectoryObservation>,
    pub(super) members: Vec<CapturedMemberObservation>,
}

#[cfg(test)]
pub(super) fn close_captured_directory(
    directory: &CapabilityDirectory,
    display_dir: &Path,
    opening_metadata: &platform_custody::capability::fs::Metadata,
    listed_names: &[OsString],
    observed_entries: &[CapturedEntryObservation],
) -> Result<(), SourceResolveError> {
    let closing_metadata = directory.dir_metadata().at(display_dir)?;
    require_unchanged_entry(opening_metadata, &closing_metadata, display_dir)?;

    let mut closed_names: Vec<OsString> = Vec::new();
    for entry in directory.entries().at(display_dir)? {
        closed_names.push(entry.at(display_dir)?.file_name());
    }
    closed_names.sort();
    if closed_names != listed_names {
        return Err(local_source_changed(display_dir));
    }

    for observation in observed_entries {
        let display_path = display_dir.join(&observation.name);
        let metadata = match directory.symlink_metadata(&observation.name) {
            Ok(metadata) => metadata,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                return Err(local_source_changed(&display_path));
            }
            Err(error) => return Err(io_error(&display_path, error)),
        };
        require_unchanged_entry(&observation.metadata, &metadata, &display_path)?;
    }
    Ok(())
}

enum VerifyTask<'a, 'b> {
    Directory {
        parent_directory: Option<Arc<CapabilityDirectory>>,
        record: &'a CapturedDirectoryObservation,
    },
    MemberBatch {
        directory: Arc<CapabilityDirectory>,
        members: &'b [&'a CapturedMemberObservation],
    },
}

enum VerifySink<'a, 'b, 'q> {
    Local(&'q mut Vec<VerifyTask<'a, 'b>>),
    Shared(&'q WorkQueue<VerifyTask<'a, 'b>>),
}

impl<'a, 'b> VerifySink<'a, 'b, '_> {
    fn push_many(&mut self, items: impl IntoIterator<Item = VerifyTask<'a, 'b>>) {
        match self {
            Self::Local(stack) => stack.extend(items),
            Self::Shared(queue) => queue.push_many(items),
        }
    }
}

fn group_by_parent<'a, T>(mut rows: Vec<(&'a Path, T)>) -> Vec<(&'a Path, Vec<T>)> {
    if !rows.is_sorted_by_key(|(left, _)| *left) {
        rows.sort_unstable_by_key(|(left, _)| *left);
    }
    let mut grouped: Vec<(&'a Path, Vec<T>)> = Vec::new();
    for (parent, item) in rows {
        if let Some((_, bucket)) = grouped.last_mut().filter(|(last, _)| *last == parent) {
            bucket.push(item);
        } else {
            grouped.push((parent, vec![item]));
        }
    }
    grouped
}

fn lookup_grouped<'b, T>(grouped: &'b [(&Path, Vec<T>)], key: &Path) -> Option<&'b [T]> {
    let (first_parent, first_items) = grouped.first()?;
    match (*first_parent).cmp(key) {
        std::cmp::Ordering::Equal => return Some(first_items.as_slice()),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = grouped.len() - 1;
    if last_index == 0 {
        return None;
    }
    let (last_parent, last_items) = &grouped[last_index];
    match (*last_parent).cmp(key) {
        std::cmp::Ordering::Equal => return Some(last_items.as_slice()),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return None;
    }
    grouped[1..last_index]
        .binary_search_by(|(parent, _)| (*parent).cmp(key))
        .ok()
        .map(|position| grouped[position + 1].1.as_slice())
}

// Re-open every observed directory without following symlinks and verify its opening
// metadata, included member list, and observed child metadata before publication so a
// replaced ancestor cannot redirect later checks.
pub(super) fn verify_captured_tree(
    root_directory: &CapabilityDirectory,
    root: &Path,
    observations: &CapturedTreeObservations,
    policy: SourceTreePolicy,
) -> Result<(), SourceResolveError> {
    let members_by_parent = group_by_parent(
        observations
            .members
            .iter()
            .map(|member| {
                let parent = member.relative_path.parent().unwrap_or(Path::new(""));
                (parent, member)
            })
            .collect(),
    );

    let mut dir_paths: Vec<&Path> = observations
        .directories
        .iter()
        .map(|record| record.relative_path.as_path())
        .collect();
    if !dir_paths.windows(2).all(|pair| pair[0] < pair[1]) {
        if !dir_paths.is_sorted() {
            dir_paths.sort_unstable();
        }
        dir_paths.dedup();
    }

    let dir_bounds = dir_paths
        .first()
        .copied()
        .map(|first| (first, dir_paths.len() - 1, dir_paths[dir_paths.len() - 1]));
    let mut child_rows: Vec<(&Path, &CapturedDirectoryObservation)> =
        Vec::with_capacity(observations.directories.len());
    let mut roots: Vec<&CapturedDirectoryObservation> = Vec::new();
    for record in &observations.directories {
        if record.relative_path.as_os_str().is_empty() {
            roots.push(record);
        } else {
            let parent = record.relative_path.parent().unwrap_or(Path::new(""));
            let has_parent = dir_bounds.is_some_and(|(first, last_index, last)| {
                if parent < first || parent > last {
                    false
                } else if parent == first || parent == last {
                    true
                } else if last_index <= 1 {
                    false
                } else {
                    dir_paths[1..last_index].binary_search(&parent).is_ok()
                }
            });
            if has_parent {
                child_rows.push((parent, record));
            } else {
                roots.push(record);
            }
        }
    }
    let children_by_parent = group_by_parent(child_rows);

    let root_arc = Arc::new(root_directory.try_clone().at(root)?);
    let mut initial_tasks: Vec<VerifyTask<'_, '_>> = roots
        .into_iter()
        .map(|record| VerifyTask::Directory {
            parent_directory: None,
            record,
        })
        .collect();

    // Handle any orphan member observations whose parent was not recorded in
    // `observations.directories` (only possible in synthetic unit fixtures).
    // Both `members_by_parent` and `dir_paths` are sorted by `&Path`.
    let mut orphan_members: Vec<(&Path, &[&CapturedMemberObservation])> = Vec::new();
    let mut directory_cursor = 0usize;
    for (parent, members) in &members_by_parent {
        while directory_cursor < dir_paths.len() && dir_paths[directory_cursor] < *parent {
            directory_cursor += 1;
        }
        if directory_cursor >= dir_paths.len() || dir_paths[directory_cursor] != *parent {
            orphan_members.push((*parent, members.as_slice()));
        }
    }

    let total_work = observations.directories.len() + observations.members.len();
    let use_budget_scope = total_work >= 32
        && worker_budget::on_budget_worker()
        && worker_budget::current_workers() > 1;
    let workers = if total_work < 32 || use_budget_scope {
        1
    } else {
        capture_worker_count(total_work)
    };

    let context = VerifyContext {
        root_directory,
        root_arc: &root_arc,
        root,
        children_by_parent: &children_by_parent,
        members_by_parent: &members_by_parent,
        parallel_members: use_budget_scope || workers > 1,
        policy,
    };

    if use_budget_scope {
        let failed = AtomicBool::new(false);
        let errors: Mutex<Vec<SourceResolveError>> = Mutex::new(Vec::new());
        let worker_limit = MAX_CAPTURE_WORKERS.min(worker_budget::current_workers());
        let initial_len = initial_tasks.len();
        let stack = BoundedBudgetStack::new(initial_tasks, worker_limit);
        worker_budget::scope(|scope| {
            let helpers = stack.claim_helpers(initial_len.saturating_sub(1));
            for _ in 0..helpers {
                let guard = BudgetHelperGuard(&stack);
                let stack_ref = &stack;
                let context_ref = &context;
                let failed_ref = &failed;
                let errors_ref = &errors;
                scope.spawn(move |inner_scope| {
                    let _guard = guard;
                    run_budget_verify(inner_scope, stack_ref, context_ref, failed_ref, errors_ref);
                });
            }
            run_budget_verify(scope, &stack, &context, &failed, &errors);
        });
        let mut errors = errors.into_inner().expect("error lock poisoned");
        if !errors.is_empty() {
            return Err(errors.remove(0));
        }
    } else if workers <= 1 {
        while let Some(task) = initial_tasks.pop() {
            let mut sink = VerifySink::Local(&mut initial_tasks);
            process_verify_task(task, &mut sink, &context)?;
        }
    } else {
        // Reversing keeps the first root at the top of the Vec stack.
        initial_tasks.reverse();
        let queue = WorkQueue::new(initial_tasks);
        let failed = AtomicBool::new(false);
        let errors: Mutex<Vec<SourceResolveError>> = Mutex::new(Vec::new());
        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(|| {
                    while let Some((task, _guard)) = queue.pop() {
                        let mut sink = VerifySink::Shared(&queue);
                        if !failed.load(Ordering::Relaxed)
                            && let Err(error) = process_verify_task(task, &mut sink, &context)
                        {
                            failed.store(true, Ordering::Relaxed);
                            queue.cancel();
                            errors.lock().expect("error lock poisoned").push(error);
                        }
                    }
                });
            }
        });
        let mut errors = errors.into_inner().expect("error lock poisoned");
        if !errors.is_empty() {
            return Err(errors.remove(0));
        }
    }

    if !orphan_members.is_empty() {
        let mut open_dirs = OpenDirectoryHandles::new(root_directory, root)?;
        for (parent, members) in orphan_members {
            let directory = open_dirs.open(parent, root)?;
            verify_member_slice(&directory, root, members, policy)?;
        }
    }
    Ok(())
}

struct VerifyContext<'a, 'b> {
    root_directory: &'b CapabilityDirectory,
    root_arc: &'b Arc<CapabilityDirectory>,
    root: &'b Path,
    children_by_parent: &'b [(&'a Path, Vec<&'a CapturedDirectoryObservation>)],
    members_by_parent: &'b [(&'a Path, Vec<&'a CapturedMemberObservation>)],
    parallel_members: bool,
    policy: SourceTreePolicy,
}

fn run_budget_verify<'scope, 'a: 'scope, 'b: 'scope>(
    scope: &worker_budget::Scope<'scope>,
    stack: &'scope BoundedBudgetStack<VerifyTask<'a, 'b>>,
    context: &'scope VerifyContext<'a, 'b>,
    failed: &'scope AtomicBool,
    errors: &'scope Mutex<Vec<SourceResolveError>>,
) {
    let mut spawned = Vec::new();
    let mut current_task = stack.pop();
    while let Some(task) = current_task.take() {
        if failed.load(Ordering::Relaxed) {
            return;
        }
        spawned.clear();
        let mut sink = VerifySink::Local(&mut spawned);
        if let Err(error) = process_verify_task(task, &mut sink, context) {
            failed.store(true, Ordering::Relaxed);
            stack.clear();
            errors.lock().expect("error lock poisoned").push(error);
            return;
        }
        current_task = spawned.pop();
        if !spawned.is_empty() {
            let queued = stack.push_many(spawned.drain(..));
            let helpers = stack.claim_helpers(queued);
            for _ in 0..helpers {
                let guard = BudgetHelperGuard(stack);
                scope.spawn(move |inner_scope| {
                    let _guard = guard;
                    run_budget_verify(inner_scope, stack, context, failed, errors);
                });
            }
        }
        if current_task.is_none() {
            current_task = stack.pop();
        }
    }
}

fn process_verify_task<'a, 'b>(
    task: VerifyTask<'a, 'b>,
    sink: &mut VerifySink<'a, 'b, '_>,
    context: &VerifyContext<'a, 'b>,
) -> Result<(), SourceResolveError> {
    match task {
        VerifyTask::Directory {
            parent_directory,
            record,
        } => {
            let display_path = || context.root.join(&record.relative_path);
            let directory = if record.relative_path.as_os_str().is_empty() {
                Arc::clone(context.root_arc)
            } else if let Some(parent_directory) = parent_directory {
                let leaf = record
                    .relative_path
                    .file_name()
                    .expect("nonempty directory relative path");
                open_verified_child_lazy(&parent_directory, leaf, display_path)?
            } else {
                open_from_root(
                    context.root_directory,
                    &record.relative_path,
                    &display_path(),
                )?
            };

            let closing_metadata = directory
                .dir_metadata()
                .map_err(|error| io_error(&display_path(), error))?;
            if let Err(error) =
                context
                    .policy
                    .verify_entry(&record.metadata, &closing_metadata, Path::new(""))
            {
                return Err(rebind_verify_error(error, display_path()));
            }

            let members = lookup_grouped(context.members_by_parent, record.relative_path.as_path());
            let mut verified_listings: Option<
                Vec<(OsString, Option<platform_custody::capability::fs::Metadata>)>,
            > = None;
            if let Some(listed_names) = &record.listed_names {
                let entries = directory
                    .entries_with_volume(closing_metadata.volume_serial_number())
                    .map_err(|error| io_error(&display_path(), error))?;
                if listed_names.is_empty() {
                    for entry in entries {
                        let name = entry
                            .map_err(|error| io_error(&display_path(), error))?
                            .file_name();
                        if !excluded_from_capture(context.policy, &record.relative_path, &name) {
                            return Err(local_source_changed(&display_path()));
                        }
                    }
                } else {
                    let keep_metadata = members.is_some();
                    let mut closed: Vec<(
                        OsString,
                        Option<platform_custody::capability::fs::Metadata>,
                    )> = Vec::with_capacity(listed_names.len());
                    for entry in entries {
                        let entry = entry.map_err(|error| io_error(&display_path(), error))?;
                        let name = entry.file_name();
                        if !excluded_from_capture(context.policy, &record.relative_path, &name) {
                            if closed.len() == listed_names.len() {
                                return Err(local_source_changed(&display_path()));
                            }
                            let meta = if keep_metadata {
                                entry.listing_metadata()
                            } else {
                                None
                            };
                            closed.push((name, meta));
                        }
                    }
                    if closed.len() != listed_names.len() {
                        return Err(local_source_changed(&display_path()));
                    }
                    if !closed.is_sorted_by(|left, right| left.0 <= right.0) {
                        closed.sort_unstable_by(|left, right| left.0.cmp(&right.0));
                    }
                    if closed
                        .iter()
                        .zip(listed_names.iter())
                        .any(|((name, _), expected)| name != expected)
                    {
                        return Err(local_source_changed(&display_path()));
                    }
                    if keep_metadata {
                        verified_listings = Some(closed);
                    }
                }
            } else if let Some(members) = members
                && members.len() >= 2
                && closing_metadata.volume_serial_number().is_some()
            {
                let entries = directory
                    .entries_with_volume(closing_metadata.volume_serial_number())
                    .map_err(|error| io_error(&display_path(), error))?;
                let mut closed: Vec<(
                    OsString,
                    Option<platform_custody::capability::fs::Metadata>,
                )> = Vec::with_capacity(members.len());
                for entry in entries {
                    let entry = entry.map_err(|error| io_error(&display_path(), error))?;
                    let name = entry.file_name();
                    if !excluded_from_capture(context.policy, &record.relative_path, &name) {
                        closed.push((name, entry.listing_metadata()));
                    }
                }
                if !closed.is_sorted_by(|left, right| left.0 <= right.0) {
                    closed.sort_unstable_by(|left, right| left.0.cmp(&right.0));
                }
                verified_listings = Some(closed);
            }

            if let Some(children) =
                lookup_grouped(context.children_by_parent, record.relative_path.as_path())
            {
                sink.push_many(children.iter().map(|child| VerifyTask::Directory {
                    parent_directory: Some(Arc::clone(&directory)),
                    record: child,
                }));
            }

            if let Some(members) = members {
                if let Some(listings) = verified_listings.as_deref() {
                    verify_member_slice_with_listings(
                        &directory,
                        context.root,
                        members,
                        listings,
                        context.policy,
                    )?;
                } else if context.parallel_members && members.len() >= 32 {
                    sink.push_many(members.chunks(16).map(|batch| VerifyTask::MemberBatch {
                        directory: Arc::clone(&directory),
                        members: batch,
                    }));
                } else {
                    verify_member_slice(&directory, context.root, members, context.policy)?;
                }
            }
            Ok(())
        }
        VerifyTask::MemberBatch { directory, members } => {
            verify_member_slice(&directory, context.root, members, context.policy)
        }
    }
}

fn verify_member_slice(
    directory: &CapabilityDirectory,
    root: &Path,
    members: &[&CapturedMemberObservation],
    policy: SourceTreePolicy,
) -> Result<(), SourceResolveError> {
    verify_member_slice_with_listings(directory, root, members, &[], policy)
}

fn verify_member_slice_with_listings(
    directory: &CapabilityDirectory,
    root: &Path,
    members: &[&CapturedMemberObservation],
    listings: &[(OsString, Option<platform_custody::capability::fs::Metadata>)],
    policy: SourceTreePolicy,
) -> Result<(), SourceResolveError> {
    for member in members {
        let name = member
            .relative_path
            .file_name()
            .expect("nonempty observed member path");
        let from_listing = if listings.is_empty() {
            None
        } else {
            listings
                .binary_search_by(|(entry_name, _)| entry_name.as_os_str().cmp(name))
                .ok()
                .and_then(|slot| listings[slot].1.as_ref())
        };
        let owned_fallback;
        let metadata = if let Some(metadata) = from_listing {
            metadata
        } else {
            owned_fallback = match directory.symlink_metadata(name) {
                Ok(metadata) => metadata,
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                    return Err(local_source_changed(&root.join(&member.relative_path)));
                }
                Err(error) => return Err(io_error(&root.join(&member.relative_path), error)),
            };
            &owned_fallback
        };
        if let Err(error) = policy.verify_entry(&member.metadata, metadata, Path::new("")) {
            let display_path = root.join(&member.relative_path);
            let error = if matches!(error, SourceResolveError::LocalSourceChanged { .. }) {
                local_source_changed(&display_path)
            } else if let SourceResolveError::Io { message, .. } = error {
                SourceResolveError::Io {
                    path: display_path,
                    message,
                }
            } else {
                error
            };
            return Err(error);
        }
    }
    Ok(())
}

pub(crate) fn excluded_from_capture(
    policy: SourceTreePolicy,
    logical_dir: &Path,
    name: &OsStr,
) -> bool {
    policy == SourceTreePolicy::LocalPackage
        && (name == ".git"
            || (logical_dir.as_os_str().is_empty()
                && (name == DEFAULT_BUILD_OUTPUT_DIRECTORY || is_root_control_file(name))))
}

pub(super) fn read_and_validate_symlink_target(
    root_directory: &CapabilityDirectory,
    root: &Path,
    directory: &CapabilityDirectory,
    logical_directory: &Path,
    name: &OsStr,
    link: &Path,
    policy: SourceTreePolicy,
) -> Result<PathBuf, SourceResolveError> {
    let raw_target = directory.read_link_contents(name).at(link)?;
    if raw_target.is_absolute() {
        return Err(SourceResolveError::SymlinkEscapesRoot {
            link: link.to_path_buf(),
            target: raw_target,
        });
    }
    let target_request = logical_directory.join(&raw_target);
    let target_display = root.join(&target_request);
    let relative_target = root_directory.canonicalize(&target_request).map_err(|_| {
        SourceResolveError::SymlinkEscapesRoot {
            link: link.to_path_buf(),
            target: target_display,
        }
    })?;
    if policy == SourceTreePolicy::LocalPackage {
        let mut first_is_build_output = false;
        for (component_index, component) in relative_target.components().enumerate() {
            let name = component.as_os_str();
            if name == ".git" || (component_index == 0 && is_root_control_file(name)) {
                return Err(SourceResolveError::SymlinkTargetsExcludedMetadata {
                    link: link.to_path_buf(),
                    target: root.join(&relative_target),
                });
            }
            if component_index == 0 && name == DEFAULT_BUILD_OUTPUT_DIRECTORY {
                first_is_build_output = true;
            }
        }
        if first_is_build_output {
            return Err(SourceResolveError::SymlinkTargetsExcludedBuildOutput {
                link: link.to_path_buf(),
                target: root.join(&relative_target),
            });
        }
    }
    Ok(raw_target)
}

fn is_root_control_file(name: &OsStr) -> bool {
    name.as_encoded_bytes().eq_ignore_ascii_case(b"omega.lock")
}

pub(super) fn push_entry(
    entries: &mut Vec<SourceEntry>,
    relative: PathBuf,
    relative_bytes: Vec<u8>,
    kind: SourceEntryKind,
    limits: LocalSourceLimits,
) -> Result<(), SourceResolveError> {
    if entries.len() >= limits.max_entries {
        return Err(too_many_files(limits.max_entries));
    }
    entries.push(SourceEntry {
        relative_bytes,
        relative_path: relative,
        kind,
    });
    Ok(())
}

pub(crate) fn canonical_relative_path_bytes(relative: &Path) -> Vec<u8> {
    let mut encoded = Vec::with_capacity(relative.as_os_str().as_encoded_bytes().len());
    for component in relative.components() {
        if !encoded.is_empty() {
            encoded.push(b'/');
        }
        encoded.extend_from_slice(component.as_os_str().as_encoded_bytes());
    }
    encoded
}

#[cfg(test)]
mod close_tests {
    #[cfg(unix)]
    use std::ffi::OsStr;
    use std::ffi::OsString;
    use std::path::PathBuf;

    use platform_custody::capability::ambient_authority;
    use platform_custody::capability::fs::Dir as CapabilityDirectory;

    use super::close_captured_directory;
    use crate::source_acquisition::SourceResolveError;
    use crate::source_acquisition::test_support::temp_root;
    use crate::source_acquisition::tree::filesystem::CapturedEntryObservation;

    struct DirectoryFixture {
        root: PathBuf,
        directory: CapabilityDirectory,
    }

    impl DirectoryFixture {
        fn new(name: &str, members: &[&str]) -> Self {
            let root = temp_root(name);
            std::fs::create_dir_all(&root).expect("create source fixture");
            for member in members {
                std::fs::write(root.join(member), b"captured bytes").expect("write member");
            }
            let directory = CapabilityDirectory::open_ambient_dir(&root, ambient_authority())
                .expect("retain fixture directory");
            Self { root, directory }
        }

        fn observe(&self) -> DirectoryObservation {
            let opening = self.directory.dir_metadata().expect("observe directory");
            let mut listed: Vec<OsString> = self
                .directory
                .entries()
                .expect("list fixture")
                .map(|entry| entry.expect("read fixture entry").file_name())
                .collect();
            listed.sort();
            let observed: Vec<CapturedEntryObservation> = listed
                .iter()
                .map(|name| CapturedEntryObservation {
                    name: name.clone(),
                    metadata: self
                        .directory
                        .symlink_metadata(name)
                        .expect("observe fixture member"),
                })
                .collect();
            DirectoryObservation {
                opening,
                listed,
                observed,
            }
        }

        fn close(&self, observation: &DirectoryObservation) -> Result<(), SourceResolveError> {
            close_captured_directory(
                &self.directory,
                &self.root,
                &observation.opening,
                &observation.listed,
                &observation.observed,
            )
        }
    }

    impl Drop for DirectoryFixture {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.root);
        }
    }

    struct DirectoryObservation {
        opening: platform_custody::capability::fs::Metadata,
        listed: Vec<OsString>,
        observed: Vec<CapturedEntryObservation>,
    }

    #[test]
    fn member_added_during_visit_rejects() {
        let fixture = DirectoryFixture::new("close-added", &["a.omg"]);
        let observation = fixture.observe();
        std::fs::write(fixture.root.join("late.omg"), b"late").expect("add member");
        assert!(matches!(
            fixture.close(&observation),
            Err(SourceResolveError::LocalSourceChanged { .. })
        ));
    }

    #[cfg(unix)]
    #[test]
    fn member_rewritten_in_place_with_restored_observations_rejects() {
        use std::io::Write;

        let fixture = DirectoryFixture::new("close-in-place", &["a.omg", "b.omg"]);
        let observation = fixture.observe();
        std::thread::sleep(std::time::Duration::from_millis(50));
        let member = fixture.root.join("b.omg");
        let recorded = fixture
            .directory
            .symlink_metadata(OsStr::new("b.omg"))
            .expect("record member metadata");
        let mut writer = std::fs::OpenOptions::new()
            .write(true)
            .truncate(true)
            .open(&member)
            .expect("rewrite member in place");
        writer
            .write_all(b"replaced bytes")
            .expect("same-length replacement");
        writer
            .set_times(
                std::fs::FileTimes::new()
                    .set_modified(recorded.modified().expect("recorded modified").into_std()),
            )
            .expect("restore the recorded modification time");
        assert!(matches!(
            fixture.close(&observation),
            Err(SourceResolveError::LocalSourceChanged { .. })
        ));
    }

    #[cfg(not(unix))]
    #[test]
    fn unix_close_recheck_legs_recorded_as_unavailable_on_this_host() {
        eprintln!(
            "SKIP: link-retarget and in-place-restore close-recheck coverage \
             requires a unix host (symlink spelling and kernel change time)"
        );
    }
}

#[cfg(test)]
mod tree_tests {
    use std::ffi::OsString;
    use std::path::{Path, PathBuf};

    use platform_custody::capability::ambient_authority;
    use platform_custody::capability::fs::Dir as CapabilityDirectory;

    use super::{
        CapturedDirectoryObservation, CapturedMemberObservation, CapturedTreeObservations,
        verify_captured_tree,
    };
    use crate::source_acquisition::SourceResolveError;
    use crate::source_acquisition::test_support::temp_root;

    struct TreeFixture {
        root: PathBuf,
        root_directory: CapabilityDirectory,
    }

    impl TreeFixture {
        fn new(name: &str) -> Self {
            let root = temp_root(name);
            std::fs::create_dir_all(root.join("sub/nested")).expect("create nested fixture");
            std::fs::write(root.join("a.omg"), b"root bytes").expect("write root member");
            std::fs::write(root.join("sub/b.omg"), b"nested bytes").expect("write nested member");
            std::fs::write(root.join("sub/nested/c.omg"), b"deep bytes")
                .expect("write deep member");
            let root_directory = CapabilityDirectory::open_ambient_dir(&root, ambient_authority())
                .expect("retain fixture root");
            Self {
                root,
                root_directory,
            }
        }

        fn observe(&self) -> CapturedTreeObservations {
            let mut observations = CapturedTreeObservations::default();
            Self::observe_directory(&self.root_directory, Path::new(""), &mut observations);
            observations
        }

        fn observe_directory(
            directory: &CapabilityDirectory,
            relative: &Path,
            observations: &mut CapturedTreeObservations,
        ) {
            let mut listed: Vec<OsString> = directory
                .entries()
                .expect("list directory")
                .map(|entry| entry.expect("read directory entry").file_name())
                .collect();
            listed.sort();
            observations.directories.push(CapturedDirectoryObservation {
                relative_path: relative.to_path_buf(),
                metadata: directory.dir_metadata().expect("observe directory"),
                listed_names: Some(listed.clone()),
            });
            for name in listed {
                let child_relative = relative.join(&name);
                let metadata = directory.symlink_metadata(&name).expect("observe member");
                observations.members.push(CapturedMemberObservation {
                    relative_path: child_relative.clone(),
                    metadata: metadata.clone(),
                });
                if metadata.is_dir() {
                    let child = directory.open_dir_nofollow(&name).expect("open member dir");
                    Self::observe_directory(&child, &child_relative, observations);
                }
            }
        }

        fn verify(
            &self,
            observations: &CapturedTreeObservations,
        ) -> Result<(), SourceResolveError> {
            verify_captured_tree(
                &self.root_directory,
                &self.root,
                observations,
                super::SourceTreePolicy::ExactMaterialized,
            )
        }
    }

    impl Drop for TreeFixture {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.root);
        }
    }

    #[test]
    fn member_removed_from_root_rejects() {
        let fixture = TreeFixture::new("tree-removed-root");
        let observations = fixture.observe();
        std::fs::remove_file(fixture.root.join("a.omg")).expect("remove root member");
        assert!(matches!(
            fixture.verify(&observations),
            Err(SourceResolveError::LocalSourceChanged { .. })
        ));
    }

    #[test]
    fn child_directory_replaced_after_its_close_rejects() {
        let fixture = TreeFixture::new("tree-replaced-dir");
        let observations = fixture.observe();
        std::fs::remove_dir_all(fixture.root.join("sub/nested")).expect("remove nested dir");
        std::fs::create_dir_all(fixture.root.join("sub/nested")).expect("recreate nested dir");
        assert!(matches!(
            fixture.verify(&observations),
            Err(SourceResolveError::LocalSourceChanged { .. })
        ));
    }

    #[test]
    fn capture_worker_count_stays_inline_on_budget_workers() {
        let budget = worker_budget::ExecutionBudget::with_workers(4).expect("create budget");
        let on_worker_count = budget.run(|| super::capture_worker_count(1024));
        assert_eq!(on_worker_count, 1);
    }

    #[test]
    fn panicking_work_queue_worker_unblocks_waiting_siblings() {
        let queue = super::WorkQueue::new(vec![1_u32]);
        let sibling_exited = std::sync::atomic::AtomicBool::new(false);
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            std::thread::scope(|scope| {
                let first = scope.spawn(|| {
                    let (item, _guard) = queue.pop().expect("initial work");
                    assert_eq!(item, 1);
                    panic!("simulated worker panic");
                });
                let second = scope.spawn(|| {
                    while let Some((_item, _guard)) = queue.pop() {}
                    sibling_exited.store(true, std::sync::atomic::Ordering::SeqCst);
                });
                let _ = first.join();
                second.join().expect("sibling worker should exit cleanly");
            });
        }));
        assert!(sibling_exited.load(std::sync::atomic::Ordering::SeqCst));
    }
}
