// Caller-selected source namespace (`SourceCaptureRequest`,
// `select_source_members`) shared by source acquisition and Build snapshots;
// callbacks supply metadata and child names without granting ambient host access.

#![forbid(unsafe_code)]

pub const FILESYSTEM_ROOT_RELATIVE_PATH_BYTE_LIMIT: usize = 16 * 1024 * 1024;

fn scan_canonical_path(relative: &[u8], allow_empty: bool, reject_drive_prefix: bool) -> bool {
    if relative.len() > FILESYSTEM_ROOT_RELATIVE_PATH_BYTE_LIMIT {
        return false;
    }
    if relative.is_empty() {
        return allow_empty;
    }
    if relative[0] == b'/' {
        return false;
    }
    let mut segment_start = 0usize;
    for (byte_index, &byte) in relative.iter().enumerate() {
        if byte == 0 || byte == b'\\' {
            return false;
        }
        if byte == b'/' {
            let segment = &relative[segment_start..byte_index];
            if segment.is_empty()
                || segment == b"."
                || segment == b".."
                || (reject_drive_prefix
                    && segment.len() >= 2
                    && segment[0].is_ascii_alphabetic()
                    && segment[1] == b':')
            {
                return false;
            }
            segment_start = byte_index + 1;
        }
    }
    let segment = &relative[segment_start..];
    !(segment.is_empty()
        || segment == b"."
        || segment == b".."
        || (reject_drive_prefix
            && segment.len() >= 2
            && segment[0].is_ascii_alphabetic()
            && segment[1] == b':'))
}

pub fn canonical_filesystem_metadata_path_is_canonical(relative: &[u8], allow_empty: bool) -> bool {
    scan_canonical_path(relative, allow_empty, false)
}

/// Logical names exposed by an immutable Build snapshot must round-trip as UTF-8.
pub fn source_snapshot_path_is_canonical(relative: &[u8], allow_root: bool) -> bool {
    scan_canonical_path(relative, allow_root, true) && std::str::from_utf8(relative).is_ok()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceCaptureObligation {
    Required, // Member must exist under the captured root; absence fails capture.
    Optional, // Absence is committed cleanly without failing capture.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceCaptureRequest {
    entries: Vec<(Vec<u8>, SourceCaptureObligation)>, // Sorted canonical relative paths mapped to their capture obligations.
}

impl SourceCaptureRequest {
    /// Selects the root subtree as an explicit acquisition-owned inventory.
    /// User entries still go through `new`, which rejects an empty path.
    pub fn entire_tree() -> Self {
        Self {
            entries: vec![(Vec::new(), SourceCaptureObligation::Required)],
        }
    }

    pub(crate) fn is_entire_tree(&self) -> bool {
        matches!(
            self.entries.as_slice(),
            [(path, SourceCaptureObligation::Required)] if path.is_empty()
        )
    }

    pub fn new(
        entries: impl IntoIterator<Item = (Vec<u8>, SourceCaptureObligation)>,
    ) -> Result<Self, String> {
        let entries = entries.into_iter();
        let mut request: Vec<(Vec<u8>, SourceCaptureObligation)> =
            Vec::with_capacity(entries.size_hint().0);
        let mut sorted = true;
        for (relative_path, obligation) in entries {
            if !source_snapshot_path_is_canonical(&relative_path, false) {
                return Err(format!(
                    "source capture entry must be a normalized relative path: {relative_path:?}"
                ));
            }
            if request
                .last()
                .is_some_and(|(last, _)| last.as_slice() >= relative_path.as_slice())
            {
                sorted = false;
            }
            request.push((relative_path, obligation));
        }
        if !sorted {
            request.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            if let Some(pair) = request.windows(2).find(|pair| pair[0].0 == pair[1].0) {
                return Err(format!("duplicate source entry: {:?}", pair[1].0));
            }
        }
        if request.len() > 1 {
            let mut prefix_stack: Vec<&[u8]> = Vec::new();
            for (relative_path, _) in &request {
                let path = relative_path.as_slice();
                while let Some(&top) = prefix_stack.last() {
                    if let Some(&next_byte) = path.strip_prefix(top).and_then(|rest| rest.first()) {
                        if next_byte == b'/' {
                            return Err(format!(
                                "source entry {relative_path:?} is nested inside declared entry {:?}",
                                top
                            ));
                        }
                        // ASCII `-` (45) and `.` (46) sort before `/` (47), so
                        // entries like `a-b` or `a.c` appear between `a` and
                        // `a/d`. Keep `top` on the stack until we pass `/`.
                        if next_byte < b'/' {
                            break;
                        }
                    }
                    prefix_stack.pop();
                }
                prefix_stack.push(path);
            }
        }
        Ok(Self { entries: request })
    }

    pub fn entries(&self) -> impl Iterator<Item = (&[u8], SourceCaptureObligation)> {
        self.entries
            .iter()
            .map(|(path, obligation)| (path.as_slice(), *obligation))
    }
}

/// A selection failure generated independently of the metadata provider.
/// Typed provider errors pass through unchanged; callers classify these variants
/// without parsing their diagnostic text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SourceSelectionError {
    RootNotDirectory,
    RowLimit { limit: usize },
    PathByteLimit { limit: usize },
    MissingRequired { path: Vec<u8> },
    MemberDisappeared { path: Vec<u8> },
    NoncanonicalPath { path: Vec<u8> },
    DuplicatePath { path: Vec<u8> },
}

impl std::fmt::Display for SourceSelectionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::RootNotDirectory => {
                formatter.write_str("canonical Source root is not a directory")
            }
            Self::RowLimit { limit } => write!(
                formatter,
                "canonical Source metadata exceeds its {limit}-row ceiling"
            ),
            Self::PathByteLimit { limit } => write!(
                formatter,
                "canonical Source metadata path bytes exceed {limit}"
            ),
            Self::MissingRequired { path } => write!(
                formatter,
                "required source capture entry `{}` is absent",
                String::from_utf8_lossy(path)
            ),
            Self::MemberDisappeared { path } => write!(
                formatter,
                "source capture member `{}` disappeared during capture",
                String::from_utf8_lossy(path)
            ),
            Self::NoncanonicalPath { path } => {
                write!(formatter, "Source path is not canonical metadata: {path:?}")
            }
            Self::DuplicatePath { path } => {
                write!(formatter, "Source selection duplicated a path: {path:?}")
            }
        }
    }
}

impl std::error::Error for SourceSelectionError {}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    hash
}

/// Flat open-addressed path table backed by a dense `Vec<(Vec<u8>, Member)>` and
/// a power-of-two FNV-1a index table (`u32::MAX` = empty slot).
struct SelectedPathTable<Member> {
    rows: Vec<(Vec<u8>, Member)>, // Dense insertion-order storage; sorted once on `into_sorted_vec`.
    slots: Vec<u32>, // Power-of-two linear-probing index into `rows`; `u32::MAX` is empty, grown at >50% load.
}

impl<Member> SelectedPathTable<Member> {
    fn with_root(root: Member) -> Self {
        let mut table = Self {
            rows: Vec::with_capacity(8),
            slots: vec![u32::MAX; 8],
        };
        let _ = table.insert(Vec::new(), root);
        table
    }

    fn len(&self) -> usize {
        self.rows.len()
    }

    fn get(&self, path: &[u8]) -> Option<&Member> {
        if self.rows.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut index = (fnv1a_64(path) as usize) & mask;
        loop {
            let slot = self.slots[index];
            if slot == u32::MAX {
                return None;
            }
            let row = &self.rows[slot as usize];
            if row.0.as_slice() == path {
                return Some(&row.1);
            }
            index = (index + 1) & mask;
        }
    }

    fn take_only_root(&mut self) -> Option<Member> {
        if self.rows.len() == 1 && self.rows[0].0.is_empty() {
            let (_, root) = self.rows.pop()?;
            self.slots.fill(u32::MAX);
            Some(root)
        } else {
            None
        }
    }

    fn grow(&mut self) {
        let new_cap = (self.slots.len() * 2).max(8);
        self.slots.clear();
        self.slots.resize(new_cap, u32::MAX);
        let mask = new_cap - 1;
        for (row_index, (path, _)) in self.rows.iter().enumerate() {
            let mut slot_index = (fnv1a_64(path) as usize) & mask;
            while self.slots[slot_index] != u32::MAX {
                slot_index = (slot_index + 1) & mask;
            }
            self.slots[slot_index] = row_index as u32;
        }
    }

    fn insert(&mut self, path: Vec<u8>, member: Member) -> Result<(), Vec<u8>> {
        if (self.rows.len() + 1) * 2 > self.slots.len() {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut index = (fnv1a_64(&path) as usize) & mask;
        loop {
            let slot = self.slots[index];
            if slot == u32::MAX {
                let row_index = self.rows.len() as u32;
                self.rows.push((path, member));
                self.slots[index] = row_index;
                return Ok(());
            }
            if self.rows[slot as usize].0 == path {
                return Err(path);
            }
            index = (index + 1) & mask;
        }
    }

    fn into_sorted_vec(mut self) -> Vec<(Vec<u8>, Member)> {
        if self.rows.len() > 1 && !self.rows.is_sorted_by(|left, right| left.0 <= right.0) {
            self.rows
                .sort_unstable_by(|left, right| left.0.cmp(&right.0));
        }
        self.rows
    }
}

/// Selects metadata without enumerating siblings of explicitly selected files.
///
/// `children` supplies the direct canonical children of a selected directory;
/// `lookup` supplies metadata without following a non-directory ancestor.
/// `limits` is `(row_limit, path_byte_limit)`. The root counts toward the row
/// budget; every admitted non-root path, including ancestors, counts toward
/// the path-byte budget. `validate_path` preserves the caller's path profile:
/// Build metadata uses portable canonical paths while native acquisition may
/// admit native filename bytes. User request entries remain portable.
pub fn select_source_members<Member, Error>(
    request: &SourceCaptureRequest,
    limits: (usize, usize),
    mut lookup: impl FnMut(&[u8]) -> Result<Option<Member>, Error>,
    is_directory: impl Fn(&Member) -> bool,
    mut visit_children: impl FnMut(
        &[u8],
        &mut dyn FnMut(&[u8]) -> Result<(), Error>,
    ) -> Result<(), Error>,
    validate_path: impl Fn(&[u8]) -> bool,
    selection_error: impl Fn(SourceSelectionError) -> Error,
) -> Result<Vec<(Vec<u8>, Member)>, Error> {
    let (row_limit, _) = limits;
    if row_limit == 0 {
        return Err(selection_error(SourceSelectionError::RowLimit { limit: 0 }));
    }
    let root = lookup(&[])?
        .filter(&is_directory)
        .ok_or_else(|| selection_error(SourceSelectionError::RootNotDirectory))?;
    let mut selected = SelectedPathTable::with_root(root);
    let mut pending = Vec::new();
    let mut aggregate_path_bytes = 0usize;
    for (declared, obligation) in request.entries() {
        if declared.is_empty() {
            // Only `entire_tree` constructs this entry. Move the retained root
            // into the ordinary traversal so it is looked up and retained once.
            let root = selected.take_only_root().expect("root was retained above");
            pending.push((Vec::new(), root));
            continue;
        }
        let mut reachable = true;
        for (end, _) in declared
            .iter()
            .enumerate()
            .filter(|(_, byte)| **byte == b'/')
        {
            let ancestor = &declared[..end];
            if let Some(member) = selected.get(ancestor) {
                if !is_directory(member) {
                    reachable = false;
                    break;
                }
                continue;
            }
            let Some(member) = lookup(ancestor)?.filter(&is_directory) else {
                reachable = false;
                break;
            };
            charge_scoped_member(
                selected.len(),
                limits,
                pending.len(),
                &mut aggregate_path_bytes,
                ancestor,
                &validate_path,
            )
            .map_err(&selection_error)?;
            let _ = selected.insert(ancestor.to_vec(), member);
        }
        let member = if reachable { lookup(declared)? } else { None };
        match member {
            Some(member) => {
                charge_scoped_member(
                    selected.len(),
                    limits,
                    pending.len(),
                    &mut aggregate_path_bytes,
                    declared,
                    &validate_path,
                )
                .map_err(&selection_error)?;
                pending.push((declared.to_vec(), member));
            }
            None if obligation == SourceCaptureObligation::Required => {
                return Err(selection_error(SourceSelectionError::MissingRequired {
                    path: declared.to_vec(),
                }));
            }
            None => {}
        }
    }
    while let Some((path, member)) = pending.pop() {
        if is_directory(&member) {
            visit_children(&path, &mut |child| {
                charge_scoped_member(
                    selected.len(),
                    limits,
                    pending.len() + 1,
                    &mut aggregate_path_bytes,
                    child,
                    &validate_path,
                )
                .map_err(&selection_error)?;
                let member = lookup(child)?.ok_or_else(|| {
                    selection_error(SourceSelectionError::MemberDisappeared {
                        path: child.to_vec(),
                    })
                })?;
                pending.push((child.to_vec(), member));
                Ok(())
            })?;
        }
        if let Err(path) = selected.insert(path, member) {
            return Err(selection_error(SourceSelectionError::DuplicatePath {
                path,
            }));
        }
    }
    Ok(selected.into_sorted_vec())
}

fn charge_scoped_member(
    selected_count: usize,
    limits: (usize, usize),
    pending_count: usize,
    aggregate_path_bytes: &mut usize,
    path: &[u8],
    validate_path: &impl Fn(&[u8]) -> bool,
) -> Result<(), SourceSelectionError> {
    let (row_limit, path_byte_limit) = limits;
    if selected_count
        .checked_add(pending_count)
        .is_none_or(|count| count >= row_limit)
    {
        return Err(SourceSelectionError::RowLimit { limit: row_limit });
    }
    if !validate_path(path) {
        return Err(SourceSelectionError::NoncanonicalPath {
            path: path.to_vec(),
        });
    }
    *aggregate_path_bytes = aggregate_path_bytes
        .checked_add(path.len())
        .filter(|bytes| *bytes <= path_byte_limit)
        .ok_or(SourceSelectionError::PathByteLimit {
            limit: path_byte_limit,
        })?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;

    fn request(entries: &[(&[u8], SourceCaptureObligation)]) -> SourceCaptureRequest {
        SourceCaptureRequest::new(
            entries
                .iter()
                .map(|(path, obligation)| (path.to_vec(), *obligation)),
        )
        .unwrap()
    }

    fn tree() -> Vec<(Vec<u8>, bool)> {
        let mut entries: Vec<(Vec<u8>, bool)> = [
            (b"".as_slice(), true),
            (b"src".as_slice(), true),
            (b"src/main.omg".as_slice(), false),
            (b"src/private".as_slice(), true),
            (b"src/private/key".as_slice(), false),
            (b"other.omg".as_slice(), false),
        ]
        .into_iter()
        .map(|(path, directory)| (path.to_vec(), directory))
        .collect();
        entries.sort_by(|left, right| left.0.cmp(&right.0));
        entries
    }

    fn tree_get(tree: &[(Vec<u8>, bool)], path: &[u8]) -> Option<bool> {
        tree.binary_search_by(|(entry, _)| entry.as_slice().cmp(path))
            .ok()
            .map(|index| tree[index].1)
    }

    fn select(
        request: &SourceCaptureRequest,
        tree: &[(Vec<u8>, bool)],
        rows: usize,
        path_bytes: usize,
    ) -> Result<Vec<(Vec<u8>, bool)>, String> {
        select_source_members(
            request,
            (rows, path_bytes),
            |path| Ok(tree_get(tree, path)),
            |directory| *directory,
            |path, visit_child| {
                let mut prefix = path.to_vec();
                if !prefix.is_empty() {
                    prefix.push(b'/');
                }
                for child in tree.iter().map(|(child, _)| child).filter(|child| {
                    child.starts_with(&prefix)
                        && child.len() > prefix.len()
                        && !child[prefix.len()..].contains(&b'/')
                }) {
                    visit_child(child)?;
                }
                Ok(())
            },
            |path| canonical_filesystem_metadata_path_is_canonical(path, false),
            |reason| reason.to_string(),
        )
    }

    #[test]
    fn file_selection_reads_ancestors_without_enumerating_or_reading_siblings() {
        let tree = tree();
        let looked_up = RefCell::new(Vec::new());
        let selected = select_source_members(
            &request(&[(b"src/main.omg", SourceCaptureObligation::Required)]),
            (3, 15),
            |path| {
                looked_up.borrow_mut().push(path.to_vec());
                Ok(tree_get(&tree, path))
            },
            |directory| *directory,
            |_, _| panic!("a file selection must not enumerate its parent directory"),
            |path| canonical_filesystem_metadata_path_is_canonical(path, false),
            |reason| reason.to_string(),
        )
        .unwrap();
        let expected = [b"".to_vec(), b"src".to_vec(), b"src/main.omg".to_vec()];
        assert_eq!(
            selected
                .into_iter()
                .map(|(path, _)| path)
                .collect::<Vec<_>>(),
            expected
        );
        assert_eq!(*looked_up.borrow(), expected);
    }

    #[test]
    fn a_selected_subtree_includes_descendants_without_selecting_other_roots() {
        let tree = tree();
        let selected = select(
            &request(&[(b"src", SourceCaptureObligation::Required)]),
            &tree,
            5,
            100,
        )
        .unwrap();
        assert!(tree_get(&selected, b"src/private/key").is_some());
        assert!(tree_get(&selected, b"other.omg").is_none());
        assert_eq!(selected.len(), 5);
    }

    #[test]
    fn explicit_entire_tree_retains_root_once_and_obeys_root_row_budget() {
        let tree = tree();
        let selected = select(&SourceCaptureRequest::entire_tree(), &tree, 6, 100).unwrap();
        assert_eq!(selected, tree);
        let root_only = vec![(Vec::new(), true)];
        assert_eq!(
            select(&SourceCaptureRequest::entire_tree(), &root_only, 1, 0).unwrap(),
            root_only
        );
        assert_eq!(
            select(&SourceCaptureRequest::entire_tree(), &root_only, 0, 0).unwrap_err(),
            "canonical Source metadata exceeds its 0-row ceiling"
        );
        assert_eq!(
            select(&SourceCaptureRequest::new([]).unwrap(), &tree, 1, 0).unwrap(),
            root_only
        );
    }

    #[test]
    fn missing_or_nondirectory_ancestors_respect_required_and_optional_obligations() {
        let tree = tree();
        for path in [b"absent/member".as_slice(), b"other.omg/member".as_slice()] {
            let selected = select(
                &request(&[(path, SourceCaptureObligation::Optional)]),
                &tree,
                2,
                100,
            )
            .unwrap();
            assert_eq!(selected, vec![(Vec::new(), true)]);
            let error = select(
                &request(&[(path, SourceCaptureObligation::Required)]),
                &tree,
                2,
                100,
            )
            .unwrap_err();
            assert_eq!(
                error,
                format!(
                    "required source capture entry `{}` is absent",
                    String::from_utf8_lossy(path)
                )
            );
        }
    }

    #[test]
    fn caller_budgets_count_ancestor_paths_and_all_selected_rows() {
        let tree = tree();
        let request = request(&[(b"src/main.omg", SourceCaptureObligation::Required)]);
        assert!(select(&request, &tree, 3, 15).is_ok());
        assert_eq!(
            select(&request, &tree, 2, 15).unwrap_err(),
            "canonical Source metadata exceeds its 2-row ceiling"
        );
        assert_eq!(
            select(&request, &tree, 3, 14).unwrap_err(),
            "canonical Source metadata path bytes exceed 14"
        );
    }

    #[test]
    fn malformed_duplicate_and_nested_user_entries_keep_their_refusals() {
        for path in [
            b"".as_slice(),
            b".".as_slice(),
            b"../a".as_slice(),
            b"a//b".as_slice(),
            b"C:/a".as_slice(),
            b"a/Z:entry".as_slice(),
            &[0xff],
        ] {
            let error =
                SourceCaptureRequest::new([(path.to_vec(), SourceCaptureObligation::Required)])
                    .unwrap_err();
            assert!(error.starts_with("source capture entry must be a normalized relative path:"));
        }
        let duplicate = SourceCaptureRequest::new([
            (b"main.omg".to_vec(), SourceCaptureObligation::Required),
            (b"main.omg".to_vec(), SourceCaptureObligation::Optional),
        ])
        .unwrap_err();
        assert!(duplicate.starts_with("duplicate source entry:"));
        let nested = SourceCaptureRequest::new([
            (b"src".to_vec(), SourceCaptureObligation::Optional),
            (b"src/main.omg".to_vec(), SourceCaptureObligation::Required),
        ])
        .unwrap_err();
        assert!(nested.contains("is nested inside declared entry"));
    }

    #[test]
    fn inconsistent_directory_observations_cannot_produce_a_successful_selection() {
        let request = request(&[(b"src", SourceCaptureObligation::Required)]);
        let select_children = |children: &[&[u8]], missing: bool| {
            select_source_members(
                &request,
                (10, 100),
                |path| {
                    Ok(match path {
                        b"" | b"src" => Some(true),
                        b"src/main.omg" if !missing => Some(false),
                        _ => None,
                    })
                },
                |directory| *directory,
                |_, visit_child| {
                    for child in children {
                        visit_child(child)?;
                    }
                    Ok(())
                },
                |path| canonical_filesystem_metadata_path_is_canonical(path, false),
                |reason| reason.to_string(),
            )
        };
        assert_eq!(
            select_children(&[b"src/main.omg"], true).unwrap_err(),
            "source capture member `src/main.omg` disappeared during capture"
        );
        assert!(
            select_children(&[b"src/main.omg", b"src/main.omg"], false)
                .unwrap_err()
                .starts_with("Source selection duplicated a path:")
        );
    }

    #[test]
    fn typed_callback_failures_survive_without_becoming_selection_errors() {
        #[derive(Debug, PartialEq, Eq)]
        enum Failure {
            LookupChanged,
            DirectoryChanged,
            Selection(SourceSelectionError),
        }
        let lookup = select_source_members(
            &SourceCaptureRequest::entire_tree(),
            (10, 100),
            |_| Err::<Option<bool>, _>(Failure::LookupChanged),
            |directory| *directory,
            |_, _| unreachable!(),
            |path| canonical_filesystem_metadata_path_is_canonical(path, false),
            Failure::Selection,
        )
        .unwrap_err();
        assert_eq!(lookup, Failure::LookupChanged);
        let directory = select_source_members(
            &SourceCaptureRequest::entire_tree(),
            (10, 100),
            |_| Ok(Some(true)),
            |directory| *directory,
            |_, _| Err(Failure::DirectoryChanged),
            |path| canonical_filesystem_metadata_path_is_canonical(path, false),
            Failure::Selection,
        )
        .unwrap_err();
        assert_eq!(directory, Failure::DirectoryChanged);
        let missing = select_source_members(
            &request(&[(b"main.omg", SourceCaptureObligation::Required)]),
            (10, 100),
            |path| Ok(path.is_empty().then_some(true)),
            |directory| *directory,
            |_, _| unreachable!(),
            |path| canonical_filesystem_metadata_path_is_canonical(path, false),
            Failure::Selection,
        )
        .unwrap_err();
        assert_eq!(
            missing,
            Failure::Selection(SourceSelectionError::MissingRequired {
                path: b"main.omg".to_vec()
            })
        );
    }

    #[test]
    fn callers_classify_resource_failures_without_parsing_diagnostics() {
        #[derive(Debug, PartialEq, Eq)]
        enum Failure {
            TooManyFiles(usize),
            Selection(SourceSelectionError),
        }
        let tree = tree();
        let error = select_source_members(
            &request(&[(b"src/main.omg", SourceCaptureObligation::Required)]),
            (2, 100),
            |path| Ok(tree_get(&tree, path)),
            |directory| *directory,
            |_, _| unreachable!(),
            |path| canonical_filesystem_metadata_path_is_canonical(path, false),
            |reason| match reason {
                SourceSelectionError::RowLimit { limit } => Failure::TooManyFiles(limit),
                other @ (SourceSelectionError::RootNotDirectory
                | SourceSelectionError::PathByteLimit { .. }
                | SourceSelectionError::MissingRequired { .. }
                | SourceSelectionError::MemberDisappeared { .. }
                | SourceSelectionError::NoncanonicalPath { .. }
                | SourceSelectionError::DuplicatePath { .. }) => Failure::Selection(other),
            },
        )
        .unwrap_err();
        assert_eq!(error, Failure::TooManyFiles(2));
    }

    #[test]
    fn native_descendant_names_do_not_broaden_portable_user_requests() {
        let names = vec![b"literal\\name".to_vec(), vec![0xff]];
        let mut tree = vec![
            (Vec::new(), true),
            (names[0].clone(), false),
            (names[1].clone(), false),
        ];
        tree.sort_by(|left, right| left.0.cmp(&right.0));
        let select = |validate_path: fn(&[u8]) -> bool| {
            select_source_members(
                &SourceCaptureRequest::entire_tree(),
                (3, 100),
                |path| Ok(tree_get(&tree, path)),
                |directory| *directory,
                |path, visit_child| {
                    assert!(path.is_empty());
                    for name in &names {
                        visit_child(name)?;
                    }
                    Ok(())
                },
                validate_path,
                std::convert::identity,
            )
        };
        let native = select(|path| {
            !path.is_empty()
                && path != b"."
                && path != b".."
                && !path.contains(&b'/')
                && !path.contains(&0)
        })
        .unwrap();
        assert_eq!(native, tree);
        let portable = select(|path| canonical_filesystem_metadata_path_is_canonical(path, false))
            .unwrap_err();
        assert_eq!(
            portable,
            SourceSelectionError::NoncanonicalPath {
                path: names[0].clone()
            }
        );
        for path in names {
            assert!(
                SourceCaptureRequest::new([(path, SourceCaptureObligation::Required)]).is_err()
            );
        }
    }

    #[test]
    fn nested_entry_detection_handles_ascii_interleaving_before_slash() {
        let valid = SourceCaptureRequest::new([
            (b"a".to_vec(), SourceCaptureObligation::Required),
            (b"a-b".to_vec(), SourceCaptureObligation::Required),
            (b"a.c".to_vec(), SourceCaptureObligation::Required),
            (b"a0".to_vec(), SourceCaptureObligation::Required),
        ]);
        assert!(valid.is_ok());

        let nested_under_a = SourceCaptureRequest::new([
            (b"a".to_vec(), SourceCaptureObligation::Required),
            (b"a-b".to_vec(), SourceCaptureObligation::Required),
            (b"a.c".to_vec(), SourceCaptureObligation::Required),
            (b"a/d".to_vec(), SourceCaptureObligation::Required),
        ]);
        assert!(nested_under_a.is_err());

        let nested_under_dash = SourceCaptureRequest::new([
            (b"a".to_vec(), SourceCaptureObligation::Required),
            (b"a-b".to_vec(), SourceCaptureObligation::Required),
            (b"a-b/c".to_vec(), SourceCaptureObligation::Required),
        ]);
        assert!(nested_under_dash.is_err());
    }
}
