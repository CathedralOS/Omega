// Path resolution, symlink traversal, `realpath`, and sorted directory-entry
// table helpers for `private_filesystem`.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum FinalSymlink {
    /// Follow a final symbolic link unconditionally.
    Follow,
    /// Follow a final symbolic link only when the path has a trailing slash.
    FollowTrailingSlash,
    /// Never follow a final symbolic link, even with a trailing slash.
    NoFollow,
}

// Check the first and last sorted entries before falling back to binary search
// so boundary hits and sorted appends avoid binary-search overhead.
fn search_directory_entry(entries: &[(Vec<u8>, NodeId)], name: &[u8]) -> Result<usize, usize> {
    let Some((first, _)) = entries.first() else {
        return Err(0);
    };
    match first.as_slice().cmp(name) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match entries[last_index].0.as_slice().cmp(name) {
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Less => return Err(entries.len()),
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return Err(1);
    }
    match entries[1..last_index].binary_search_by(|(entry, _)| entry.as_slice().cmp(name)) {
        Ok(offset) => Ok(offset + 1),
        Err(offset) => Err(offset + 1),
    }
}

impl PrivateLinuxFilesystem {
    /// Canonicalize `path` within this private namespace, following symbolic
    /// links and resolving `.` and `..` components from `/`.
    pub fn realpath(&self, path: &[u8]) -> Result<Vec<u8>, i64> {
        if path.is_empty() {
            return Err(ENOENT);
        }
        if path.len() >= PATH_MAX {
            return Err(ENAMETOOLONG);
        }
        let mut depth = 0usize;
        let mut current = ROOT;
        let mut canonical = Vec::with_capacity(path.len().max(1));
        let mut component_starts = Vec::new();
        self.resolve_canonical(
            path,
            &mut current,
            &mut canonical,
            &mut component_starts,
            &mut depth,
        )?;
        if canonical.is_empty() {
            canonical.push(b'/');
        }
        if canonical.len() >= PATH_MAX {
            return Err(ENAMETOOLONG);
        }
        Ok(canonical)
    }

    pub(super) fn resolve_canonical(
        &self,
        path: &[u8],
        current: &mut NodeId,
        canonical: &mut Vec<u8>,
        component_starts: &mut Vec<usize>,
        depth: &mut usize,
    ) -> Result<(), i64> {
        if path.is_empty() {
            return Err(ENOENT);
        }
        if path.len() >= PATH_MAX {
            return Err(ENAMETOOLONG);
        }
        if path[0] == b'/' {
            *current = ROOT;
            canonical.clear();
            component_starts.clear();
        }
        let trailing_slash = path.ends_with(b"/");
        for component in path
            .split(|byte| *byte == b'/')
            .filter(|part| !part.is_empty())
        {
            if component.len() > NAME_MAX {
                return Err(ENAMETOOLONG);
            }
            if !self.is_directory(*current) {
                return Err(ENOTDIR);
            }
            if !self.permits(*current, 1) {
                return Err(EACCES);
            }
            match component {
                b"." => {}
                b".." => {
                    if let Contents::Directory { parent, .. } = &self.node(*current)?.contents {
                        *current = *parent;
                        if let Some(start) = component_starts.pop() {
                            canonical.truncate(start);
                        }
                    } else {
                        return Err(ENOTDIR);
                    }
                }
                name => {
                    let found = self.entry(*current, name).ok_or(ENOENT)?;
                    if let Contents::Symlink(target) = &self.node(found)?.contents {
                        *depth += 1;
                        if *depth > SYMLINK_DEPTH {
                            return Err(ELOOP);
                        }
                        self.resolve_canonical(
                            target,
                            current,
                            canonical,
                            component_starts,
                            depth,
                        )?;
                    } else {
                        *current = found;
                        component_starts.push(canonical.len());
                        canonical.push(b'/');
                        canonical.extend_from_slice(name);
                    }
                }
            }
        }
        if trailing_slash && !self.is_directory(*current) {
            return Err(ENOTDIR);
        }
        Ok(())
    }

    pub(super) fn node(&self, node: NodeId) -> Result<&Node, i64> {
        self.nodes.get(node).and_then(Option::as_ref).ok_or(EBADF)
    }

    pub(super) fn node_mut(&mut self, node: NodeId) -> Result<&mut Node, i64> {
        self.nodes
            .get_mut(node)
            .and_then(Option::as_mut)
            .ok_or(EBADF)
    }

    pub(super) fn description_mut(&mut self, description: usize) -> Result<&mut Description, i64> {
        self.descriptions
            .get_mut(description)
            .and_then(Option::as_mut)
            .ok_or(EBADF)
    }

    pub(super) fn description_of(&self, guest: i32) -> Result<usize, i64> {
        match usize::try_from(guest)
            .ok()
            .and_then(|index| self.guests.get(index))
        {
            Some(Guest::Open(description)) => Ok(*description),
            _ => Err(EBADF),
        }
    }

    pub(super) fn node_of(&self, guest: i32) -> Result<NodeId, i64> {
        let description = self.description_of(guest)?;
        Ok(self.descriptions[description].as_ref().ok_or(EBADF)?.node)
    }

    pub(super) fn is_directory(&self, node: NodeId) -> bool {
        self.node(node)
            .is_ok_and(|node| matches!(node.contents, Contents::Directory { .. }))
    }

    // Whether the owner bit `bit` (4 read, 2 write, 1 search) is set. The
    // process owns every node, and without capabilities owner bits decide.
    pub(super) fn permits(&self, node: NodeId, bit: u32) -> bool {
        self.node(node)
            .is_ok_and(|node| node.permissions & (bit << 6) != 0)
    }

    pub(super) fn directory_operand_node(&self, at: i32) -> Result<NodeId, i64> {
        if at == LINUX_AT_FDCWD {
            // The working directory is the namespace root.
            Ok(ROOT)
        } else {
            self.node_of(at)
        }
    }

    pub(super) fn entry(&self, directory: NodeId, name: &[u8]) -> Option<NodeId> {
        let Ok(Node {
            contents: Contents::Directory { entries, .. },
            ..
        }) = self.node(directory)
        else {
            return None;
        };
        search_directory_entry(entries, name)
            .ok()
            .map(|index| entries[index].1)
    }

    // Resolve `path` relative to `at`. Every intermediate component must be a
    // searchable directory, following symlinks; the final component's symlink
    // handling is selected by `final_symlink`.
    pub(super) fn lookup(
        &self,
        at: i32,
        path: &[u8],
        final_symlink: FinalSymlink,
    ) -> Result<Lookup, i64> {
        if path.is_empty() {
            return Err(ENOENT);
        }
        if path.len() >= PATH_MAX {
            return Err(ENAMETOOLONG);
        }
        let start = if path.first() == Some(&b'/') {
            ROOT
        } else {
            let start = self.directory_operand_node(at)?;
            if !self.is_directory(start) {
                return Err(ENOTDIR);
            }
            start
        };
        let mut depth = 0;
        self.walk(start, path, final_symlink, &mut depth)
    }

    pub(super) fn walk(
        &self,
        start: NodeId,
        path: &[u8],
        final_symlink: FinalSymlink,
        depth: &mut usize,
    ) -> Result<Lookup, i64> {
        let mut directory = if path.first() == Some(&b'/') {
            ROOT
        } else {
            start
        };
        let trailing_slash = path.last() == Some(&b'/');
        let mut components = path
            .split(|byte| *byte == b'/')
            .filter(|component| !component.is_empty())
            .peekable();
        if components.peek().is_none() {
            return Ok(Lookup {
                parent: directory,
                name: Vec::new(),
                node: Some(directory),
                trailing_slash,
            });
        }
        while let Some(component) = components.next() {
            if component.len() > NAME_MAX {
                return Err(ENAMETOOLONG);
            }
            if !self.is_directory(directory) {
                return Err(ENOTDIR);
            }
            if !self.permits(directory, 1) {
                return Err(EACCES);
            }
            let last = components.peek().is_none();
            let next = match component {
                b"." => Some(directory),
                b".." => match &self.node(directory)?.contents {
                    Contents::Directory { parent, .. } => Some(*parent),
                    Contents::File(_) | Contents::Symlink(_) => return Err(ENOTDIR),
                },
                name => self.entry(directory, name),
            };
            let dotted = matches!(component, b"." | b"..");
            if last {
                if let Some(found) = next
                    && let Contents::Symlink(target) = &self.node(found)?.contents
                {
                    let should_follow = match final_symlink {
                        FinalSymlink::Follow => true,
                        FinalSymlink::FollowTrailingSlash => trailing_slash,
                        FinalSymlink::NoFollow => false,
                    };
                    if should_follow {
                        *depth += 1;
                        if *depth > SYMLINK_DEPTH {
                            return Err(ELOOP);
                        }
                        let mut resolved =
                            self.walk(directory, target, FinalSymlink::Follow, depth)?;
                        resolved.trailing_slash |= trailing_slash;
                        if resolved.trailing_slash
                            && resolved.node.is_some_and(|node| !self.is_directory(node))
                        {
                            return Err(ENOTDIR);
                        }
                        return Ok(resolved);
                    }
                }
                if final_symlink != FinalSymlink::NoFollow
                    && trailing_slash
                    && next.is_some_and(|node| !self.is_directory(node))
                {
                    return Err(ENOTDIR);
                }
                return Ok(Lookup {
                    parent: directory,
                    name: if dotted {
                        Vec::new()
                    } else {
                        component.to_vec()
                    },
                    node: next,
                    trailing_slash,
                });
            }
            let Some(mut found) = next else {
                return Err(ENOENT);
            };
            if let Contents::Symlink(target) = &self.node(found)?.contents {
                *depth += 1;
                if *depth > SYMLINK_DEPTH {
                    return Err(ELOOP);
                }
                found = self
                    .walk(directory, target, FinalSymlink::Follow, depth)?
                    .node
                    .ok_or(ENOENT)?;
            }
            directory = found;
        }
        unreachable!("the final component returns")
    }

    pub(super) fn existing(&self, at: i32, path: &[u8], follow: bool) -> Result<NodeId, i64> {
        let policy = if follow {
            FinalSymlink::Follow
        } else {
            FinalSymlink::FollowTrailingSlash
        };
        self.lookup(at, path, policy)?.node.ok_or(ENOENT)
    }

    // The parent of a component this call creates or removes, which must be a
    // live, writable, searchable directory; `.`/`..` and the root name no entry.
    pub(super) fn creatable(&self, lookup: &Lookup) -> Result<(), i64> {
        if lookup.name.is_empty() {
            return Err(if lookup.node.is_some() {
                EEXIST
            } else {
                ENOENT
            });
        }
        if self.node(lookup.parent)?.links == 0 {
            return Err(ENOENT);
        }
        if !self.permits(lookup.parent, 2) || !self.permits(lookup.parent, 1) {
            return Err(EACCES);
        }
        Ok(())
    }

    pub(super) fn live_node_count(&self) -> usize {
        self.nodes.len().saturating_sub(self.free_nodes.len())
    }

    pub(super) fn can_insert_node(&self) -> Result<(), i64> {
        if self.live_node_count() >= NODE_LIMIT {
            return Err(ENOSPC);
        }
        Ok(())
    }

    pub(super) fn insert_node(
        &mut self,
        contents: Contents,
        permissions: u32,
    ) -> Result<NodeId, i64> {
        self.can_insert_node()?;
        let now = now();
        let node = Node {
            contents,
            permissions,
            uid: 0,
            gid: 0,
            links: 1,
            descriptions: 0,
            accessed: now,
            modified: now,
            changed: now,
            flock: None,
        };
        if let Some(free) = self.free_nodes.pop() {
            self.nodes[free] = Some(node);
            Ok(free)
        } else {
            self.nodes.push(Some(node));
            Ok(self.nodes.len() - 1)
        }
    }

    pub(super) fn can_link_entry(&self, directory: NodeId, name: &[u8]) -> Result<(), i64> {
        let parent = self.node(directory)?;
        let Contents::Directory { entries, .. } = &parent.contents else {
            return Err(ENOTDIR);
        };
        if search_directory_entry(entries, name).is_ok() {
            return Err(EEXIST);
        }
        if entries.len() >= DIRECTORY_ENTRY_LIMIT {
            return Err(ENOSPC);
        }
        Ok(())
    }

    pub(super) fn link_entry(
        &mut self,
        directory: NodeId,
        name: &[u8],
        node: NodeId,
    ) -> Result<(), i64> {
        let now = now();
        let parent = self.node_mut(directory)?;
        let Contents::Directory { entries, .. } = &mut parent.contents else {
            return Err(ENOTDIR);
        };
        let index = search_directory_entry(entries, name).err().ok_or(EEXIST)?;
        if entries.len() >= DIRECTORY_ENTRY_LIMIT {
            return Err(ENOSPC);
        }
        entries.insert(index, (name.to_vec(), node));
        parent.modified = now;
        parent.changed = now;
        Ok(())
    }

    pub(super) fn unlink_entry(&mut self, directory: NodeId, name: &[u8]) -> Result<NodeId, i64> {
        let now = now();
        let parent = self.node_mut(directory)?;
        let Contents::Directory { entries, .. } = &mut parent.contents else {
            return Err(ENOTDIR);
        };
        let index = search_directory_entry(entries, name).map_err(|_| ENOENT)?;
        let (_, node) = entries.remove(index);
        parent.modified = now;
        parent.changed = now;
        Ok(node)
    }

    // Drop one name or description; the node's storage goes with the last.
    pub(super) fn release(&mut self, node: NodeId) {
        let Some(entry) = self.nodes.get(node).and_then(Option::as_ref) else {
            return;
        };
        // A directory, like a file, lives while a name or description holds it.
        if entry.links == 0
            && entry.descriptions == 0
            && node != ROOT
            && let Some(removed) = self.nodes[node].take()
        {
            match removed.contents {
                Contents::File(bytes) | Contents::Symlink(bytes) => {
                    self.stored = self.stored.saturating_sub(bytes.len());
                }
                Contents::Directory { .. } => {}
            }
            self.free_nodes.push(node);
        }
    }
}
