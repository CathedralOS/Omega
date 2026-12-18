// Syntax-neutral declaration records, size ceilings, and projection custody for
// Git workspace resolution.
//
// During staged workspace discovery, `GitWorkspaceSession` authenticates and
// reads declaration blobs from exact repository paths (`build.omg` at the root,
// `<member>/build.omg` for each requested member) into `GitWorkspaceDeclaration`
// records bounded by `GitWorkspaceDeclarationLimits`. Once the package manager
// picks a member to materialize, `GitWorkspaceProjectionCustody` retains the
// authenticated root and member declarations alongside the selected member's
// path and tree OID so downstream stages can inspect them without re-opening the
// repository.

// Scope boundary: this module never parses Omega syntax and never copies
// workspace-level declaration files into the projected member's compilation
// root. Syntax parsing and member selection belong to the package manager; we
// only hold authenticated bytes and custody metadata.

use crate::source_acquisition::SourceRelativePath;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GitWorkspaceDeclarationLimits {
    maximum_members: usize, // Upper bound on declared members opened in one catalog.
    maximum_declaration_bytes: u64, // Per-file byte ceiling for any single `build.omg`.
    maximum_total_declaration_bytes: u64, // Combined byte ceiling across root + all member declarations; must be >= `maximum_declaration_bytes`.
}

impl GitWorkspaceDeclarationLimits {
    pub const fn new(
        maximum_members: usize,
        maximum_declaration_bytes: u64,
        maximum_total_declaration_bytes: u64,
    ) -> Self {
        Self {
            maximum_members,
            maximum_declaration_bytes,
            maximum_total_declaration_bytes,
        }
    }

    pub const fn maximum_members(self) -> usize {
        self.maximum_members
    }

    pub const fn maximum_declaration_bytes(self) -> u64 {
        self.maximum_declaration_bytes
    }

    pub const fn maximum_total_declaration_bytes(self) -> u64 {
        self.maximum_total_declaration_bytes
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GitWorkspaceDeclaration {
    member_path: Option<SourceRelativePath>, // `None` for the workspace root `build.omg`; `Some` for a member declaration.
    repository_path: String, // Exact slash-separated path inside the repository tree.
    object_id: String,       // Authenticated Git blob OID of `bytes`.
    bytes: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GitWorkspaceProjectionCustody {
    root_declaration: GitWorkspaceDeclaration,
    member_declarations: Vec<GitWorkspaceDeclaration>,
    selected_member_path: SourceRelativePath,
    selected_member_tree: String, // Authenticated Git tree OID of the projected member subtree.
}

impl GitWorkspaceProjectionCustody {
    pub(crate) fn new(
        root_declaration: GitWorkspaceDeclaration,
        member_declarations: Vec<GitWorkspaceDeclaration>,
        selected_member_path: SourceRelativePath,
        selected_member_tree: String,
    ) -> Self {
        Self {
            root_declaration,
            member_declarations,
            selected_member_path,
            selected_member_tree,
        }
    }

    pub const fn root_declaration(&self) -> &GitWorkspaceDeclaration {
        &self.root_declaration
    }

    pub fn member_declarations(&self) -> &[GitWorkspaceDeclaration] {
        &self.member_declarations
    }

    pub const fn selected_member_path(&self) -> &SourceRelativePath {
        &self.selected_member_path
    }

    pub fn selected_member_tree(&self) -> &str {
        &self.selected_member_tree
    }
}

impl GitWorkspaceDeclaration {
    pub(crate) fn root(repository_path: String, object_id: String, bytes: Vec<u8>) -> Self {
        Self {
            member_path: None,
            repository_path,
            object_id,
            bytes,
        }
    }

    pub(crate) fn member(
        member_path: SourceRelativePath,
        repository_path: String,
        object_id: String,
        bytes: Vec<u8>,
    ) -> Self {
        Self {
            member_path: Some(member_path),
            repository_path,
            object_id,
            bytes,
        }
    }

    pub const fn member_path(&self) -> Option<&SourceRelativePath> {
        self.member_path.as_ref()
    }

    pub fn repository_path(&self) -> &str {
        &self.repository_path
    }
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}
