// Authenticated root (`build.omg`) and member (`<member>/build.omg`)
// declaration opening (`open_root`, `open_members`) under bounded member-count
// and byte budgets without reading unrelated repository blobs.

use crate::source_acquisition::error::{too_many_bytes, too_many_files};
use crate::source_acquisition::git::cache::repository::VerifiedGitRepository;
use crate::source_acquisition::git::executable::GitExecutor;
use crate::source_acquisition::git::objects::{
    AuthenticatedGitTreeInspection, GitTreeEntry, GitTreeEntryKind,
};
use crate::source_acquisition::git::workspace::{
    GitWorkspaceDeclaration, GitWorkspaceDeclarationLimits,
};
use crate::source_acquisition::{LocalSourceLimits, SourceRelativePath, SourceResolveError};

pub(in crate::source_acquisition::git::resolution) fn open_root(
    inspection: &AuthenticatedGitTreeInspection,
    executor: &GitExecutor,
    repository: &VerifiedGitRepository,
    limits: LocalSourceLimits,
    declaration_limits: GitWorkspaceDeclarationLimits,
) -> Result<GitWorkspaceDeclaration, SourceResolveError> {
    validate_workspace_declaration_limits(limits, declaration_limits)?;
    let mut root_entries = inspection.open_regular_files(
        executor,
        repository,
        &[b"build.omg".as_slice()],
        LocalSourceLimits {
            max_entries: 1,
            max_bytes: declaration_limits
                .maximum_declaration_bytes()
                .min(limits.max_bytes),
            max_depth: limits.max_depth,
        },
    )?;
    let root_entry = root_entries
        .pop()
        .expect("one exact root declaration path yields one authenticated entry");
    let (oid, bytes) = into_git_file_parts(root_entry)?;
    Ok(GitWorkspaceDeclaration::root(
        "build.omg".to_owned(),
        oid,
        bytes,
    ))
}

fn insert_sorted_unique_str<'a>(seen: &mut Vec<&'a str>, value: &'a str) -> bool {
    let Some(&last) = seen.last() else {
        seen.push(value);
        return true;
    };
    match last.cmp(value) {
        std::cmp::Ordering::Less => {
            seen.push(value);
            true
        }
        std::cmp::Ordering::Equal => false,
        std::cmp::Ordering::Greater => {
            let last_index = seen.len() - 1;
            if last_index == 0 {
                seen.insert(0, value);
                return true;
            }
            match seen[0].cmp(value) {
                std::cmp::Ordering::Equal => false,
                std::cmp::Ordering::Greater => {
                    seen.insert(0, value);
                    true
                }
                std::cmp::Ordering::Less => {
                    if last_index <= 1 {
                        seen.insert(1, value);
                        return true;
                    }
                    match seen[1..last_index].binary_search(&value) {
                        Ok(_) => false,
                        Err(offset) => {
                            seen.insert(offset + 1, value);
                            true
                        }
                    }
                }
            }
        }
    }
}

pub(in crate::source_acquisition::git::resolution) fn open_members(
    inspection: &AuthenticatedGitTreeInspection,
    executor: &GitExecutor,
    repository: &VerifiedGitRepository,
    root_declaration: &GitWorkspaceDeclaration,
    member_paths: &[SourceRelativePath],
    limits: LocalSourceLimits,
    declaration_limits: GitWorkspaceDeclarationLimits,
) -> Result<Vec<GitWorkspaceDeclaration>, SourceResolveError> {
    validate_workspace_declaration_limits(limits, declaration_limits)?;
    let maximum_members = declaration_limits.maximum_members().min(limits.max_entries);
    let maximum_declaration_bytes = declaration_limits
        .maximum_declaration_bytes()
        .min(limits.max_bytes);
    let maximum_total_declaration_bytes = declaration_limits
        .maximum_total_declaration_bytes()
        .min(limits.max_bytes);
    if member_paths.len() > maximum_members {
        return Err(too_many_files(maximum_members));
    }

    let mut seen_unsorted: Option<Vec<&str>> = None;
    let mut previous_member: Option<&str> = None;
    let mut member_declaration_paths = Vec::with_capacity(member_paths.len());
    for (member_index, member_path) in member_paths.iter().enumerate() {
        let member_str = member_path.as_str();
        if let Some(seen) = &mut seen_unsorted {
            if !insert_sorted_unique_str(seen, member_str) {
                return Err(SourceResolveError::GitTreeInvalid {
                    path: member_str.as_bytes().to_vec(),
                    message: "workspace planner returned one member path more than once".to_owned(),
                });
            }
        } else if let Some(previous) = previous_member {
            match previous.cmp(member_str) {
                std::cmp::Ordering::Less => previous_member = Some(member_str),
                std::cmp::Ordering::Equal => {
                    return Err(SourceResolveError::GitTreeInvalid {
                        path: member_str.as_bytes().to_vec(),
                        message: "workspace planner returned one member path more than once"
                            .to_owned(),
                    });
                }
                std::cmp::Ordering::Greater => {
                    // Prior entries were strictly ascending, so extending directly
                    // seeds a strictly sorted flat table without re-sorting.
                    let mut seen = Vec::with_capacity(member_paths.len());
                    for prior in &member_paths[..member_index] {
                        seen.push(prior.as_str());
                    }
                    if !insert_sorted_unique_str(&mut seen, member_str) {
                        return Err(SourceResolveError::GitTreeInvalid {
                            path: member_str.as_bytes().to_vec(),
                            message: "workspace planner returned one member path more than once"
                                .to_owned(),
                        });
                    }
                    seen_unsorted = Some(seen);
                }
            }
        } else {
            previous_member = Some(member_str);
        }
        let mut declaration_path = String::with_capacity(member_str.len() + "/build.omg".len());
        declaration_path.push_str(member_str);
        declaration_path.push_str("/build.omg");
        member_declaration_paths.push(declaration_path);
    }

    let root_bytes = u64::try_from(root_declaration.bytes().len())
        .map_err(|_| too_many_bytes(maximum_total_declaration_bytes))?;
    let remaining_declaration_bytes = maximum_total_declaration_bytes
        .checked_sub(root_bytes)
        .ok_or(too_many_bytes(maximum_total_declaration_bytes))?;
    let member_entries = inspection.open_regular_files(
        executor,
        repository,
        &member_declaration_paths,
        LocalSourceLimits {
            max_entries: maximum_members,
            max_bytes: remaining_declaration_bytes,
            max_depth: limits.max_depth,
        },
    )?;
    let mut member_declarations = Vec::with_capacity(member_entries.len());
    for ((member_path, repository_path), entry) in member_paths
        .iter()
        .cloned()
        .zip(member_declaration_paths)
        .zip(member_entries)
    {
        if entry.size > maximum_declaration_bytes {
            return Err(too_many_bytes(maximum_declaration_bytes));
        }
        let (oid, bytes) = into_git_file_parts(entry)?;
        member_declarations.push(GitWorkspaceDeclaration::member(
            member_path,
            repository_path,
            oid,
            bytes,
        ));
    }

    Ok(member_declarations)
}

fn validate_workspace_declaration_limits(
    source_limits: LocalSourceLimits,
    declaration_limits: GitWorkspaceDeclarationLimits,
) -> Result<(), SourceResolveError> {
    if source_limits.max_entries == 0
        || source_limits.max_bytes == 0
        || declaration_limits.maximum_members() == 0
        || declaration_limits.maximum_declaration_bytes() == 0
        || declaration_limits.maximum_total_declaration_bytes()
            < declaration_limits.maximum_declaration_bytes()
    {
        return Err(SourceResolveError::GitExecutionBoundaryInvalid {
            message: "workspace declaration and source limits must be nonzero and coherent"
                .to_owned(),
        });
    }
    Ok(())
}

fn into_git_file_parts(entry: GitTreeEntry) -> Result<(String, Vec<u8>), SourceResolveError> {
    match entry.kind {
        GitTreeEntryKind::File { bytes, .. } => Ok((entry.oid, bytes.as_slice().to_vec())),
        _ => Err(SourceResolveError::GitTreeInvalid {
            path: entry.relative_bytes,
            message: "authenticated declaration is not a regular file".to_owned(),
        }),
    }
}
