// Support module for `host::requests` that maintains immutable chained
// workspace member lists in opaque marker band `[1 << 59, 1 << 60)`.

use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use package_compilation::build_declarations::WorkspaceMemberPath;
use semantic_vocabulary::StructuralTypeId;
use std::sync::Mutex;
use terminal_interpreter::{TerminalEffectRejection, TerminalStructuralValue};

const FIRST_SNAPSHOT: u64 = 1 << 59; // Dedicated workspace snapshot band `[1 << 59, 1 << 60)`.

struct Member {
    marker: TerminalStructuralValue,
    prior: Option<usize>, // Strictly earlier slot in `WorkspaceCatalogs`, forming an acyclic persistent list.
    path: Vec<u8>,
    _storage: Option<EvaluationStorageLease>,
}

#[derive(Default)]
pub(super) struct WorkspaceCatalogs(Mutex<Vec<Member>>);

impl WorkspaceCatalogs {
    pub(super) fn extend(
        &self,
        prior: &TerminalStructuralValue,
        path: &[u8],
        type_id: StructuralTypeId,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        let mut members = self
            .0
            .lock()
            .map_err(|_| refuse("workspace catalog lock poisoned"))?;
        let prefix = Self::index(&members, prior);
        // Guest-constructed empty records sit below `FIRST_SNAPSHOT` and start a
        // fresh list (`prefix == None`); any unrecognized marker in the host
        // marker bands (`>= FIRST_SNAPSHOT`) came from another activation or
        // host adapter and must be rejected.
        if prefix.is_none() && prior.opaque_identity >= FIRST_SNAPSHOT {
            return Err(refuse("workspace prefix was not issued by this Build"));
        }
        let ordinal = u64::try_from(members.len())
            .ok()
            .filter(|member_id| *member_id < FIRST_SNAPSHOT)
            .ok_or_else(|| refuse("workspace member space exhausted"))?;
        let bytes =
            u64::try_from(path.len()).map_err(|_| refuse("workspace member path is too large"))?;
        let storage = account
            .map(|account| account.reserve_storage(1, bytes))
            .transpose()
            .map_err(|error| {
                TerminalEffectRejection::new(format!(
                    "workspace member snapshot storage: {error:?}"
                ))
            })?;
        let mut owned = Vec::new();
        owned
            .try_reserve_exact(path.len())
            .map_err(|_| refuse("cannot retain workspace member path"))?;
        owned.extend_from_slice(path);
        let marker = TerminalStructuralValue::minted(FIRST_SNAPSHOT + ordinal, type_id, Vec::new());
        members
            .try_reserve(1)
            .map_err(|_| refuse("cannot retain workspace member"))?;
        members.push(Member {
            marker: marker.clone(),
            prior: prefix,
            path: owned,
            _storage: storage,
        });
        Ok(marker)
    }

    fn index(members: &[Member], marker: &TerminalStructuralValue) -> Option<usize> {
        let index = usize::try_from(marker.opaque_identity.checked_sub(FIRST_SNAPSHOT)?).ok()?;
        members
            .get(index)
            .filter(|member| &member.marker == marker)
            .map(|_| index)
    }

    pub(super) fn paths(
        &self,
        marker: &TerminalStructuralValue,
    ) -> Result<Vec<WorkspaceMemberPath>, String> {
        let members = self
            .0
            .lock()
            .map_err(|_| "workspace catalog lock poisoned")?;
        let mut next = Some(
            Self::index(&members, marker)
                .ok_or("workspace catalog was not issued by this Build")?,
        );
        let mut selected = Vec::new();
        let mut unique: Vec<&str> = Vec::new();
        while let Some(index) = next {
            let member = &members[index];
            let text = std::str::from_utf8(&member.path)
                .map_err(|_| "workspace member path must be UTF-8")?;
            match lookup_sorted_tail_first(&unique, &text) {
                Ok(_) => return Err(format!("Build repeated workspace member `{text}`")),
                Err(slot) if slot == unique.len() => unique.push(text),
                Err(slot) => unique.insert(slot, text),
            }
            selected.push(WorkspaceMemberPath::parse(text).map_err(|error| error.to_string())?);
            next = member.prior;
        }
        selected.reverse();
        Ok(selected)
    }
}

fn lookup_sorted_tail_first<T: Ord>(slice: &[T], target: &T) -> Result<usize, usize> {
    let Some(last) = slice.last() else {
        return Err(0);
    };
    let last_index = slice.len() - 1;
    match last.cmp(target) {
        std::cmp::Ordering::Less => return Err(slice.len()),
        std::cmp::Ordering::Equal => return Ok(last_index),
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match slice[0].cmp(target) {
        std::cmp::Ordering::Greater => Err(0),
        std::cmp::Ordering::Equal => Ok(0),
        std::cmp::Ordering::Less => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search(target) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn workspace_extend_rejects_unrecognized_markers_across_all_host_bands() {
        let catalogs = WorkspaceCatalogs::default();
        let structural_type_id = StructuralTypeId::new(11).unwrap();
        let guest_empty = TerminalStructuralValue::minted(0, structural_type_id, Vec::new());
        let first = catalogs
            .extend(&guest_empty, b"member_a", structural_type_id, None)
            .unwrap();
        let second = catalogs
            .extend(&first, b"member_b", structural_type_id, None)
            .unwrap();
        let paths = catalogs.paths(&second).unwrap();
        assert_eq!(paths.len(), 2);

        for foreign_identity in [FIRST_SNAPSHOT + 99, 1 << 60, 1 << 61, 1 << 62, u64::MAX - 1] {
            let foreign =
                TerminalStructuralValue::minted(foreign_identity, structural_type_id, Vec::new());
            assert!(
                catalogs
                    .extend(&foreign, b"member_c", structural_type_id, None)
                    .is_err()
            );
        }
    }
}
