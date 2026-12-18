// Support module for `physical`: retains validated original Terminal code and boundary-application coverage for private functions so the physical proof checker can rejoin linked bodies without exposing executable graphs to object or image producers.

use boundary_applications::TerminalBoundaryApplicationCoverage;
use function_identity::MachineFunctionIdentity;
use terminal_codec::{RetainedTerminalCode, TerminalExecutionView};
use terminal_psi::TerminalPsiIdentity;

#[derive(Clone)]
pub struct PrivatePhysicalOriginal {
    code: RetainedTerminalCode, // Original accepted Terminal code for this private body's namespace.
    coverage: TerminalBoundaryApplicationCoverage, // D29 coverage validated against `code.view().identity()`.
}

impl std::fmt::Debug for PrivatePhysicalOriginal {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        output
            .debug_struct("PrivatePhysicalOriginal")
            .field("identity", &self.code.view().custody_identity())
            .field("coverage", &self.coverage)
            .finish()
    }
}

impl PrivatePhysicalOriginal {
    /// Retaining an original grants no authority to its object. The independent
    /// checker still checks the linked body's identity, scope and physical spans.
    pub fn new(
        expected: TerminalPsiIdentity,
        code: RetainedTerminalCode,
        coverage: TerminalBoundaryApplicationCoverage,
    ) -> Result<Self, &'static str> {
        if expected != code.view().identity() {
            return Err("private physical original differs from its emitted namespace");
        }
        coverage.validate_for_terminal(expected)?;
        Ok(Self { code, coverage })
    }

    pub(crate) fn view(&self) -> TerminalExecutionView<'_> {
        self.code.view()
    }
    pub(crate) fn coverage(&self) -> &TerminalBoundaryApplicationCoverage {
        &self.coverage
    }
}

#[inline]
fn cmp_identity(
    left: MachineFunctionIdentity,
    right: MachineFunctionIdentity,
) -> std::cmp::Ordering {
    left.caller()
        .vocabulary_marker
        .get()
        .cmp(&right.caller().vocabulary_marker.get())
        .then_with(|| {
            left.caller()
                .program_fingerprint
                .as_bytes()
                .cmp(right.caller().program_fingerprint.as_bytes())
        })
        .then_with(|| {
            left.callback_thunk_placement_index()
                .cmp(&right.callback_thunk_placement_index())
        })
        .then_with(|| left.to_bytes().cmp(&right.to_bytes()))
}

fn sort_and_reject_duplicates<T>(
    mut entries: Vec<(MachineFunctionIdentity, T)>,
) -> Result<Vec<(MachineFunctionIdentity, T)>, &'static str> {
    if entries.len() > 1 {
        if !entries
            .windows(2)
            .all(|pair| cmp_identity(pair[0].0, pair[1].0).is_le())
        {
            entries.sort_unstable_by(|left, right| cmp_identity(left.0, right.0));
        }
        if entries.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err("physical verification repeats a private body original");
        }
    }
    Ok(entries)
}

fn find_sorted_entry<T>(
    entries: &[(MachineFunctionIdentity, T)],
    identity: MachineFunctionIdentity,
) -> Option<&T> {
    entries
        .binary_search_by(|(candidate, _)| cmp_identity(*candidate, identity))
        .ok()
        .map(|index| &entries[index].1)
}

// Small rosters (<= 8 on both sides) scan linearly to avoid allocation or extra
// work; larger sorted rosters use a two-pointer merge, falling back to binary
// search with a matched-slot bitvec when `private_functions` is unsorted.
fn roster_covers_sorted<T, F>(
    sorted_originals: &[(MachineFunctionIdentity, T)],
    private_functions: &[F],
    mut identity_of: impl FnMut(&F) -> MachineFunctionIdentity,
) -> bool {
    if sorted_originals.is_empty() {
        return true;
    }
    if private_functions.is_empty() {
        return false;
    }
    if sorted_originals.len() <= 8 && private_functions.len() <= 8 {
        return sorted_originals.iter().all(|(identity, _)| {
            private_functions
                .iter()
                .any(|body| identity_of(body) == *identity)
        });
    }
    let functions_sorted = private_functions
        .windows(2)
        .all(|pair| cmp_identity(identity_of(&pair[0]), identity_of(&pair[1])).is_le());
    if functions_sorted {
        let mut func_index = 0usize;
        for (identity, _) in sorted_originals {
            while func_index < private_functions.len()
                && cmp_identity(identity_of(&private_functions[func_index]), *identity).is_lt()
            {
                func_index += 1;
            }
            if func_index >= private_functions.len()
                || identity_of(&private_functions[func_index]) != *identity
            {
                return false;
            }
        }
        return true;
    }
    let mut matched = vec![false; sorted_originals.len()];
    let mut remaining = sorted_originals.len();
    for body in private_functions {
        let id = identity_of(body);
        if let Ok(slot) =
            sorted_originals.binary_search_by(|(candidate, _)| cmp_identity(*candidate, id))
            && !matched[slot]
        {
            matched[slot] = true;
            remaining -= 1;
            if remaining == 0 {
                return true;
            }
        }
    }
    false
}

/// Verification inputs are separate from the program consumed by object and
/// image construction. A missing original leaves the existing explicit proof
/// gap; duplicates, foreign namespaces and originals for absent bodies refuse.
#[derive(Debug, Clone, Default)]
pub struct NativePhysicalOriginals {
    private: Vec<(MachineFunctionIdentity, PrivatePhysicalOriginal)>, // Sorted by `cmp_identity` with no duplicate identities.
}

impl NativePhysicalOriginals {
    pub fn new(
        private: Vec<(MachineFunctionIdentity, PrivatePhysicalOriginal)>,
    ) -> Result<Self, &'static str> {
        Ok(Self {
            private: sort_and_reject_duplicates(private)?,
        })
    }

    pub(crate) fn private(
        &self,
        identity: MachineFunctionIdentity,
    ) -> Option<&PrivatePhysicalOriginal> {
        find_sorted_entry(&self.private, identity)
    }

    pub(crate) fn require_roster(
        &self,
        object: &image_emission::ObjectArtifact,
    ) -> Result<(), &'static str> {
        if !roster_covers_sorted(&self.private, object.private_functions(), |body| {
            body.identity
        }) {
            return Err("physical verification retains an original for an absent private body");
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_psi::{SemanticFingerprint, VocabularyMarker};

    fn make_id(seed: u8, placement: usize) -> MachineFunctionIdentity {
        let mut fp = [0u8; 32];
        fp[0] = seed;
        MachineFunctionIdentity::callback_thunk(
            TerminalPsiIdentity {
                vocabulary_marker: VocabularyMarker::CURRENT,
                program_fingerprint: SemanticFingerprint::from_bytes(fp),
            },
            placement,
        )
        .expect("non-zero fingerprint")
    }

    #[test]
    fn sorted_originals_dedup_lookup_and_roster_paths() {
        let ids: Vec<MachineFunctionIdentity> = (1..=12).map(|i| make_id(i as u8, i)).collect();
        let unsorted: Vec<(MachineFunctionIdentity, usize)> = ids
            .iter()
            .rev()
            .enumerate()
            .map(|(v, &id)| (id, v))
            .collect();
        let sorted = sort_and_reject_duplicates(unsorted).expect("distinct entries sort cleanly");
        for (idx, &id) in ids.iter().enumerate() {
            assert_eq!(find_sorted_entry(&sorted, id), Some(&(ids.len() - 1 - idx)));
        }
        assert_eq!(find_sorted_entry(&sorted, make_id(99, 1)), None);

        let dup = vec![(ids[2], 1usize), (ids[0], 2usize), (ids[2], 3usize)];
        assert!(sort_and_reject_duplicates(dup).is_err());

        // Sorted roster merge and unsorted roster fallback both accept full rosters
        // and reject when any original is absent.
        assert!(roster_covers_sorted(&sorted, &ids, |&id| id));
        let reversed: Vec<_> = ids.iter().copied().rev().collect();
        assert!(roster_covers_sorted(&sorted, &reversed, |&id| id));
        assert!(!roster_covers_sorted(&sorted, &ids[..11], |&id| id));
        assert!(!roster_covers_sorted(&sorted, &reversed[1..], |&id| id));
    }
}
