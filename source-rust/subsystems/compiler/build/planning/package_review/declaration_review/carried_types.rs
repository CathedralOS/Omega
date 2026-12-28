// Binds carried nominal types to their supplier's unique checked Product source commitment on the reviewed target.
use super::super::declarations::unavailable;
use diagnostics::Diagnostic;
#[cfg(test)]
use review_evidence::record::{
    PackageReviewNominalIdentity, PackageReviewNominalOwner,
    PackageReviewSemanticDependencyExposure as Exposure,
};
use semantic_vocabulary::PackageKeyIdentity;
use source_provenance::PackageSourceConsumptionCommitment;
#[cfg(test)]
use std::cell::RefCell;

// @Cleanup: `suppliers`, `uses`, and `retain` are currently `#[cfg(test)]`-only while
// `CarriedTypes::new` still runs in production to enforce unique per-target supplier handoffs.
pub(in crate::planning::package_review) struct CarriedTypes {
    #[cfg(test)]
    suppliers: Vec<(PackageKeyIdentity, PackageSourceConsumptionCommitment)>, // Sorted by `PackageKeyIdentity` with unique keys.
    // Only the emitted review reads this inventory. Checking and name resolution
    // use the accepted source's own declaration scope.
    #[cfg(test)]
    uses: RefCell<
        Vec<(
            PackageReviewNominalIdentity,
            PackageSourceConsumptionCommitment,
            Exposure, // Monotonically promoted from PrivateImplementation to PublicInterface.
        )>,
    >,
}

impl CarriedTypes {
    pub(in crate::planning::package_review) fn new(
        inputs: &package_compilation::PackageCompilationInputs,
        target: target::TargetProfile,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut suppliers: Vec<(PackageKeyIdentity, PackageSourceConsumptionCommitment)> =
            Vec::new();
        for (scope, handoff) in inputs.dependency_build_handoff_instances() {
            if scope != package_compilation::build_declarations::DependencyPurpose::Product {
                continue;
            }
            if handoff.target() != target {
                return Err(unavailable(
                    "a unique checked supplier source occurrence on this target",
                ));
            }
            suppliers.push((handoff.package(), handoff.source_consumption_commitment()));
        }
        if suppliers.len() > 1 && !suppliers.is_sorted_by_key(|&(key, _)| key) {
            suppliers.sort_unstable_by_key(|&(key, _)| key);
        }
        if suppliers.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(unavailable(
                "a unique checked supplier source occurrence on this target",
            ));
        }
        Ok(Self {
            #[cfg(test)]
            suppliers,
            #[cfg(test)]
            uses: RefCell::default(),
        })
    }

    #[cfg(test)]
    pub(in crate::planning::package_review) fn retain(
        &self,
        dependency: PackageReviewNominalIdentity,
        exposure: Exposure,
    ) -> Result<(), Vec<Diagnostic>> {
        let PackageReviewNominalOwner::Package(owner) = dependency.owner() else {
            return Err(unavailable("the package owner of a carried type"));
        };
        let commitment = lookup_sorted_by_key(&self.suppliers, &owner, |&(key, _)| key)
            .map(|slot| self.suppliers[slot].1)
            .map_err(|_| {
                unavailable("the checked Product source commitment of a carried type's supplier")
            })?;
        let mut uses = self.uses.borrow_mut();
        match lookup_sorted_tail_first_by(&uses, |entry| entry.0.cmp(&dependency)) {
            Ok(slot) => {
                if exposure == Exposure::PublicInterface {
                    uses[slot].2 = exposure;
                }
            }
            Err(slot) if slot == uses.len() => uses.push((dependency, commitment, exposure)),
            Err(slot) => uses.insert(slot, (dependency, commitment, exposure)),
        }
        Ok(())
    }
}

/// Dense O(1) generation-stamped visited set for `(arena_index, generation)`
/// handles, avoiding O(N^2) sorted `Vec::insert` shifts over type occurrences.
#[cfg(test)]
struct ArenaHandleVisitedSet {
    generations: Vec<u64>, // Indexed by `arena_index`; 0 means unvisited, otherwise `generation + 1`.
}

#[cfg(test)]
impl ArenaHandleVisitedSet {
    fn new() -> Self {
        Self {
            generations: Vec::new(),
        }
    }

    /// Returns `true` if `(arena_index, generation)` was newly inserted.
    fn insert(&mut self, arena_index: u32, generation: u32) -> bool {
        let slot_index = arena_index as usize;
        // Offset by 1 so `generation == 0` is distinct from the unvisited sentinel `0`.
        let stamp = u64::from(generation) + 1;
        if slot_index >= self.generations.len() {
            self.generations.resize(slot_index + 1, 0);
        }
        if self.generations[slot_index] == stamp {
            return false;
        }
        self.generations[slot_index] = stamp;
        true
    }
}

#[cfg(test)]
fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match key(first).cmp(target) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match key(&slice[last_index]).cmp(target) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by_key(target, key) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}

#[cfg(test)]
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arena_handle_visited_set_deduplicates_by_index_and_generation() {
        let mut visited = ArenaHandleVisitedSet::new();
        assert!(visited.insert(0, 0));
        assert!(!visited.insert(0, 0));
        assert!(visited.insert(0, 1));
        assert!(!visited.insert(0, 1));
        assert!(visited.insert(17, u32::MAX));
        assert!(!visited.insert(17, u32::MAX));
    }

    #[test]
    fn carried_types_promotes_private_to_public_and_never_downgrades() {
        let package = PackageKeyIdentity::from_digest([5u8; 32]).unwrap();
        let other = PackageKeyIdentity::from_digest([9u8; 32]).unwrap();
        let commitment = PackageSourceConsumptionCommitment::from_retained_digest([3u8; 32]);
        let table = CarriedTypes {
            suppliers: vec![(package, commitment)],
            uses: RefCell::default(),
        };
        let nominal = PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(package),
            path: "mod::Widget".to_owned(),
        };
        table
            .retain(nominal.clone(), Exposure::PrivateImplementation)
            .unwrap();
        assert_eq!(table.uses.borrow()[0].2, Exposure::PrivateImplementation);
        table
            .retain(nominal.clone(), Exposure::PublicInterface)
            .unwrap();
        assert_eq!(table.uses.borrow()[0].2, Exposure::PublicInterface);
        table
            .retain(nominal.clone(), Exposure::PrivateImplementation)
            .unwrap();
        assert_eq!(table.uses.borrow()[0].2, Exposure::PublicInterface);

        let missing = PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(other),
            path: "mod::Missing".to_owned(),
        };
        assert!(
            table
                .retain(missing, Exposure::PrivateImplementation)
                .is_err()
        );
    }
}
