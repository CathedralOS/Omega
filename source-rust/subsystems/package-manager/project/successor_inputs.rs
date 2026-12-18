// Joins one completed Build activation's ordinary dependency registrations into supplied libraries and catalog inputs for its successor Build.
//! Join one completed activation's ordinary dependency registrations to the next Build.
use super::services::SourceServices;
use super::{PreparedRequest, SourceHost};
use crate::PackageCommandError;
use crate::declarations::dependencies::read::{DependencyProjections, DependencyUse};
use crate::resolution::source::AcquiredBuildSource;
use package_compilation::build_declarations::{BuildRequest, DependencyPurpose};
use package_compilation::source_imports::SuppliedBuildLibrary;
use project_build::build_execution::ReturnedBuild;

/// Compact handle to a dependency alias that avoids allocating a `String` for
/// duplicate-alias detection across `SourceHost::settled` appends.
#[derive(Clone, Copy)]
enum AliasRef<'a> {
    Explicit(&'a str),
    Settled(usize),
}

impl<'a> AliasRef<'a> {
    #[inline]
    fn as_str<'b>(self, settled: &'b [super::SettledSource]) -> &'b str
    where
        'a: 'b,
    {
        match self {
            Self::Explicit(name) => name,
            Self::Settled(index) => settled[index].declaration.package_name(),
        }
    }
}

fn lookup_prepared_request(
    prepared: &[((DependencyPurpose, usize), PreparedRequest)],
    key: (DependencyPurpose, usize),
) -> Option<usize> {
    let first = prepared.first()?;
    match first.0.cmp(&key) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = prepared.len() - 1;
    if last_index == 0 {
        return None;
    }
    match prepared[last_index].0.cmp(&key) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return None;
    }
    prepared[1..last_index]
        .binary_search_by_key(&key, |(entry, _)| *entry)
        .ok()
        .map(|offset| offset + 1)
}

const UNIQUE_ALIAS_INLINE_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

struct UniqueAliasSet<'a> {
    entries: Vec<(u64, AliasRef<'a>)>, // Cached FNV-1a/mix hash alongside each alias handle; scanned linearly up to `UNIQUE_ALIAS_INLINE_LIMIT`.
    slots: Option<Box<[u32]>>, // Open-addressed index table (75% load factor, sentinel `EMPTY_SLOT`) once past inline limit.
}

impl<'a> UniqueAliasSet<'a> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            slots: None,
        }
    }

    fn insert(
        &mut self,
        alias_ref: AliasRef<'a>,
        name: &str,
        settled: &[super::SettledSource],
    ) -> bool {
        let name_hash = hash_alias_name(name);
        if self.slots.is_none() {
            if self.entries.iter().any(|&(entry_hash, existing)| {
                entry_hash == name_hash && existing.as_str(settled) == name
            }) {
                return false;
            }
            if self.entries.len() < UNIQUE_ALIAS_INLINE_LIMIT {
                self.entries.push((name_hash, alias_ref));
                return true;
            }
            self.rebuild_slots(64);
        } else if (self.entries.len() + 1) * 4
            >= self.slots.as_ref().map_or(0, |table| table.len()) * 3
        {
            let next_capacity = self.slots.as_ref().map_or(64, |table| table.len() * 2);
            self.rebuild_slots(next_capacity);
        }

        let slots = self
            .slots
            .as_mut()
            .expect("open-addressed alias table initialized");
        let slot_mask = slots.len() - 1;
        let mut slot_position = (name_hash as usize) & slot_mask;
        loop {
            let entry_slot = slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                let entry_index = self.entries.len();
                let next_slot =
                    u32::try_from(entry_index).expect("unique alias set exceeded u32 index limit");
                assert!(
                    next_slot != EMPTY_SLOT,
                    "unique alias set exceeded u32 index limit"
                );
                self.entries.push((name_hash, alias_ref));
                slots[slot_position] = next_slot;
                return true;
            }
            let (existing_hash, existing_ref) = self.entries[entry_slot as usize];
            if existing_hash == name_hash && existing_ref.as_str(settled) == name {
                return false;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut slots = vec![EMPTY_SLOT; slot_capacity].into_boxed_slice();
        let slot_mask = slot_capacity - 1;
        for (entry_index, &(entry_hash, _)) in self.entries.iter().enumerate() {
            let entry_slot =
                u32::try_from(entry_index).expect("unique alias set exceeded u32 index limit");
            assert!(
                entry_slot != EMPTY_SLOT,
                "unique alias set exceeded u32 index limit"
            );
            let mut slot_position = (entry_hash as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = entry_slot;
        }
        self.slots = Some(slots);
    }
}

#[inline]
fn hash_alias_name(name: &str) -> u64 {
    let mut state = 0xcbf29ce484222325u64;
    for &byte in name.as_bytes() {
        state ^= u64::from(byte);
        state = state.wrapping_mul(0x100000001b3);
    }
    state ^= state >> 33;
    state = state.wrapping_mul(0xff51afd7ed558ccd);
    state ^= state >> 33;
    state
}

/// Keep the acquisition made at this exact registration. Another Git selector
/// can resolve to the same settled package without naming the same request.
pub(super) struct PreparedInput {
    pub purpose: DependencyPurpose,
    pub ordinal: usize, // Purpose-local registration ordinal matching `ExecutedBuild::requests`.
    pub request: DependencyUse,
    pub prepared: super::PreparedRequest,
}

impl SourceHost<'_, '_> {
    pub(super) fn successor_inputs(
        &mut self,
        acquired: &AcquiredBuildSource,
        returned: &ReturnedBuild,
        mut prepared: Vec<((DependencyPurpose, usize), PreparedRequest)>,
    ) -> Result<(Vec<SuppliedBuildLibrary>, Vec<PreparedInput>), PackageCommandError> {
        returned.require_source_acquisition(acquired.source_capture())?;
        // A suspended query may have already seen some of these occurrences. A demand
        // must agree with exactly that preparation, even when another alias names the same source.
        for demand in returned.demanded_sources() {
            let prepared_request_index =
                lookup_prepared_request(&prepared, (demand.purpose, demand.request_ordinal))
                    .ok_or_else(|| {
                        "the staged Build demanded a dependency that was never prepared".to_owned()
                    })?;
            let request = &prepared[prepared_request_index].1;
            if self.settled[request.settled].declaration.identity() != demand.package {
                return Err("the staged Build demanded another dependency instance"
                    .to_owned()
                    .into());
            }
        }
        let mut services = SourceServices {
            host: self,
            acquired,
            requests: &mut prepared,
        };
        let mut libraries = Vec::new();
        let mut ordinals = [0usize; 2];
        let mut seen_aliases: [UniqueAliasSet<'_>; 2] =
            [UniqueAliasSet::new(), UniqueAliasSet::new()];
        let mut issued_count = 0;
        for issued in returned.requests() {
            let BuildRequest::Dependency {
                purpose,
                max_reach,
                alias,
                source,
            } = issued.request()
            else {
                continue;
            };
            let purpose_slot = usize::from(purpose.canonical_tag());
            let ordinal = &mut ordinals[purpose_slot];
            let index = services.dependency(returned.requests(), *purpose, *ordinal)?;
            *ordinal += 1;
            issued_count += 1;
            let alias_ref = match alias.as_ref() {
                Some(alias) => AliasRef::Explicit(alias.as_str()),
                None => AliasRef::Settled(index),
            };
            let name = alias_ref.as_str(&services.host.settled);
            if !seen_aliases[purpose_slot].insert(alias_ref, name, &services.host.settled) {
                return Err(format!(
                    "duplicate {} dependency alias `{name}` in staged Build",
                    purpose.name()
                )
                .into());
            }
            if let Some(binding) = issued.forwarded() {
                libraries.push(binding.library().attenuated(max_reach)?);
            } else if purpose.is_product() {
                let owned_name = name.to_owned();
                let input = services.host.library_input(
                    index,
                    DependencyPurpose::Build,
                    owned_name,
                    max_reach.clone(),
                )?;
                libraries.push(SuppliedBuildLibrary::new(source.clone(), input)?);
            }
        }
        if issued_count != prepared.len() {
            return Err(
                "a prepared dependency has no registration in the completed Build"
                    .to_owned()
                    .into(),
            );
        }
        let issued = DependencyProjections::from_executed_requests(
            returned
                .requests()
                .iter()
                .map(|registration| registration.request()),
        )?;
        let mut inputs = Vec::with_capacity(prepared.len());
        for ((purpose, ordinal), prepared) in prepared {
            if purpose.is_product()
                || returned.demanded_sources().iter().any(|registered| {
                    registered.purpose == purpose && registered.request_ordinal == ordinal
                })
            {
                let request = issued
                    .requests(purpose)
                    .get(ordinal)
                    .ok_or("the preparing Build lost an issued catalog registration".to_owned())?;
                inputs.push(PreparedInput {
                    purpose,
                    ordinal,
                    request: request.clone(),
                    prepared,
                });
            }
        }
        Ok((libraries, inputs))
    }
}

#[cfg(test)]
mod tests {
    use super::{AliasRef, UniqueAliasSet};

    #[test]
    fn unique_alias_set_rehashes_and_rejects_duplicates() {
        let names: Vec<String> = (0..64)
            .map(|alias_index| format!("dep_{alias_index:03}"))
            .collect();
        let mut seen_aliases = UniqueAliasSet::new();
        for name in names.iter().rev() {
            assert!(seen_aliases.insert(AliasRef::Explicit(name.as_str()), name.as_str(), &[]));
        }
        assert!(seen_aliases.slots.is_some());
        for duplicate_index in [0, 15, 16, 31, 48, 63] {
            let duplicate_name = names[duplicate_index].as_str();
            assert!(!seen_aliases.insert(AliasRef::Explicit(duplicate_name), duplicate_name, &[]));
        }
    }
}
