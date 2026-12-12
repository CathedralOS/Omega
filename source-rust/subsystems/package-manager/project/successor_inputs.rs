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

fn insert_unique_alias<'a>(
    seen: &mut Vec<AliasRef<'a>>,
    alias_ref: AliasRef<'a>,
    name: &str,
    settled: &[super::SettledSource],
) -> bool {
    let Some(&last) = seen.last() else {
        seen.push(alias_ref);
        return true;
    };
    let last_index = seen.len() - 1;
    match last.as_str(settled).cmp(name) {
        std::cmp::Ordering::Less => {
            seen.push(alias_ref);
            return true;
        }
        std::cmp::Ordering::Equal => return false,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 0 {
        seen.insert(0, alias_ref);
        return true;
    }
    match seen[0].as_str(settled).cmp(name) {
        std::cmp::Ordering::Greater => {
            seen.insert(0, alias_ref);
            return true;
        }
        std::cmp::Ordering::Equal => return false,
        std::cmp::Ordering::Less => {}
    }
    if last_index == 1 {
        seen.insert(1, alias_ref);
        return true;
    }
    match seen[1..last_index].binary_search_by(|existing| existing.as_str(settled).cmp(name)) {
        Ok(_) => false,
        Err(offset) => {
            seen.insert(offset + 1, alias_ref);
            true
        }
    }
}

/// Keep the acquisition made at this exact registration. Another Git selector
/// can resolve to the same settled package without naming the same request.
pub(super) struct PreparedInput {
    pub purpose: DependencyPurpose,
    pub ordinal: usize,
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
        let mut seen_aliases: [Vec<AliasRef<'_>>; 2] = [Vec::new(), Vec::new()];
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
            if !insert_unique_alias(
                &mut seen_aliases[purpose_slot],
                alias_ref,
                name,
                &services.host.settled,
            ) {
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
