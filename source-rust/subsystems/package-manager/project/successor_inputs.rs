//! Join one completed activation's ordinary dependency registrations to the next Build.
use super::services::SourceServices;
use super::{PreparedRequest, SourceHost};
use crate::PackageCommandError;
use crate::declarations::dependencies::read::{DependencyProjections, DependencyUse};
use crate::resolution::source::AcquiredBuildSource;
use package_compilation::build_declarations::{BuildRequest, DependencyPurpose};
use package_compilation::source_imports::SuppliedBuildLibrary;
use project_build::build_execution::ReturnedBuild;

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
            let prepared_request_index = prepared
                .binary_search_by_key(&(demand.purpose, demand.request_ordinal), |(key, _)| *key)
                .map_err(|_| {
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
        let mut seen_aliases: std::collections::HashSet<(DependencyPurpose, String)> =
            std::collections::HashSet::with_capacity(services.requests.len());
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
            let ordinal = &mut ordinals[usize::from(purpose.canonical_tag())];
            let index = services.dependency(returned.requests(), *purpose, *ordinal)?;
            *ordinal += 1;
            issued_count += 1;
            let settled = &services.host.settled[index];
            let name = alias.as_ref().map_or_else(
                || settled.declaration.package_name(),
                |alias| alias.as_str(),
            );
            let owned_name = name.to_owned();
            if let Some(binding) = issued.forwarded() {
                if !seen_aliases.insert((*purpose, owned_name)) {
                    return Err(format!(
                        "duplicate {} dependency alias `{name}` in staged Build",
                        purpose.name()
                    )
                    .into());
                }
                libraries.push(binding.library().attenuated(max_reach)?);
            } else if purpose.is_product() {
                if !seen_aliases.insert((*purpose, owned_name.clone())) {
                    return Err(format!(
                        "duplicate {} dependency alias `{name}` in staged Build",
                        purpose.name()
                    )
                    .into());
                }
                let input = services.host.library_input(
                    index,
                    DependencyPurpose::Build,
                    owned_name,
                    max_reach.clone(),
                )?;
                libraries.push(SuppliedBuildLibrary::new(source.clone(), input)?);
            } else if !seen_aliases.insert((*purpose, owned_name)) {
                return Err(format!(
                    "duplicate {} dependency alias `{name}` in staged Build",
                    purpose.name()
                )
                .into());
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
