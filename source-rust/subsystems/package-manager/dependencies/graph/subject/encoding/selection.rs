// We frame the target profile, root and dependency selections, authored
// projections, and catalog dependencies into canonical binary bytes.

use super::super::SOURCE_CLOSURE_SUBJECT_MAGIC;
use super::super::usage::Budget;
use super::super::{
    CanonicalDependencySourceRequest, CanonicalDependencySourceSelection,
    CanonicalRootSourceRequest, CanonicalRootSourceSelection, CanonicalSourceClosureSubjectError,
    CanonicalSourceClosureSubjectLimits, SOURCE_CLOSURE_SUBJECT_ENCODING_VERSION,
};
use super::framing::Encoder;
use super::source::{
    encode_package_key, encode_resolution, encode_source_identity, encode_source_lineage,
};
use crate::declarations::AliasName;
use crate::declarations::dependencies::read::{
    DependencyProjections, PackageSelection, ProjectedDependencies,
};
use crate::resolution::graph::ResolvedSourceIdentity;
use crate::resolution::source::PackageSourceNavigation;
use target::TargetProfile;

pub(in super::super) fn encode_subject(
    target_profile: TargetProfile,
    root: &CanonicalRootSourceSelection,
    packages: &[ResolvedSourceIdentity],
    package_navigations: &[PackageSourceNavigation],
    package_dependency_projections: &[DependencyProjections],
    dependency_requests: &[CanonicalDependencySourceSelection],
    catalog_dependencies: &[super::super::CanonicalCatalogDependency],
    limits: CanonicalSourceClosureSubjectLimits,
    budget: &mut Budget,
) -> Result<Vec<u8>, CanonicalSourceClosureSubjectError> {
    let mut encoder = Encoder::new(budget, limits.maximum_record_bytes);
    encode_subject_to(
        &mut encoder,
        target_profile,
        root,
        packages,
        package_navigations,
        package_dependency_projections,
        dependency_requests,
        catalog_dependencies,
        limits,
    )?;
    encoder.check()?;
    Ok(encoder.finish())
}

pub(in super::super) fn validate_subject_encoding(
    target_profile: TargetProfile,
    root: &CanonicalRootSourceSelection,
    packages: &[ResolvedSourceIdentity],
    package_navigations: &[PackageSourceNavigation],
    package_dependency_projections: &[DependencyProjections],
    dependency_requests: &[CanonicalDependencySourceSelection],
    catalog_dependencies: &[super::super::CanonicalCatalogDependency],
    limits: CanonicalSourceClosureSubjectLimits,
    budget: &mut Budget,
) -> Result<(), CanonicalSourceClosureSubjectError> {
    let mut encoder = Encoder::counting(budget, limits.maximum_record_bytes);
    encode_subject_to(
        &mut encoder,
        target_profile,
        root,
        packages,
        package_navigations,
        package_dependency_projections,
        dependency_requests,
        catalog_dependencies,
        limits,
    )?;
    encoder.check()
}

fn encode_subject_to(
    encoder: &mut Encoder,
    target_profile: TargetProfile,
    root: &CanonicalRootSourceSelection,
    packages: &[ResolvedSourceIdentity],
    package_navigations: &[PackageSourceNavigation],
    package_dependency_projections: &[DependencyProjections],
    dependency_requests: &[CanonicalDependencySourceSelection],
    catalog_dependencies: &[super::super::CanonicalCatalogDependency],
    limits: CanonicalSourceClosureSubjectLimits,
) -> Result<(), CanonicalSourceClosureSubjectError> {
    encoder.fixed(SOURCE_CLOSURE_SUBJECT_MAGIC);
    encoder.u16(SOURCE_CLOSURE_SUBJECT_ENCODING_VERSION);
    encoder.bytes_bounded(
        target_profile.identity().as_str().as_bytes(),
        limits.maximum_identity_bytes,
    )?;
    encode_root_selection(encoder, root, limits)?;
    encoder.count(packages.len())?;
    for ((source, navigation), projection) in packages
        .iter()
        .zip(package_navigations)
        .zip(package_dependency_projections)
    {
        encode_source_identity(encoder, source, limits.maximum_identity_bytes)?;
        encode_package_navigation(encoder, navigation, limits.maximum_request_bytes)?;
        encode_dependency_projection(encoder, projection, limits)?;
    }
    encoder.count(dependency_requests.len())?;
    for request in dependency_requests {
        encode_dependency_selection(encoder, request, limits)?;
    }

    encoder.count(catalog_dependencies.len())?;
    for dependency in catalog_dependencies {
        match &dependency.observer {
            super::super::CatalogObserver::Member { source, navigation } => {
                encoder.byte(0);
                encode_source_identity(encoder, source, limits.maximum_identity_bytes)?;
                encode_package_navigation(encoder, navigation, limits.maximum_request_bytes)?;
            }
            super::super::CatalogObserver::Workspace {
                lineage,
                resolution,
            } => {
                encoder.byte(1);
                encode_source_lineage(encoder, lineage, limits.maximum_identity_bytes)?;
                encode_resolution(encoder, resolution)?;
            }
        }
        if let Some(stage) = &dependency.preparation {
            encoder.byte(1);
            encoder.count(stage.ordinal)?;
            encoder.bytes_bounded(
                stage.successor.as_str().as_bytes(),
                limits.maximum_request_bytes,
            )?;
        } else {
            encoder.byte(0);
        }
        encoder.count(dependency.ordinal)?;
        encoder.byte(dependency.purpose.canonical_tag());
        encode_dependency_request(encoder, &dependency.request, limits)?;
        encode_reach(encoder, &dependency.max_reach, limits)?;
        encoder.bytes_bounded(
            dependency.provider.canonical_bytes(),
            limits.maximum_record_bytes,
        )?;
    }

    encoder.check()
}

fn encode_dependency_projection(
    encoder: &mut Encoder,
    dependencies: &DependencyProjections,
    limits: CanonicalSourceClosureSubjectLimits,
) -> Result<(), CanonicalSourceClosureSubjectError> {
    encode_dependency_scope(encoder, dependencies.product(), limits)?;
    encode_dependency_scope(encoder, dependencies.build(), limits)
}

fn encode_dependency_scope(
    encoder: &mut Encoder,
    dependencies: &ProjectedDependencies,
    limits: CanonicalSourceClosureSubjectLimits,
) -> Result<(), CanonicalSourceClosureSubjectError> {
    encoder.count(dependencies.authored_dependencies().len())?;
    for request in dependencies.authored_dependencies() {
        encode_dependency_request(encoder, &request.source, limits)?;
        encode_reach(encoder, &request.max_reach, limits)?;
    }
    Ok(())
}

fn encode_root_selection(
    encoder: &mut Encoder,
    root: &CanonicalRootSourceSelection,
    limits: CanonicalSourceClosureSubjectLimits,
) -> Result<(), CanonicalSourceClosureSubjectError> {
    match &root.request {
        CanonicalRootSourceRequest::Bundled { name } => {
            encoder.byte(3);
            encoder.bytes_bounded(name.as_str().as_bytes(), limits.maximum_identity_bytes)?;
        }
        CanonicalRootSourceRequest::Git {
            requested_locator,
            requested_revision,
            selection,
        } => {
            encoder.byte(0);
            encoder.bytes_bounded(requested_locator.as_bytes(), limits.maximum_request_bytes)?;
            encoder.bytes_bounded(requested_revision.as_bytes(), limits.maximum_request_bytes)?;
            encode_package_selection(encoder, selection, limits.maximum_identity_bytes)?;
        }
        CanonicalRootSourceRequest::WorkspaceMember {
            workspace_root_source,
            member_path,
            requested_workspace_root,
        } => {
            encoder.byte(1);
            encode_source_lineage(
                encoder,
                workspace_root_source,
                limits.maximum_identity_bytes,
            )?;
            encoder.bytes_bounded(
                member_path.as_str().as_bytes(),
                limits.maximum_request_bytes,
            )?;
            encoder.bytes_bounded(requested_workspace_root, limits.maximum_request_bytes)?;
        }
        CanonicalRootSourceRequest::ExternalLocal {
            requested_root,
            source_context,
        } => {
            encoder.byte(2);
            encoder.bytes_bounded(requested_root, limits.maximum_request_bytes)?;
            encoder.fixed(source_context.digest());
        }
    }
    encoder.byte(root.role.canonical_tag());
    encode_source_identity(encoder, &root.selected, limits.maximum_identity_bytes)
}

fn encode_dependency_selection(
    encoder: &mut Encoder,
    selection: &CanonicalDependencySourceSelection,
    limits: CanonicalSourceClosureSubjectLimits,
) -> Result<(), CanonicalSourceClosureSubjectError> {
    encode_package_key(encoder, &selection.requester, limits.maximum_identity_bytes)?;
    encoder.byte(selection.purpose.canonical_tag());
    encoder.u32(u32::try_from(selection.dependency_index).map_err(|_| {
        CanonicalSourceClosureSubjectError::new("dependency ordinal exceeds canonical range")
    })?);
    encode_dependency_request(encoder, &selection.request, limits)?;
    encoder.bytes_bounded(
        selection.alias.as_str().as_bytes(),
        limits.maximum_identity_bytes,
    )?;
    encode_source_identity(encoder, &selection.selected, limits.maximum_identity_bytes)
}

pub(super) fn encode_dependency_request(
    encoder: &mut Encoder,
    request: &CanonicalDependencySourceRequest,
    limits: CanonicalSourceClosureSubjectLimits,
) -> Result<(), CanonicalSourceClosureSubjectError> {
    match request {
        CanonicalDependencySourceRequest::Bundled {
            explicit_alias,
            name,
        } => {
            encoder.byte(2);
            encode_optional_alias(
                encoder,
                explicit_alias.as_ref(),
                limits.maximum_identity_bytes,
            )?;
            encoder.bytes_bounded(name.as_str().as_bytes(), limits.maximum_identity_bytes)?;
        }
        CanonicalDependencySourceRequest::Path {
            explicit_alias,
            location,
        } => {
            encoder.byte(0);
            encode_optional_alias(
                encoder,
                explicit_alias.as_ref(),
                limits.maximum_identity_bytes,
            )?;
            encoder.bytes_bounded(location.as_bytes(), limits.maximum_request_bytes)?;
        }
        CanonicalDependencySourceRequest::Git {
            explicit_alias,
            repository,
            revision,
            selection,
        } => {
            encoder.byte(1);
            encode_optional_alias(
                encoder,
                explicit_alias.as_ref(),
                limits.maximum_identity_bytes,
            )?;
            encoder.bytes_bounded(repository.as_bytes(), limits.maximum_request_bytes)?;
            encoder.bytes_bounded(revision.as_bytes(), limits.maximum_request_bytes)?;
            encode_package_selection(encoder, selection, limits.maximum_identity_bytes)?;
        }
    }
    Ok(())
}

fn encode_package_selection(
    encoder: &mut Encoder,
    selection: &PackageSelection,
    maximum_identity_bytes: usize,
) -> Result<(), CanonicalSourceClosureSubjectError> {
    match selection {
        PackageSelection::Root => encoder.byte(0),
        PackageSelection::Named(package) => {
            encoder.byte(1);
            encoder.bytes_bounded(package.as_str().as_bytes(), maximum_identity_bytes)?;
        }
    }
    Ok(())
}

fn encode_package_navigation(
    encoder: &mut Encoder,
    navigation: &PackageSourceNavigation,
    maximum_request_bytes: usize,
) -> Result<(), CanonicalSourceClosureSubjectError> {
    match navigation {
        PackageSourceNavigation::Root => encoder.byte(0),
        PackageSourceNavigation::Member(path) => {
            encoder.byte(1);
            encoder.bytes_bounded(path.as_str().as_bytes(), maximum_request_bytes)?;
        }
    }
    Ok(())
}

fn encode_optional_alias(
    encoder: &mut Encoder,
    alias: Option<&AliasName>,
    maximum_identity_bytes: usize,
) -> Result<(), CanonicalSourceClosureSubjectError> {
    match alias {
        None => encoder.byte(0),
        Some(alias) => {
            encoder.byte(1);
            encoder.bytes_bounded(alias.as_str().as_bytes(), maximum_identity_bytes)?;
        }
    }
    Ok(())
}

fn encode_reach(
    encoder: &mut Encoder,
    reach: &semantic_vocabulary::dependency_reach::DependencyReach,
    limits: CanonicalSourceClosureSubjectLimits,
) -> Result<(), CanonicalSourceClosureSubjectError> {
    encoder.count(reach.services().count() + reach.deferred_service_paths().len())?;
    for service in reach.services() {
        encoder.bytes_bounded(service.as_bytes(), limits.maximum_identity_bytes)?;
    }
    for path in reach.deferred_service_paths() {
        // This framed tag is disjoint from every UTF-8 application identity.
        encoder.bytes_bounded(&[0xff], limits.maximum_identity_bytes)?;
        encoder.bytes_bounded(path.as_bytes(), limits.maximum_identity_bytes)?;
    }
    Ok(())
}
