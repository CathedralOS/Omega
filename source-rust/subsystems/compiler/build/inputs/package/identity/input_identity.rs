// Computes domain-separated identity digests for `PackageBuildHandoff` and
// `PackageCompilationInputs` retained in staged Build receipts.

use crate::digest_encoder::DomainDigestEncoder;
use crate::{
    AcceptedSemanticBinding, IndependentComponentDescription, PackageBuildHandoff,
    PackageCompilationInputs, PackageDependencyClosure,
};
use build_consent::filesystem_authority::CanonicalFilesystemMetadataIndex;

// @Volatile: Previously issued Build receipts bind this exact domain tag and
// field layout; changing either invalidates stored receipts.
const INPUTS_DIGEST_DOMAIN: &[u8] = b"OMEGA-COMPILED-REVIEW-CACHE-INPUTS\x08";

impl PackageBuildHandoff {
    pub fn identity_digest(&self) -> [u8; 32] {
        // @Volatile: Domain tag bound by persisted dependency handoff receipts.
        let mut digest = DomainDigestEncoder::new(b"omega-package-build-products-v6\0");
        hash_generated_bundle(&mut digest, self);
        digest.finish()
    }
}

impl PackageCompilationInputs {
    pub fn identity_digest(&self) -> [u8; 32] {
        let mut digest = DomainDigestEncoder::new(INPUTS_DIGEST_DOMAIN);
        digest.raw(&self.root().digest());
        digest.byte(self.root_role().canonical_tag());
        for &(identity, ref record) in &self.source.packages {
            digest.raw(&identity.digest());
            record.build_entries.hash_into(&mut digest);
            digest.bytes(record.canonical_name.as_bytes());
            match record.resolution {
                Some(resolution) => {
                    digest.byte(1);
                    digest.raw(&resolution);
                }
                None => digest.byte(0),
            }
            match record.canonical_source_metadata.as_ref() {
                Some(index) => {
                    digest.byte(1);
                    hash_metadata_index(&mut digest, index);
                }
                None => digest.byte(0),
            }
        }
        for purpose in crate::build_declarations::DependencyPurpose::ALL {
            digest.byte(purpose.canonical_tag());
            let edge_count: usize = self
                .source
                .packages
                .iter()
                .map(|(_, record)| record.edges(purpose).len())
                .sum();
            digest.u64(edge_count as u64);
            for &(requester, ref record) in &self.source.packages {
                for (alias, edge) in record.edges(purpose) {
                    hash_edge_parts(
                        &mut digest,
                        requester,
                        alias,
                        edge.target,
                        purpose,
                        &edge.max_reach,
                    );
                }
            }
        }
        digest.byte(self.compilation_purpose().canonical_tag());
        for bundle in self.dependency_build_handoffs() {
            hash_generated_bundle(&mut digest, bundle);
        }
        for binding in self.accepted_semantic_bindings() {
            hash_accepted_binding(&mut digest, binding);
        }
        for description in self.independent_component_descriptions() {
            hash_component_description(&mut digest, description);
        }
        digest.finish()
    }

    pub fn structural_content_digest(&self) -> [u8; 32] {
        const STRUCTURAL_INPUTS_DOMAIN: &[u8] = b"omega-structural-compilation-inputs-v1\0";
        let source_digest = self.source.retained_source_digest.get_or_init(|| {
            let mut digest = DomainDigestEncoder::new(STRUCTURAL_INPUTS_DOMAIN);
            self.source.filesystem.hash_structural(&mut digest);
            digest.raw(&self.source.root.digest());
            digest.byte(self.source.root_role.canonical_tag());
            digest.u64(self.source.packages.len() as u64);
            for &(identity, ref record) in &self.source.packages {
                digest.raw(&identity.digest());
                record.build_entries.hash_into(&mut digest);
                match record.resolution {
                    Some(resolution) => {
                        digest.byte(1);
                        digest.raw(&resolution);
                    }
                    None => digest.byte(0),
                }
                digest.bytes(record.source_root.as_os_str().as_encoded_bytes());
                match record.local_lineage.as_ref() {
                    Some(lineage) => {
                        digest.byte(1);
                        digest.raw(lineage.source_context().digest());
                        digest.bytes(
                            lineage
                                .canonical_absolute_path()
                                .as_os_str()
                                .as_encoded_bytes(),
                        );
                    }
                    None => digest.byte(0),
                }
                match record.preparing_source.as_ref() {
                    Some(preparing) => {
                        digest.byte(1);
                        digest.bytes(preparing.requested_root().as_os_str().as_encoded_bytes());
                        let normalized = preparing.normalized();
                        digest.bytes(normalized.root.as_os_str().as_encoded_bytes());
                        digest.u64(normalized.file_count as u64);
                        digest.u64(normalized.byte_count);
                        digest.bytes(normalized.content_identity.as_bytes());
                        digest.raw(&preparing.tree().tree_digest());
                        digest.raw(preparing.selection_identity());
                    }
                    None => digest.byte(0),
                }
                digest.bytes(record.canonical_name.as_bytes());
                match record.canonical_source_metadata.as_ref() {
                    Some(index) => {
                        digest.byte(1);
                        hash_metadata_index(&mut digest, index);
                    }
                    None => digest.byte(0),
                }
                match record.captured_source.as_ref() {
                    Some(tree) => {
                        digest.byte(1);
                        digest.raw(&tree.tree_digest());
                    }
                    None => digest.byte(0),
                }
                match record.captured_build_source.as_ref() {
                    Some(captured_build) => {
                        digest.byte(1);
                        captured_build.hash_structural(&mut digest);
                    }
                    None => digest.byte(0),
                }
                for purpose in crate::build_declarations::DependencyPurpose::ALL {
                    digest.byte(purpose.canonical_tag());
                    let edges = record.edges(purpose);
                    digest.u64(edges.len() as u64);
                    for (alias, edge) in edges {
                        hash_edge_parts(
                            &mut digest,
                            identity,
                            alias,
                            edge.target,
                            purpose,
                            &edge.max_reach,
                        );
                    }
                }
            }
            digest.u64(self.source.dependency_acquisitions.len() as u64);
            for acquisition in &self.source.dependency_acquisitions {
                digest.u64(acquisition.request_ordinal as u64);
                hash_build_request(&mut digest, &acquisition.request);
                digest.raw(&acquisition.package.digest());
            }
            digest.finish()
        });
        let mut digest = DomainDigestEncoder::new(STRUCTURAL_INPUTS_DOMAIN);
        digest.byte(1);
        digest.raw(source_digest);
        digest.byte(self.target.purpose.canonical_tag());
        digest.u64(self.target.dependency_build_handoffs.len() as u64);
        for ((package, purpose), bundle) in &self.target.dependency_build_handoffs {
            digest.raw(&package.digest());
            digest.byte(purpose.canonical_tag());
            hash_generated_bundle(&mut digest, bundle);
        }
        digest.u64(self.target.accepted_semantic_bindings.len() as u64);
        for (role, binding) in &self.target.accepted_semantic_bindings {
            digest.byte(role.canonical_tag());
            hash_accepted_binding(&mut digest, binding);
        }
        digest.u64(self.target.independent_component_descriptions.len() as u64);
        for (package, description) in &self.target.independent_component_descriptions {
            digest.raw(&package.digest());
            hash_component_description(&mut digest, description);
        }
        digest.finish()
    }
}

fn hash_build_request(
    digest: &mut DomainDigestEncoder,
    request: &crate::build_declarations::BuildRequest,
) {
    match request {
        crate::build_declarations::BuildRequest::ArtifactOnly => digest.byte(0),
        crate::build_declarations::BuildRequest::Dependency {
            purpose,
            max_reach,
            alias,
            source,
        } => {
            digest.byte(1);
            digest.byte(purpose.canonical_tag());
            digest.u64(
                (max_reach.services().count() + max_reach.deferred_service_paths().len()) as u64,
            );
            for service in max_reach.services() {
                digest.bytes(service.as_bytes());
            }
            for path in max_reach.deferred_service_paths() {
                digest.bytes(&[0xff]);
                digest.bytes(path.as_bytes());
            }
            digest.optional_string(alias.as_ref().map(|name| name.as_str()));
            match source {
                crate::build_declarations::BuildDependencySource::Path(path) => {
                    digest.byte(0);
                    digest.bytes(path.as_bytes());
                }
                crate::build_declarations::BuildDependencySource::Bundled(name) => {
                    digest.byte(1);
                    digest.bytes(name.as_str().as_bytes());
                }
                crate::build_declarations::BuildDependencySource::Git {
                    repository,
                    revision,
                    package,
                } => {
                    digest.byte(2);
                    digest.bytes(repository.as_bytes());
                    digest.bytes(revision.as_bytes());
                    digest.optional_string(package.as_ref().map(|name| name.as_str()));
                }
            }
        }
    }
}

fn hash_metadata_index(digest: &mut DomainDigestEncoder, index: &CanonicalFilesystemMetadataIndex) {
    digest.u32(index.policy_version());
    digest.raw(index.source_content_commitment());
    digest.u64(index.rows().len() as u64);
    for row in index.rows() {
        digest.bytes(row.relative_path());
        match row.kind() {
            build_consent::filesystem_authority::CanonicalFilesystemMetadataRowKind::Directory => {
                digest.byte(0);
            }
            build_consent::filesystem_authority::CanonicalFilesystemMetadataRowKind::File {
                logical_byte_length,
                executable,
            } => {
                digest.byte(1);
                digest.u64(logical_byte_length);
                digest.byte(executable as u8);
            }
            build_consent::filesystem_authority::CanonicalFilesystemMetadataRowKind::Symlink {
                target_spelling_logical_byte_length,
            } => {
                digest.byte(2);
                digest.u64(target_spelling_logical_byte_length);
            }
        }
    }
}

fn hash_edge_parts(
    digest: &mut DomainDigestEncoder,
    requester: semantic_vocabulary::PackageKeyIdentity,
    alias: &str,
    target: semantic_vocabulary::PackageKeyIdentity,
    purpose: crate::build_declarations::DependencyPurpose,
    max_reach: &semantic_vocabulary::dependency_reach::DependencyReach,
) {
    digest.raw(&requester.digest());
    digest.bytes(alias.as_bytes());
    digest.raw(&target.digest());
    digest.byte(purpose.canonical_tag());
    digest.u64((max_reach.services().count() + max_reach.deferred_service_paths().len()) as u64);
    for service in max_reach.services() {
        digest.bytes(service.as_bytes());
    }
    for path in max_reach.deferred_service_paths() {
        // A service identity is UTF-8, so this framed byte cannot name one.
        digest.bytes(&[0xff]);
        digest.bytes(path.as_bytes());
    }
}

fn hash_edge(digest: &mut DomainDigestEncoder, edge: &crate::PackageDependencyBinding) {
    hash_edge_parts(
        digest,
        edge.requester(),
        edge.alias(),
        edge.target(),
        edge.purpose(),
        edge.max_reach(),
    );
}

fn hash_dependency_closure(digest: &mut DomainDigestEncoder, closure: &PackageDependencyClosure) {
    digest.raw(&closure.root().digest());
    digest.byte(closure.root_role().canonical_tag());
    digest.u64(closure.packages().len() as u64);
    for package in closure.packages() {
        digest.raw(&package.digest());
    }
    digest.u64(closure.dependencies().len() as u64);
    for binding in closure.dependencies() {
        hash_edge(digest, binding);
    }
}

fn hash_generated_bundle(digest: &mut DomainDigestEncoder, bundle: &PackageBuildHandoff) {
    digest.raw(&bundle.package().digest());
    digest.byte(bundle.purpose().canonical_tag());
    digest.byte(target_profile_tag(bundle.target()));
    match bundle.build_execution_profile() {
        Some(profile) => {
            digest.byte(1);
            digest.byte(target_profile_tag(profile));
        }
        None => digest.byte(0),
    };
    hash_dependency_closure(digest, bundle.dependency_closure());
    digest.raw(&bundle.source_consumption_commitment().digest());
    digest.raw(
        &crate::package::provider_identity::package_provider_selections_digest(
            bundle.provider_selections(),
            bundle.selection_observation(),
        ),
    );
    digest.raw(&crate::package::native_output_identity::digest(bundle));
    digest.u64(bundle.enabled_unsafe_atoms().len() as u64);
    for atom in bundle.enabled_unsafe_atoms() {
        digest.bytes(atom.name().as_bytes());
    }
    digest.u64(bundle.deferred_services().len() as u64);
    for (path, declaration) in bundle.deferred_services() {
        digest.bytes(path.as_bytes());
        digest.raw(declaration);
    }
    digest.u64(bundle.sources().len() as u64);
    for source in bundle.sources() {
        digest.bytes(source.relative_path());
        digest.raw(&source.digest());
    }
}

fn hash_accepted_binding(digest: &mut DomainDigestEncoder, binding: &AcceptedSemanticBinding) {
    digest.byte(binding.role().canonical_tag());
    digest.raw(&binding.package().digest());
    digest.bytes(binding.declaration_path().as_bytes());
    digest.raw(binding.normalized_schema_digest().as_bytes());
    match binding.selected_provider_plan_digest() {
        Some(plan) => {
            digest.byte(1);
            digest.raw(plan.as_bytes());
        }
        None => digest.byte(0),
    };
    digest.u64(binding.terminal_authority_permissions().len() as u64);
    for permission in binding.terminal_authority_permissions() {
        digest.raw(permission.service_schema().as_bytes());
        digest.bytes(
            binding
                .terminal_authority_permission_identities()
                .text(permission.requirement_identity())
                .unwrap_or_default()
                .as_bytes(),
        );
        for class in permission.permitted().classes() {
            digest.byte(class.canonical_tag());
        }
    }
}

fn hash_component_description(
    digest: &mut DomainDigestEncoder,
    description: &IndependentComponentDescription,
) {
    digest.raw(&description.package().digest());
    let subject = description.expected_subject();
    digest.u64(u64::from(subject.vocabulary_marker.get()));
    digest.raw(subject.program_fingerprint.as_bytes());
    digest.u64(description.independent_suppliers().len() as u64);
    for supplier in description.independent_suppliers() {
        digest.raw(&supplier.digest());
    }
    digest.bytes(description.description());
}

fn target_profile_tag(profile: target::TargetProfile) -> u8 {
    profile.identity_tag()
}

#[cfg(test)]
mod tests {
    use crate::build_declarations::{BuildDependencySource, BuildRequest, DependencyPurpose};
    use crate::{
        BuildDeclarationKind, PackageCompilationInputs, PackageDependencyAcquisition,
        PackageDependencyBinding, PackageSourceBinding,
    };
    use semantic_vocabulary::PackageKeyIdentity;
    use semantic_vocabulary::dependency_reach::DependencyReach;

    #[test]
    fn structural_content_digest_distinguishes_fields() {
        let temporary = platform_custody::temporary_directory::TemporaryDirectory::create(
            "structural-content-digest",
            false,
        )
        .unwrap();
        let root = PackageKeyIdentity::from_digest([1; 32]).unwrap();
        let dep = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let root_dir = temporary.path().join("root");
        let dep_dir = temporary.path().join("dep");
        std::fs::create_dir(&root_dir).unwrap();
        std::fs::create_dir(&dep_dir).unwrap();

        let make = |role: BuildDeclarationKind, name: &str, with_dep: bool| {
            let mut bindings = vec![PackageSourceBinding::new(root, name, root_dir.clone())];
            let mut deps = Vec::new();
            if with_dep {
                bindings.push(PackageSourceBinding::new(dep, "dep", dep_dir.clone()));
                deps.push(PackageDependencyBinding::for_purpose(
                    root,
                    "dep",
                    dep,
                    DependencyPurpose::Product,
                ));
            }
            PackageCompilationInputs::new(root, role, bindings, deps).unwrap()
        };

        let base = make(BuildDeclarationKind::Application, "app", true);
        assert_eq!(
            base.structural_content_digest(),
            base.structural_content_digest()
        );
        assert_ne!(
            base.structural_content_digest(),
            make(BuildDeclarationKind::Package, "app", true).structural_content_digest()
        );
        assert_ne!(
            base.structural_content_digest(),
            make(BuildDeclarationKind::Application, "other", true).structural_content_digest()
        );
        assert_ne!(
            base.structural_content_digest(),
            make(BuildDeclarationKind::Application, "app", false).structural_content_digest()
        );
        let with_acq = base
            .clone()
            .with_dependency_acquisitions(vec![PackageDependencyAcquisition {
                request_ordinal: 0,
                request: BuildRequest::Dependency {
                    purpose: DependencyPurpose::Product,
                    max_reach: DependencyReach::from_checked_services(std::iter::empty::<&str>()),
                    alias: None,
                    source: BuildDependencySource::Path("../dep".to_owned()),
                },
                package: dep,
            }])
            .unwrap();
        assert_ne!(
            base.structural_content_digest(),
            with_acq.structural_content_digest()
        );
    }
}
