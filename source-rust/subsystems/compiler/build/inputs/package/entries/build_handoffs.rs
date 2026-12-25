// Per-purpose output handoffs (`PackageBuildHandoff`) from admitted dependency
// Builds, plus closure, purpose, target, and execution-profile validation on
// `PackageCompilationInputs`.

use crate::PackageSourceConsumptionCommitment;
use crate::build_declarations::DependencyPurpose;
use crate::package::{
    PackageCompilationInputError, PackageCompilationInputs, PackageDependencyClosure,
};
use build_consent::build_output::PackageGeneratedSource;
use retained_product_selections::{CapturedNativeDeclaration, RetainedProviderSelection};
use semantic_vocabulary::PackageKeyIdentity;
use source_declarations::declaration_selection::CapturedNativeIntent;
use std::path::PathBuf;
use std::sync::Arc;

#[derive(Debug, Clone, Eq)]
pub struct PackageBuildHandoff {
    contents: Arc<PackageBuildHandoffContents>,
}

impl PartialEq for PackageBuildHandoff {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.contents, &other.contents) || self.contents == other.contents
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct PackageBuildHandoffContents {
    package: PackageKeyIdentity,
    purpose: DependencyPurpose,
    target: target::TargetProfile,
    build_execution_profile: Option<target::TargetProfile>,
    dependency_closure: PackageDependencyClosure,
    source_consumption_commitment: PackageSourceConsumptionCommitment,
    sources: Vec<PackageGeneratedSource>, // Generated `.omg` files emitted by the dependency Build.
    provider_selections: Arc<[RetainedProviderSelection]>, // All entries share one Build activation; non-empty requires `selection_observation`.
    selection_observation: Option<[u8; 32]>, // Must match `native.evaluation.observation_digest` when both are present.
    native: crate::package::native_bindings::NativeBuildOutputs,
    enabled_unsafe_atoms: language_core::core_vocabulary::UnsafeAtomSet,
    deferred_services: Vec<(Box<str>, [u8; 32])>, // `(path, declaration_digest)` pairs deferred until Product lowering.
}

impl PackageBuildHandoff {
    #[doc(hidden)]
    pub fn from_checked(
        package: PackageKeyIdentity,
        purpose: DependencyPurpose,
        target: target::TargetProfile,
        build_execution_profile: Option<target::TargetProfile>,
        dependency_closure: PackageDependencyClosure,
        source_consumption_commitment: PackageSourceConsumptionCommitment,
        sources: Vec<PackageGeneratedSource>,
    ) -> Self {
        Self::from_source_consumption(
            package,
            purpose,
            target,
            build_execution_profile,
            dependency_closure,
            source_consumption_commitment,
            sources,
        )
    }

    pub(crate) fn from_source_consumption(
        package: PackageKeyIdentity,
        purpose: DependencyPurpose,
        target: target::TargetProfile,
        build_execution_profile: Option<target::TargetProfile>,
        dependency_closure: PackageDependencyClosure,
        source_consumption_commitment: PackageSourceConsumptionCommitment,
        sources: Vec<PackageGeneratedSource>,
    ) -> Self {
        Self {
            contents: Arc::new(PackageBuildHandoffContents {
                package,
                purpose,
                target,
                build_execution_profile,
                dependency_closure,
                source_consumption_commitment,
                sources,
                provider_selections: Arc::from([]),
                selection_observation: None,
                native: Default::default(),
                enabled_unsafe_atoms: language_core::core_vocabulary::UnsafeAtomSet::new(),
                deferred_services: Vec::new(),
            }),
        }
    }

    pub fn enabled_unsafe_atoms(&self) -> &language_core::core_vocabulary::UnsafeAtomSet {
        &self.contents.enabled_unsafe_atoms
    }

    pub fn with_enabled_unsafe_atoms(
        mut self,
        atoms: language_core::core_vocabulary::UnsafeAtomSet,
    ) -> Self {
        Arc::make_mut(&mut self.contents).enabled_unsafe_atoms = atoms;
        self
    }

    pub fn deferred_services(&self) -> &[(Box<str>, [u8; 32])] {
        &self.contents.deferred_services
    }

    pub fn with_deferred_services(mut self, deferred_services: Vec<(Box<str>, [u8; 32])>) -> Self {
        Arc::make_mut(&mut self.contents).deferred_services = deferred_services;
        self
    }

    /// Rebinds a leaf handoff's purpose, closure, and source consumption
    /// commitment while preserving all already-admitted declarations and
    /// generated sources.
    pub fn with_rebound_purpose_and_subject(
        &self,
        purpose: DependencyPurpose,
        dependency_closure: PackageDependencyClosure,
        source_consumption_commitment: PackageSourceConsumptionCommitment,
    ) -> Self {
        let mut contents = (*self.contents).clone();
        contents.purpose = purpose;
        contents.dependency_closure = dependency_closure;
        contents.source_consumption_commitment = source_consumption_commitment;
        Self {
            contents: Arc::new(contents),
        }
    }

    pub fn package(&self) -> PackageKeyIdentity {
        self.contents.package
    }

    pub fn purpose(&self) -> DependencyPurpose {
        self.contents.purpose
    }

    pub fn target(&self) -> target::TargetProfile {
        self.contents.target
    }

    pub fn build_execution_profile(&self) -> Option<target::TargetProfile> {
        self.contents.build_execution_profile
    }

    pub fn dependency_closure(&self) -> &PackageDependencyClosure {
        &self.contents.dependency_closure
    }

    pub fn source_consumption_commitment(&self) -> PackageSourceConsumptionCommitment {
        self.contents.source_consumption_commitment
    }

    pub fn sources(&self) -> &[PackageGeneratedSource] {
        &self.contents.sources
    }

    pub(crate) fn generated_source(
        &self,
        relative_candidates: &[PathBuf],
    ) -> Result<Option<&PackageGeneratedSource>, &'static str> {
        let mut matched = None;
        for source in self.sources() {
            let relative = generated_source_relative_path(source)?;
            if relative_candidates
                .iter()
                .any(|candidate| candidate == &relative)
            {
                if matched.is_some() {
                    return Err("generated-source import resolves to more than one handoff");
                }
                matched = Some(source);
            }
        }
        Ok(matched)
    }

    pub fn provider_selections(&self) -> &[RetainedProviderSelection] {
        &self.contents.provider_selections
    }

    pub fn native_declarations(&self) -> &[CapturedNativeDeclaration] {
        &self.contents.native.declarations
    }

    pub fn native_intents(&self) -> &[CapturedNativeIntent] {
        &self.contents.native.intents
    }

    pub fn native_evaluation(&self) -> Option<&Arc<crate::package::NativeBuildEvaluation>> {
        self.contents.native.evaluation.as_ref()
    }

    #[doc(hidden)]
    pub fn with_native_binding_outputs(
        self,
        declarations: Vec<CapturedNativeDeclaration>,
        intents: Vec<CapturedNativeIntent>,
        evaluation: Option<Arc<crate::package::NativeBuildEvaluation>>,
    ) -> Result<Self, String> {
        if let (Some(provider_observation), Some(native)) =
            (self.selection_observation(), evaluation.as_ref())
            && provider_observation != native.observation_digest
        {
            return Err("one package handoff mixes different original Build observations".into());
        }
        let native = crate::package::native_bindings::NativeBuildOutputs::checked(
            self.package(),
            declarations,
            intents,
            evaluation,
        )?;
        let mut contents = Arc::unwrap_or_clone(self.contents);
        contents.native = native;
        Ok(Self {
            contents: Arc::new(contents),
        })
    }

    pub fn selection_observation(&self) -> Option<[u8; 32]> {
        self.contents.selection_observation
    }

    #[doc(hidden)]
    pub fn with_retained_provider_selections(
        self,
        selections: Vec<RetainedProviderSelection>,
        observation: Option<[u8; 32]>,
    ) -> Result<Self, &'static str> {
        if let (Some(provider_observation), Some(native)) = (observation, self.native_evaluation())
            && provider_observation != native.observation_digest
        {
            return Err("one package handoff mixes different original Build observations");
        }
        if !selections.is_empty() && observation.is_none() {
            return Err("package provider choices have no original Build observation");
        }
        if selections.iter().any(|selection| {
            selection.origin.activation().source().package_identity != Some(self.package())
                || selection.origin.event_ordinal().is_none()
        }) {
            return Err(
                "package provider choices do not belong to this handoff's Build activation",
            );
        }
        if let Some(first) = selections.first()
            && selections
                .iter()
                .any(|selection| selection.origin.activation() != first.origin.activation())
        {
            return Err("package provider choices mix different original Build activations");
        }
        let mut contents = Arc::unwrap_or_clone(self.contents);
        contents.provider_selections = selections.into();
        contents.selection_observation = observation;
        Ok(Self {
            contents: Arc::new(contents),
        })
    }
}

impl PackageCompilationInputs {
    fn instance_purpose(&self, import_scope: DependencyPurpose) -> DependencyPurpose {
        match import_scope {
            DependencyPurpose::Product => self.compilation_purpose(),
            DependencyPurpose::Build => DependencyPurpose::Build,
        }
    }

    // Cache only the source graph walk. Map the import scope to the actual
    // compilation purpose at each use, including when a Build imports a Product.
    fn dependency_source_instances(&self) -> &[(PackageKeyIdentity, DependencyPurpose)] {
        self.source.dependency_instances.get_or_init(|| {
            let packages = &self.source.packages;
            let mut visited = vec![[false; DependencyPurpose::ALL.len()]; packages.len()];
            let mut pending = vec![(self.source.root, DependencyPurpose::Product)];
            pending.extend(
                self.build_dependencies()
                    .map(|(_, _, package)| (package, DependencyPurpose::Build)),
            );
            let mut missing = Vec::new();
            while let Some((package, scope)) = pending.pop() {
                let Some(index) = self.source.package_index(package) else {
                    // Preserve unresolved requirements so handoff admission rejects them.
                    missing.push((package, scope));
                    continue;
                };
                let seen = &mut visited[index][scope.canonical_tag() as usize];
                if !*seen {
                    *seen = true;
                    pending.extend(
                        packages[index]
                            .1
                            .dependencies
                            .iter()
                            .map(|(_, dependency)| (dependency.target, scope)),
                    );
                }
            }
            let mut instances = Vec::with_capacity(packages.len());
            for ((package, _), scopes) in packages.iter().zip(visited) {
                for scope in DependencyPurpose::ALL {
                    if scopes[scope.canonical_tag() as usize]
                        && (*package, scope) != (self.source.root, DependencyPurpose::Product)
                    {
                        instances.push((*package, scope));
                    }
                }
            }
            if !missing.is_empty() {
                instances.extend(missing);
                instances.sort_unstable();
                instances.dedup();
            }
            instances
        })
    }

    pub fn execution_reach_policy(
        &self,
        purpose: DependencyPurpose,
    ) -> semantic_vocabulary::dependency_reach::ExecutionReachPolicy {
        let edges = self.execution_service_edges(purpose);
        let purpose_handoffs: Vec<&PackageBuildHandoff> = self
            .dependency_build_handoff_instances()
            .filter_map(|(scope, handoff)| (scope == purpose).then_some(handoff))
            .collect();
        // A package's Build cannot know the final Product's service numbers.
        // Keep its declaration with its own requester until Product lowering.
        let mut service_descriptions = Vec::new();
        for handoff in &purpose_handoffs {
            for (path, declaration) in handoff.deferred_services() {
                service_descriptions.push(
                    semantic_vocabulary::dependency_reach::DependencyServiceDescription {
                        requester: handoff.package(),
                        path: std::sync::Arc::from(path.as_ref()),
                        declaration: *declaration,
                    },
                );
            }
        }
        let mut enabled_unsafe: Vec<(
            Option<PackageKeyIdentity>,
            language_core::core_vocabulary::UnsafeAtomSet,
        )> = Vec::with_capacity(purpose_handoffs.len());
        for handoff in purpose_handoffs {
            let key = Some(handoff.package());
            let atoms = *handoff.enabled_unsafe_atoms();
            if enabled_unsafe.last().is_none_or(|(last, _)| *last < key) {
                enabled_unsafe.push((key, atoms));
            } else {
                match crate::package::search_sorted_by(&enabled_unsafe, |(existing, _)| {
                    existing.cmp(&key)
                }) {
                    Ok(index) => enabled_unsafe[index].1 = atoms,
                    Err(index) => enabled_unsafe.insert(index, (key, atoms)),
                }
            }
        }
        semantic_vocabulary::dependency_reach::ExecutionReachPolicy {
            root: Some(self.root()),
            package_names: self
                .source
                .packages
                .iter()
                .map(|(package, record)| {
                    (
                        *package,
                        std::sync::Arc::from(record.canonical_name.as_ref()),
                    )
                })
                .collect(),
            edges,
            service_descriptions,
            enabled_unsafe,
        }
    }

    pub fn required_dependency_source_instances(
        &self,
    ) -> Vec<(PackageKeyIdentity, DependencyPurpose)> {
        let mut required: Vec<(PackageKeyIdentity, DependencyPurpose)> = self
            .dependency_source_instances()
            .iter()
            .copied()
            .map(|(package, scope)| (package, self.instance_purpose(scope)))
            .collect();
        if required.len() > 1 {
            if !required.is_sorted() {
                required.sort_unstable();
            }
            required.dedup();
        }
        required
    }

    pub fn with_complete_dependency_build_handoffs(
        mut self,
        bundles: Vec<PackageBuildHandoff>,
    ) -> Result<Self, Vec<PackageCompilationInputError>> {
        let mut errors = Vec::new();
        let required = self.required_dependency_source_instances();
        let mut generated: Vec<((PackageKeyIdentity, DependencyPurpose), PackageBuildHandoff)> =
            Vec::with_capacity(required.len());
        for bundle in bundles {
            let package = bundle.package();
            let purpose = bundle.purpose();
            if package == self.source.root {
                errors.push(PackageCompilationInputError::RootBuildHandoff { package });
                continue;
            }
            if !self.source.contains_package(package) {
                errors.push(PackageCompilationInputError::ForeignBuildHandoff { package });
                continue;
            }
            let key = (package, purpose);
            if crate::package::lookup_sorted(&required, &key).is_none() {
                errors.push(PackageCompilationInputError::BuildHandoffPurposeMismatch {
                    package,
                    purpose,
                });
                continue;
            }
            if !self.matches_dependency_closure(package, bundle.dependency_closure()) {
                errors.push(PackageCompilationInputError::BuildHandoffClosureMismatch { package });
            }
            if generated.last().is_some_and(|(last, _)| *last < key) || generated.is_empty() {
                generated.push((key, bundle));
            } else {
                match crate::package::search_sorted_by(&generated, |(existing, _)| {
                    existing.cmp(&key)
                }) {
                    Ok(index) => {
                        generated[index].1 = bundle;
                        errors
                            .push(PackageCompilationInputError::DuplicateBuildHandoff { package });
                    }
                    Err(index) => generated.insert(index, (key, bundle)),
                }
            }
        }
        for key in required {
            if crate::package::lookup_sorted_by(&generated, |(existing, _)| existing.cmp(&key))
                .is_none()
            {
                errors.push(PackageCompilationInputError::MissingBuildHandoff { package: key.0 });
            }
        }
        if errors.is_empty() {
            self.target.dependency_build_handoffs = generated;
            Ok(self)
        } else {
            Err(errors)
        }
    }

    #[doc(hidden)]
    pub fn dependency_build_handoffs(&self) -> impl Iterator<Item = &PackageBuildHandoff> {
        self.target
            .dependency_build_handoffs
            .iter()
            .map(|(_, bundle)| bundle)
    }

    /// Look up one reachable import before mapping its scope to the activation
    /// purpose. A Build can map both scopes to the same handoff.
    pub(crate) fn dependency_build_handoff_for_import(
        &self,
        package: PackageKeyIdentity,
        scope: DependencyPurpose,
    ) -> Option<&PackageBuildHandoff> {
        crate::package::lookup_sorted(self.dependency_source_instances(), &(package, scope))?;
        self.handoff_for_instance(package, scope)
    }

    fn handoff_for_instance(
        &self,
        package: PackageKeyIdentity,
        scope: DependencyPurpose,
    ) -> Option<&PackageBuildHandoff> {
        let key = (package, self.instance_purpose(scope));
        let handoffs = &self.target.dependency_build_handoffs;
        crate::package::lookup_sorted_by(handoffs, |(existing, _)| existing.cmp(&key))
            .map(|index| &handoffs[index].1)
    }

    pub fn dependency_build_handoff_instances(
        &self,
    ) -> impl Iterator<Item = (DependencyPurpose, &PackageBuildHandoff)> {
        self.dependency_source_instances()
            .iter()
            .copied()
            .filter_map(|(package, scope)| {
                self.handoff_for_instance(package, scope)
                    .map(|handoff| (scope, handoff))
            })
    }

    #[doc(hidden)]
    pub fn validate_dependency_build_handoff_target(
        &self,
        selected_target: Option<target::TargetProfile>,
    ) -> Result<(), Vec<PackageCompilationInputError>> {
        let errors = self
            .target
            .dependency_build_handoffs
            .iter()
            .filter_map(|(_, bundle)| {
                // Product handoffs must target the compilation's selected target,
                // whereas Build-purpose handoffs target the Build execution profile.
                let expected_target = match bundle.purpose() {
                    DependencyPurpose::Product => selected_target,
                    DependencyPurpose::Build => bundle.build_execution_profile(),
                };
                (Some(bundle.target()) != expected_target).then_some(
                    PackageCompilationInputError::BuildHandoffTargetMismatch {
                        package: bundle.package(),
                        bundle_target: bundle.target(),
                        selected_target: expected_target,
                    },
                )
            })
            .collect::<Vec<_>>();
        if errors.is_empty() {
            Ok(())
        } else {
            Err(errors)
        }
    }

    pub fn validate_dependency_build_handoff_execution_profile(
        &self,
        execution_profile: Option<target::TargetProfile>,
    ) -> Result<(), Vec<PackageCompilationInputError>> {
        let errors = self
            .target
            .dependency_build_handoffs
            .iter()
            .filter(|(_, bundle)| bundle.build_execution_profile() != execution_profile)
            .map(
                |(_, bundle)| PackageCompilationInputError::BuildHandoffExecutionProfileMismatch {
                    package: bundle.package(),
                    bundle_profile: bundle.build_execution_profile(),
                    execution_profile,
                },
            )
            .collect::<Vec<_>>();
        if errors.is_empty() {
            Ok(())
        } else {
            Err(errors)
        }
    }
}

fn generated_source_relative_path(
    source: &PackageGeneratedSource,
) -> Result<PathBuf, &'static str> {
    let mut path = PathBuf::new();
    for component in source.relative_path().split(|byte| *byte == b'/') {
        let component = std::str::from_utf8(component)
            .map_err(|_| "generated-source path is not canonical UTF-8")?;
        path.push(component);
    }
    Ok(path)
}
