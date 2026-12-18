// Walks a resolved closure's package occurrences in dependency-first order, carrying forward unchanged reviews or checking fresh Products under a bounded canonical-policy budget.
//! Reuse a complete package review only when its exact source, Build inputs, target and decisions match.
//! A missing occurrence requires a new project compilation before it can become a review.

use crate::build_session::dependency_first_package_order;
use package_compilation::build_execution::BuildSnapshotRequest;
use source_completion_accounting::SourceCompletionAccounting;

use super::{
    CompileResolvedPackageReviewsError, CompilerIssuedPackageReview, CompilerIssuedPackageReviewSet,
};
use crate::declarations::PackageKey;
use crate::declarations::{DependencyPurpose, purpose_slot};
use crate::lock::PackageOccurrenceRoster;
use crate::resolution::PackageCompilationScope;
use crate::resolution::graph::{ExactTargetPackageSourceClosure, ResolvedPackageSourceClosure};
use build_consent::source_acquisition::ImmutableSourceResolution;
use build_providers::acceptance::AcceptedSemanticBinding;
use diagnostics::Diagnostic;
use package_compilation::{
    ConsumedSourceUnit, IndependentComponentDescription, PackageCompilationInputError,
    PackageCompilationInputs, derive_source_consumption_commitment,
};
use std::sync::Arc;

use super::PackageSourceBindings;

mod fresh;

pub(super) const MAXIMUM_RETAINED_POLICY_CANONICAL_BYTES: usize = 64 * 1024 * 1024;

pub(super) fn reserve(current: usize, additional: usize) -> Option<usize> {
    current
        .checked_add(additional)
        .filter(|total| *total <= MAXIMUM_RETAINED_POLICY_CANONICAL_BYTES)
}

pub(super) struct RetainedPackageReviews {
    pub(super) reviews: CompilerIssuedPackageReviewSet,
    pub(super) occurrences: Vec<RetainedOccurrenceCompile>,
    pub(super) carried: usize,
    pub(super) reused_source: usize,
    accounting: SourceCompletionAccounting,
}

impl RetainedPackageReviews {
    pub fn source_completion_accounting(&self) -> SourceCompletionAccounting {
        self.accounting.clone()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct OccurrenceFacts {
    pub(super) consumed_units: Vec<ConsumedSourceUnit>,
    pub(super) handoff_consumed_units: Option<Vec<ConsumedSourceUnit>>,
    pub(super) component_description: Option<IndependentComponentDescription>,
}

pub(super) struct RetainedOccurrenceCompile {
    pub(super) position: usize, // Position in the dependency-first occurrence order.
    pub(super) purpose: DependencyPurpose,
    pub(super) inputs: PackageCompilationInputs, // Complete inputs after resolved semantic bindings and dependency handoffs joined.
    pub(super) build_snapshot: BuildSnapshotRequest, // Source inventory and output roster captured by build evaluation.
    pub(super) policy_canonical_bytes: usize, // Canonical-policy bytes added to the running retained-policy total.
    pub(super) compilation: Arc<OccurrenceFacts>,
    pub(super) retained_source: Option<project_build::RetainedPackageSourceReview>,
    pub(super) retained_product: Option<project_build::PlannedProduct>,
}

pub(super) struct PackageReviewPass<'pass> {
    closure: &'pass ResolvedPackageSourceClosure,
    packages: Vec<ReviewPackage<'pass>>,
    execution_profile: Option<target::TargetProfile>,
    roster: &'pass PackageOccurrenceRoster,
    semantic_bindings_by_consumer: &'pass [(
        (PackageKey, DependencyPurpose),
        Vec<AcceptedSemanticBinding>,
    )],
    root_build_snapshot: Option<&'pass BuildSnapshotRequest>,
}

struct ReviewPackage<'pass> {
    scope: PackageCompilationScope<'pass>,
    resolution: &'pass ImmutableSourceResolution,
    position: usize, // Position in `closure.graph().packages()`.
    purposes: [Option<(DependencyPurpose, target::TargetProfile)>; 2], // At most `Product` and `Build`, packed in `..purpose_count`.
    purpose_count: u8,
}

impl<'pass> PackageReviewPass<'pass> {
    pub(super) fn admit(
        target_closure: &'pass ExactTargetPackageSourceClosure<'_>,
        execution_profile: Option<target::TargetProfile>,
        roster: &'pass PackageOccurrenceRoster,
        semantic_bindings_by_consumer: &'pass [(
            (PackageKey, DependencyPurpose),
            Vec<AcceptedSemanticBinding>,
        )],
        root_build_snapshot: Option<&'pass BuildSnapshotRequest>,
    ) -> Result<Self, CompileResolvedPackageReviewsError> {
        let closure = target_closure.source_closure();
        if execution_profile.is_none()
            && let Some(coverage) = roster
                .coverages()
                .iter()
                .find(|coverage| coverage.purposes().contains(&DependencyPurpose::Build))
        {
            return Err(CompileResolvedPackageReviewsError::new(
                crate::review::CompileResolvedPackageReviewCause::UnsupportedBuildActivation {
                    package: coverage.package().clone(),
                    reason: "build dependencies require an admitted build execution profile",
                },
            ));
        }
        let mut packages = Vec::with_capacity(closure.graph().packages().len());
        let custodies = closure.custodies();
        let coverages = roster.coverages();
        for key in dependency_first_package_order(closure) {
            let missing = || {
                CompileResolvedPackageReviewsError::new(
                    crate::review::CompileResolvedPackageReviewCause::IdentityMismatch {
                        package: key.clone(),
                    },
                )
            };
            let position = closure.graph().package_position(&key).ok_or_else(missing)?;
            let custody = custodies.get(position).ok_or_else(missing)?;
            let coverage = coverages.get(position).ok_or_else(missing)?;
            if custody.key() != &key || coverage.package() != &key {
                return Err(missing());
            }
            let requested = coverage.purposes();
            let mut purposes = [None; 2];
            let mut purpose_count = 0u8;
            for &purpose in requested {
                let checked_target = if purpose.is_product() {
                    target_closure.target_profile()
                } else {
                    execution_profile.ok_or_else(|| CompileResolvedPackageReviewsError::new(crate::review::CompileResolvedPackageReviewCause::UnsupportedBuildActivation {
                        package: key.clone(),
                        reason: "build dependencies require an admitted build execution profile",
                    }))?
                };
                purposes[usize::from(purpose_count)] = Some((purpose, checked_target));
                purpose_count += 1;
            }
            packages.push(ReviewPackage {
                scope: PackageCompilationScope::new(closure, custody.key()),
                resolution: custody.resolution(),
                position,
                purposes,
                purpose_count,
            });
        }
        Ok(Self {
            closure,
            packages,
            execution_profile,
            roster,
            semantic_bindings_by_consumer,
            root_build_snapshot,
        })
    }

    fn occurrences(&self) -> impl Iterator<Item = PackageReviewOccurrence<'_>> {
        self.packages.iter().flat_map(|package| {
            package.purposes[..usize::from(package.purpose_count)]
                .iter()
                .flatten()
                .map(move |&(purpose, checked_target)| {
                    let key = package.scope.root();
                    PackageReviewOccurrence {
                        key,
                        scope: &package.scope,
                        resolution: package.resolution,
                        position: package.position,
                        purpose,
                        checked_target,
                        _timing: crate::review::timings::subject_stage(|| {
                            format!("package {} purpose={purpose:?}", key.name().as_str())
                        }),
                    }
                })
        })
    }

    /// Review dependencies before their consumers. A matching pass from this invocation
    /// supplies its completed review. Each other occurrence opens its original Build product.
    pub fn review(
        self,
        session: &mut crate::build_session::PackageBuildSession,
        source_bindings: &mut PackageSourceBindings,
        builds: &crate::project::PackageReviewBuilds,
        prior: Option<RetainedPackageReviews>,
        retain_source_reviews: bool,
    ) -> Result<RetainedPackageReviews, CompileResolvedPackageReviewsError> {
        // Both passes walk the same roster. Each prior review and its occurrence
        // were appended together and can be consumed only once.
        let mut previous = prior.into_iter().flat_map(|pass| {
            pass.occurrences
                .into_iter()
                .zip(pass.reviews.into_reviews())
        });
        let mut round = self.begin_round(source_bindings, retain_source_reviews);
        for occurrence in self.occurrences() {
            if let Err(error) =
                round.review_occurrence(occurrence, session, builds, previous.next())
            {
                return Err(error.with_source_completion_accounting(round.accounting));
            }
        }
        round.finish_reviews()
    }

    fn begin_round<'round>(
        &'round self,
        source_bindings: &'round mut PackageSourceBindings,
        retain_source_reviews: bool,
    ) -> PackageReviewRound<'round> {
        let occurrence_count = self.roster.occurrence_count();
        PackageReviewRound {
            closure: self.closure,
            execution_profile: self.execution_profile,
            semantic_bindings_by_consumer: self.semantic_bindings_by_consumer,
            root_build_snapshot: self.root_build_snapshot,
            source_bindings,
            reviews: Vec::with_capacity(occurrence_count),
            review_positions: vec![[None; 2]; self.closure.graph().packages().len()],
            occurrences: Vec::with_capacity(occurrence_count),
            carried_occurrences: 0,
            reused_source_occurrences: 0,
            retain_source_reviews,
            accounting: Default::default(),
            retained_policy_canonical_total: 0,
            compiler_context: None,
        }
    }
}

struct PackageReviewRound<'pass> {
    closure: &'pass ResolvedPackageSourceClosure,
    execution_profile: Option<target::TargetProfile>,
    semantic_bindings_by_consumer: &'pass [(
        (PackageKey, DependencyPurpose),
        Vec<AcceptedSemanticBinding>,
    )],
    root_build_snapshot: Option<&'pass BuildSnapshotRequest>,
    source_bindings: &'pass mut PackageSourceBindings,
    reviews: Vec<CompilerIssuedPackageReview>,
    review_positions: Vec<[Option<usize>; 2]>, // Index into `reviews` of each package position's review, by purpose slot.
    occurrences: Vec<RetainedOccurrenceCompile>,
    carried_occurrences: usize, // Occurrences carried forward instead of compiled.
    reused_source_occurrences: usize, // Occurrences reusing discovery's checked source judgment.
    retain_source_reviews: bool,
    accounting: SourceCompletionAccounting,
    retained_policy_canonical_total: usize,
    compiler_context: Option<Option<([u8; 32], std::path::PathBuf)>>,
}

pub(super) struct PackageReviewOccurrence<'occurrence> {
    pub(super) key: &'occurrence PackageKey,
    scope: &'occurrence PackageCompilationScope<'occurrence>,
    pub(super) resolution: &'occurrence ImmutableSourceResolution,
    _timing: Option<crate::review::timings::StageTiming>,
    position: usize,
    pub(super) purpose: DependencyPurpose,
    pub(super) checked_target: target::TargetProfile,
}

impl PackageReviewOccurrence<'_> {
    fn compilation_error(
        &self,
        execution_profile: Option<target::TargetProfile>,
        failure: project_build::build_evaluation_result::CompileFailure,
    ) -> CompileResolvedPackageReviewsError {
        CompileResolvedPackageReviewsError::from_compilation(
            self.key.clone(),
            crate::lock::PackageCheckedContext::new(
                self.purpose,
                self.checked_target,
                execution_profile,
            ),
            self.scope.closure().dependency_path(self.key),
            failure,
        )
    }
}

pub(super) struct CompletedOccurrence {
    pub(super) review: CompilerIssuedPackageReview,
    pub(super) facts: Arc<OccurrenceFacts>,
    pub(super) policy_bytes: usize,
    pub(super) retained_source: Option<project_build::RetainedPackageSourceReview>,
    pub(super) retained_product: Option<project_build::PlannedProduct>,
}

impl<'pass> PackageReviewRound<'pass> {
    fn compiler_context(&mut self) -> Option<([u8; 32], &std::path::Path)> {
        let slot = self.compiler_context.get_or_insert_with(|| {
            let compiler_identity = crate::dependencies::compiler_input_identity().ok()?;
            let toolchain_root = package_compilation::toolchain_library::root().ok()?;
            Some((compiler_identity, toolchain_root))
        });
        slot.as_ref()
            .map(|(identity, root)| (*identity, root.as_path()))
    }

    fn review_occurrence(
        &mut self,
        occurrence: PackageReviewOccurrence<'_>,
        session: &mut crate::build_session::PackageBuildSession,
        builds: &crate::project::PackageReviewBuilds,
        mut prior: Option<(RetainedOccurrenceCompile, CompilerIssuedPackageReview)>,
    ) -> Result<(), CompileResolvedPackageReviewsError> {
        let (inputs, build_snapshot) = self.assemble_occurrence_inputs(&occurrence)?;
        let mut bundled_review_store_key: Option<[u8; 32]> = None;
        if occurrence.key != self.closure.graph().root()
            && let Some((bundled_store_key, evaluated)) = builds
                .bundled_review_context(&inputs)
                .map_err(|failure| occurrence.compilation_error(self.execution_profile, failure))?
        {
            if let Some((previous, review)) = &prior
                && previous.position == occurrence.position
                && previous.purpose == occurrence.purpose
                && previous.build_snapshot == build_snapshot
                && previous.inputs == inputs
                && occurrence.resolution == review.resolution()
                && review.restricted_build_requests().is_empty()
                && review.preparations().is_empty()
                && evaluated.configuration.evaluation_usage == review.build_evaluation_usage()
                && evaluated.configuration.observation_summary.as_ref()
                    == review.build_observation_summary()
            {
                let (previous, review) = prior.take().expect("checked prior occurrence");
                self.retain_occurrence(
                    &occurrence,
                    inputs,
                    build_snapshot,
                    CompletedOccurrence {
                        review,
                        facts: previous.compilation,
                        policy_bytes: previous.policy_canonical_bytes,
                        retained_source: None,
                        retained_product: None,
                    },
                )?;
                self.carried_occurrences += 1;
                return Ok(());
            }
            let execution_profile = self.execution_profile;
            if let Some((compiler_identity, toolchain_root)) = self.compiler_context() {
                bundled_review_store_key = super::bundled_review_store::compute_review_store_key(
                    compiler_identity,
                    toolchain_root,
                    bundled_store_key,
                    occurrence.key,
                    occurrence.resolution,
                    occurrence.purpose,
                    occurrence.checked_target,
                    execution_profile,
                    &build_snapshot,
                    &inputs,
                    &evaluated,
                );
            }
            if let Some(store_key) = bundled_review_store_key
                && let Some(cached) = super::bundled_review_store::load_verified_occurrence(
                    store_key,
                    &occurrence,
                    &inputs,
                    &evaluated,
                    self.execution_profile,
                )
            {
                crate::review::timings::note(|| {
                    format!(
                        "bundled_review_store hit package={} purpose={:?}",
                        occurrence.key.name().as_str(),
                        occurrence.purpose
                    )
                });
                self.retain_occurrence(&occurrence, inputs, build_snapshot, cached)?;
                return Ok(());
            }
        }
        let product = if let Some((previous, _)) = &mut prior
            && previous.position == occurrence.position
            && previous.purpose == occurrence.purpose
            && previous.build_snapshot == build_snapshot
            && previous.inputs.same_source_review_inputs(&inputs)
            && let Some(mut retained_product) = previous.retained_product.take()
            && retained_product
                .rebind_package_inputs(inputs.clone())
                .is_ok()
        {
            retained_product
        } else {
            builds
                .product(&inputs, session)
                .map_err(|failure| occurrence.compilation_error(self.execution_profile, failure))?
        };
        let mut reusable_source = None;
        if let Some((mut previous, review)) = prior
            && self.matches_prior_build(
                &occurrence,
                &build_snapshot,
                &product,
                &previous,
                &review,
            )?
        {
            if previous.inputs == inputs {
                self.retain_occurrence(
                    &occurrence,
                    inputs,
                    build_snapshot,
                    CompletedOccurrence {
                        review,
                        facts: previous.compilation,
                        policy_bytes: previous.policy_canonical_bytes,
                        retained_source: None,
                        retained_product: None,
                    },
                )?;
                self.carried_occurrences += 1;
                return Ok(());
            }
            if previous.inputs.same_source_review_inputs(&inputs)
                && let Some(retained) = previous.retained_source.take()
            {
                reusable_source = Some((
                    retained,
                    previous.inputs.same_provider_review_inputs(&inputs),
                ));
            }
        }
        self.retain_product(
            occurrence,
            inputs,
            build_snapshot,
            product,
            reusable_source,
            bundled_review_store_key,
        )
    }

    fn assemble_occurrence_inputs(
        &mut self,
        occurrence: &PackageReviewOccurrence<'_>,
    ) -> Result<(PackageCompilationInputs, BuildSnapshotRequest), CompileResolvedPackageReviewsError>
    {
        let PackageReviewOccurrence {
            key,
            scope,
            position,
            purpose,
            ..
        } = *occurrence;
        let closure = self.closure;
        let refused = |errors: Vec<PackageCompilationInputError>| {
            CompileResolvedPackageReviewsError::compilation_inputs(key, errors)
        };
        let inputs = scope
            .compilation_inputs_reusing(&mut self.source_bindings.root_bindings[position])
            .and_then(|inputs| inputs.with_compilation_purpose(purpose))
            .map_err(refused)?;
        let semantic_bindings =
            lookup_consumer_semantic_bindings(self.semantic_bindings_by_consumer, key, purpose)
                .cloned()
                .unwrap_or_default();
        let inputs = inputs
            .with_accepted_semantic_bindings(semantic_bindings)
            .map_err(refused)?;
        let required_instances = inputs.required_dependency_source_instances();
        let mut dependency_bundles = Vec::with_capacity(required_instances.len());
        let mut component_descriptions = Vec::new();
        if !required_instances.is_empty() {
            let custodies = closure.custodies();
            for dependency in scope
                .packages()
                .iter()
                .filter(|dependency| *dependency != key)
            {
                let dependency_identity = dependency.identity();
                let mut resolved_package_position: Option<Option<usize>> = None;
                for dependency_purpose in DependencyPurpose::ALL {
                    if !contains_required_instance(
                        &required_instances,
                        (dependency_identity, dependency_purpose),
                    ) {
                        continue;
                    }
                    let package_position = *resolved_package_position
                        .get_or_insert_with(|| closure.graph().package_position(dependency));
                    let dependency_position = package_position.and_then(|position| {
                        self.review_positions[position][purpose_slot(dependency_purpose)]
                    });
                    let dependency_review =
                        dependency_position.and_then(|position| self.reviews.get(position));
                    let review = dependency_review.ok_or(
                        PackageCompilationInputError::MissingBuildHandoff {
                            package: dependency_identity,
                        },
                    );
                    let review = review.map_err(|error| refused(vec![error]))?;
                    let custody = package_position
                        .and_then(|position| custodies.get(position))
                        .filter(|custody| custody.key() == dependency)
                        .ok_or(PackageCompilationInputError::ForeignBuildHandoff {
                            package: dependency_identity,
                        })
                        .map_err(|error| refused(vec![error]))?;
                    let bundle = review.build_handoff();
                    if review.resolution() != custody.resolution()
                        || bundle.package() != dependency_identity
                        || bundle.purpose() != dependency_purpose
                        || bundle.source_consumption_commitment()
                            != review.handoff_source_consumption_commitment()
                        || (dependency_purpose.is_product()
                            && bundle.source_consumption_commitment()
                                != review.source_consumption_commitment())
                    {
                        return Err(refused(vec![
                            PackageCompilationInputError::BuildHandoffCustodyMismatch {
                                package: dependency_identity,
                            },
                        ]));
                    }
                    if dependency_purpose.is_product()
                        && bundle.target() == occurrence.checked_target
                        && let Some(description) = dependency_position
                            .and_then(|index| self.occurrences.get(index))
                            .and_then(|entry| entry.compilation.component_description.as_ref())
                    {
                        if description.package() != dependency_identity {
                            return Err(refused(vec![
                                PackageCompilationInputError::BuildHandoffCustodyMismatch {
                                    package: dependency_identity,
                                },
                            ]));
                        }
                        component_descriptions.push(description.clone());
                    }
                    dependency_bundles.push(bundle.clone());
                }
            }
        }
        let inputs = inputs
            .with_complete_dependency_build_handoffs(dependency_bundles)
            .and_then(|inputs| {
                inputs.with_independent_component_descriptions(component_descriptions)
            })
            .map_err(refused)?;
        let is_dependency = key != closure.graph().root();
        let build_snapshot = if is_dependency {
            None
        } else {
            self.root_build_snapshot.cloned()
        }
        .unwrap_or_else(|| BuildSnapshotRequest::for_activation(is_dependency));
        Ok((inputs, build_snapshot))
    }

    fn matches_prior_build(
        &self,
        occurrence: &PackageReviewOccurrence<'_>,
        build_snapshot: &BuildSnapshotRequest,
        product: &project_build::PlannedProduct,
        previous: &RetainedOccurrenceCompile,
        review: &CompilerIssuedPackageReview,
    ) -> Result<bool, CompileResolvedPackageReviewsError> {
        let PackageReviewOccurrence {
            position,
            purpose,
            checked_target,
            ..
        } = *occurrence;
        if previous.position != position
            || previous.purpose != purpose
            || previous.build_snapshot != *build_snapshot
        {
            return Ok(false);
        }
        let evaluated = product.evaluated();
        // Source and snapshot identity can match even if this Build's restricted
        // grants, observations, generated source or provider decisions changed.
        Ok(occurrence.resolution == review.resolution()
            && product
                .reviewed_build_requests(checked_target)
                .map_err(|diagnostics| {
                    occurrence.compilation_error(self.execution_profile, diagnostics.into())
                })?
                == review.restricted_build_requests()
            && evaluated.configuration.evaluation_usage == review.build_evaluation_usage()
            && evaluated.configuration.observation_summary.as_ref()
                == review.build_observation_summary()
            && product.reviewed_preparations().map_err(|diagnostics| {
                occurrence.compilation_error(self.execution_profile, diagnostics.into())
            })? == review.preparations()
            && &product
                .build_handoff(checked_target)
                .map_err(|failure| occurrence.compilation_error(self.execution_profile, failure))?
                == review.build_handoff())
    }

    fn retain_occurrence(
        &mut self,
        occurrence: &PackageReviewOccurrence<'_>,
        unanswered_inputs: PackageCompilationInputs,
        build_snapshot: BuildSnapshotRequest,
        completed: CompletedOccurrence,
    ) -> Result<(), CompileResolvedPackageReviewsError> {
        let PackageReviewOccurrence {
            key,
            position,
            purpose,
            ..
        } = *occurrence;
        let CompletedOccurrence {
            review,
            facts: compile,
            policy_bytes: policy_canonical_bytes,
            retained_source,
            retained_product,
        } = completed;
        derive_source_consumption_commitment(&compile.consumed_units, &unanswered_inputs)
            .and_then(|commitment| {
                if commitment != review.source_consumption_commitment() {
                    return Err(vec![Diagnostic::error(
                        "saved review inputs do not match the current package sources",
                    ).with_refusal_kind(diagnostics::PackageRefusalKind::PackageReviewInvalid)]);
                }
                if let Some(handoff_units) = &compile.handoff_consumed_units {
                    let handoff_commitment =
                        derive_source_consumption_commitment(handoff_units, &unanswered_inputs)?;
                    if handoff_commitment != review.handoff_source_consumption_commitment() {
                        return Err(vec![Diagnostic::error(
                            "saved review Build handoff inputs do not match the current package sources",
                        ).with_refusal_kind(diagnostics::PackageRefusalKind::PackageReviewInvalid)]);
                    }
                }
                Ok(())
            })
            .map_err(|diagnostics| {
                CompileResolvedPackageReviewsError::new(
                    crate::review::CompileResolvedPackageReviewCause::SourceConsumptionDrift {
                        package: key.clone(),
                        diagnostics,
                    },
                )
            })?;
        self.retained_policy_canonical_total =
            reserve(self.retained_policy_canonical_total, policy_canonical_bytes).ok_or_else(
                || {
                    CompileResolvedPackageReviewsError::new(
                crate::review::CompileResolvedPackageReviewCause::RetainedPolicyCanonicalBudget {
                    package: key.clone(),
                    maximum_bytes: MAXIMUM_RETAINED_POLICY_CANONICAL_BYTES,
                },
            )
                },
            )?;
        let review_position = self.reviews.len();
        self.review_positions[position][purpose_slot(purpose)] = Some(review_position);
        self.reviews.push(review);
        self.occurrences.push(RetainedOccurrenceCompile {
            position,
            purpose,
            inputs: unanswered_inputs,
            build_snapshot,
            policy_canonical_bytes,
            compilation: compile,
            retained_source,
            retained_product,
        });
        Ok(())
    }

    fn finish_reviews(
        mut self,
    ) -> Result<RetainedPackageReviews, CompileResolvedPackageReviewsError> {
        let root = self.closure.graph().root();
        let Some(root_review_index) = self
            .closure
            .graph()
            .package_position(root)
            .and_then(|pos| self.review_positions[pos][purpose_slot(DependencyPurpose::Product)])
            .filter(|&index| {
                self.reviews.get(index).is_some_and(|review| {
                    &review.key == root && review.build_handoff.purpose().is_product()
                })
            })
        else {
            return Err(CompileResolvedPackageReviewsError::new(
                crate::review::CompileResolvedPackageReviewCause::IdentityMismatch {
                    package: root.clone(),
                },
            )
            .with_source_completion_accounting(self.accounting));
        };
        // Propagate the root Product's service-audit policy across all occurrences
        // in the pass and re-encode any policy whose audit set differed.
        let root_services = self.reviews[root_review_index].policy.service_audits();
        let needs_audit_update = self
            .reviews
            .iter()
            .any(|review| review.policy.service_audits() != root_services);
        if needs_audit_update {
            let mut total = 0;
            let services = root_services.to_vec();
            for (occurrence, review) in self.occurrences.iter_mut().zip(&mut self.reviews) {
                let length = if review.policy.service_audits() != services {
                    review.policy.apply_service_audit_policy(&services);
                    let encoded = match super::review_set::encode_policy(&review.policy) {
                        Ok(encoded) => encoded,
                        Err(error) => {
                            return Err(CompileResolvedPackageReviewsError::new(
                                crate::review::CompileResolvedPackageReviewCause::Encoding {
                                    package: review.key.clone(),
                                    error,
                                },
                            )
                            .with_source_completion_accounting(self.accounting));
                        }
                    };
                    review.policy_rows = encoded.rows;
                    review.policy_commitment = encoded.commitment;
                    encoded.byte_len
                } else {
                    occurrence.policy_canonical_bytes
                };
                let Some(next_total) = reserve(total, length) else {
                    return Err(CompileResolvedPackageReviewsError::new(
                        crate::review::CompileResolvedPackageReviewCause::RetainedPolicyCanonicalBudget {
                            package: review.key.clone(),
                            maximum_bytes: MAXIMUM_RETAINED_POLICY_CANONICAL_BYTES,
                        },
                    )
                    .with_source_completion_accounting(self.accounting));
                };
                total = next_total;
                occurrence.policy_canonical_bytes = length;
            }
            self.retained_policy_canonical_total = total;
        }
        Ok(self.into_retained())
    }

    fn into_retained(self) -> RetainedPackageReviews {
        RetainedPackageReviews {
            reviews: CompilerIssuedPackageReviewSet {
                reviews: self.reviews,
            },
            occurrences: self.occurrences,
            carried: self.carried_occurrences,
            reused_source: self.reused_source_occurrences,
            accounting: self.accounting,
        }
    }
}

fn lookup_consumer_semantic_bindings<'a>(
    groups: &'a [(
        (PackageKey, DependencyPurpose),
        Vec<AcceptedSemanticBinding>,
    )],
    key: &PackageKey,
    purpose: DependencyPurpose,
) -> Option<&'a Vec<AcceptedSemanticBinding>> {
    let ((first_key, first_purpose), first_bindings) = groups.first()?;
    match first_key.cmp(key).then_with(|| first_purpose.cmp(&purpose)) {
        std::cmp::Ordering::Equal => return Some(first_bindings),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = groups.len() - 1;
    if last_index == 0 {
        return None;
    }
    let ((last_key, last_purpose), last_bindings) = &groups[last_index];
    match last_key.cmp(key).then_with(|| last_purpose.cmp(&purpose)) {
        std::cmp::Ordering::Equal => return Some(last_bindings),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return None;
    }
    groups[1..last_index]
        .binary_search_by(|((candidate, candidate_purpose), _)| {
            candidate
                .cmp(key)
                .then_with(|| candidate_purpose.cmp(&purpose))
        })
        .ok()
        .map(|offset| &groups[offset + 1].1)
}

fn contains_required_instance<T: Ord>(instances: &[T], target: T) -> bool {
    let Some(first) = instances.first() else {
        return false;
    };
    match first.cmp(&target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Less => {}
    }
    let last_index = instances.len() - 1;
    if last_index == 0 {
        return false;
    }
    match instances[last_index].cmp(&target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Less => return false,
        std::cmp::Ordering::Greater => {}
    }
    if last_index <= 1 {
        return false;
    }
    instances[1..last_index].binary_search(&target).is_ok()
}
