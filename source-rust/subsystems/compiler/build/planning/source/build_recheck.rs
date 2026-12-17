//! Recheck a Build on its Product's sources, either immediately or in
//! parallel while downstream Products continue.

use super::{PlannedProduct, locate_failure, refusal};
use crate::build_execution::{BuildConstants, BuildSubjectValidation, CompileFailure};
use artifacts::compile_timings::CompileTimings;
use diagnostics::Diagnostic;
use package_compilation::PackageCompilationInputs;
use source_compiler::SourceFrontends;
use source_compiler::compile_time_invocations::SourceCompletionAccounting;
use std::sync::{Arc, Condvar, Mutex, MutexGuard};

/// Self-contained recheck of a Build entry on its Product's sources so constants
/// are verified in the compiled context while downstream work runs in parallel.
#[cfg_attr(not(feature = "legacy-typed-trees"), allow(dead_code))]
pub(super) struct BuildRecheck {
    stage: Result<package_compilation::source_assembly::BuildScopeStageInputs, Vec<Diagnostic>>,
    files: Arc<source_compiler::representations::source_inputs::SourceMap>,
    anonymous_owner: Option<package_compilation::AnonymousSourceCapture>,
    frontends: SourceFrontends,
    host: &'static str,
    inputs: Option<PackageCompilationInputs>,
    declaration: Option<source_admission::RetainedDeclaration>,
    constants: BuildConstants,
    libraries: Arc<[package_compilation::source_imports::SuppliedBuildLibrary]>,
    interpreter_providers: source_compiler::InterpretedProviderSelections,
    subject_validation: BuildSubjectValidation,
    timings: bool,
    /// Token pairing this result with the single Product it validates.
    product: Arc<()>,
}

/// Outcome of one [`BuildRecheck`], valid only for the Product it checked.
pub(super) struct CheckedBuildRecheck {
    product: Arc<()>,
    result: Result<SourceCompletionAccounting, CompileFailure>,
    timings: CompileTimings,
}

impl CheckedBuildRecheck {
    /// Returns `checked` only if present and matching the Product's `owed` token.
    fn owed_to(owed: &Arc<()>, checked: Option<Self>) -> Result<Self, CompileFailure> {
        checked
            .filter(|checked| Arc::ptr_eq(&checked.product, owed))
            .ok_or_else(|| refusal("the Product's Build recheck has no result".into()))
    }
}

impl BuildRecheck {
    pub(super) fn required(evaluated: &super::EvaluatedBuild) -> bool {
        let constants = &evaluated.constants;
        evaluated.subject_validation == BuildSubjectValidation::NeedsOwnerCheck
            || constants.folded_under_providers
            || constants.read.iter().any(|read| {
                read.declaration
                    .as_ref()
                    .is_none_or(|decl| !decl.source().origin.is_toolchain())
            })
    }

    /// Builds a recheck for `product`, or `None` if its Build needs no recheck.
    pub(super) fn owed_by(product: &PlannedProduct) -> Option<(Self, Arc<()>)> {
        let evaluated = &product.evaluated;
        if !Self::required(evaluated) {
            return None;
        }
        let constants = &evaluated.constants;
        let token = Arc::new(());
        let stage = product.source.build_scope_stage_inputs();
        let files = stage
            .as_ref()
            .map(|inputs| Arc::clone(inputs.files()))
            .unwrap_or_else(|_| Arc::clone(&product.source.parsed.files));
        let recheck = Self {
            stage,
            files,
            anonymous_owner: product.source.anonymous_owner.clone(),
            frontends: product.preparation.frontends.clone(),
            host: product.build_profile.target_name(),
            inputs: product.package_inputs.clone(),
            declaration: evaluated
                .configuration
                .selected_build_declaration()
                .cloned(),
            constants: constants.clone(),
            libraries: Arc::clone(&product.supplied_build_libraries),
            interpreter_providers: evaluated.interpreter_providers.clone(),
            subject_validation: evaluated.subject_validation,
            timings: product.timings.is_enabled(),
            product: Arc::clone(&token),
        };
        Some((recheck, token))
    }

    pub(super) fn run(self) -> CheckedBuildRecheck {
        let mut timings = if self.timings {
            CompileTimings::enabled()
        } else {
            CompileTimings::default()
        };
        let product = Arc::clone(&self.product);
        let result = self.check(&mut timings);
        CheckedBuildRecheck {
            product,
            result,
            timings,
        }
    }

    /// Starts this recheck on an idle worker in the invocation's worker budget.
    pub(super) fn start(self) -> PendingRecheck {
        PendingRecheck::start(move || self.run())
    }

    fn check(
        self,
        timings: &mut CompileTimings,
    ) -> Result<SourceCompletionAccounting, CompileFailure> {
        let declaration = self
            .declaration
            .as_ref()
            .ok_or_else(|| refusal("rejoined Build source lost its issued entry".into()))?;
        let build_owner = declaration.source().package_identity;
        let inputs = self
            .inputs
            .as_ref()
            .filter(|inputs| build_owner.is_none_or(|owner| owner == inputs.root()));
        let subject = build_owner.or_else(|| inputs.map(|inputs| inputs.root()));
        let authority = inputs
            .map(|inputs| {
                inputs.declaration_scope(
                    package_compilation::build_declarations::DependencyPurpose::Build,
                )
            })
            .or_else(|| {
                package_compilation::source_imports::SuppliedBuildLibrary::declaration_scope(
                    &self.libraries,
                    subject,
                )
            })
            .map(Arc::new);
        // Recheck only Build-scope sources and attach file/line/column locations.
        let checked = (|| {
            let stage = self.stage?.prepare(timings)?;
            if !self.constants.folded_under_providers
                && self.interpreter_providers.is_empty()
                && self.libraries.is_empty()
            {
                let mut scratch_timings = if timings.is_enabled() {
                    CompileTimings::enabled()
                } else {
                    CompileTimings::default()
                };
                let whole_subject_ok = self.subject_validation == BuildSubjectValidation::EntryOnly
                    || super::check_provisional_subject_via_side_tables(
                        stage.clone(),
                        &mut scratch_timings,
                    )
                    .is_some();
                if whole_subject_ok
                    && let Ok(judgment) = rejoin_build_stage_via_side_tables(
                        stage.clone(),
                        subject,
                        declaration,
                        &mut scratch_timings,
                    )
                    && judgment
                        .invocation
                        .evaluated_constants
                        .iter()
                        .all(|read| read.value.is_some())
                {
                    let current_constants = BuildConstants {
                        folded_under_providers: false,
                        read: judgment.invocation.evaluated_constants.clone(),
                    };
                    if let Ok(accounting) =
                        crate::build_execution::settle_rejoined_build_slice_from_side_tables(
                            &self.constants,
                            &current_constants,
                            &judgment.invocation,
                            self.subject_validation,
                        )
                    {
                        timings.extend(&scratch_timings);
                        return Ok(accounting);
                    }
                }
            }
            #[cfg(feature = "legacy-typed-trees")]
            {
                let (typed, entry) = stage.rejoin_build_entry(
                    &self.frontends,
                    self.host,
                    authority,
                    subject,
                    declaration,
                    source_compiler::BuildSourceCheck {
                        providers: &self.interpreter_providers,
                        check_entry_file: self.subject_validation
                            != BuildSubjectValidation::EntryOnly,
                    },
                    timings,
                )?;
                crate::build_execution::settle_rejoined_build_slice(
                    &self.constants,
                    &self.interpreter_providers,
                    &typed,
                    entry,
                    inputs,
                    self.anonymous_owner.as_ref(),
                    &self.libraries,
                    self.subject_validation,
                    timings,
                )
            }
            #[cfg(not(feature = "legacy-typed-trees"))]
            {
                let _ = (authority, subject, declaration);
                Err(CompileFailure::Diagnostics(vec![
                    diagnostics::Diagnostic::error(
                        "side-table Build rejoin failed and legacy TypedTrees fallback is disabled",
                    )
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
                ]))
            }
        })();
        checked.map_err(|failure| locate_failure(failure, &self.files, inputs))
    }
}

type RecheckJob = Box<dyn FnOnce() -> CheckedBuildRecheck + Send>;

enum RecheckState {
    /// No thread has claimed the check yet.
    Waiting(RecheckJob),
    Running,
    Finished(std::thread::Result<CheckedBuildRecheck>),
    /// The result was taken, or the check was dropped before it started.
    Spent,
}

/// Shared slot between a background worker and the waiting thread. Whichever
/// claims it first runs it, avoiding deadlock and skipping dropped rechecks.
struct RecheckSlot {
    state: Mutex<RecheckState>,
    finished: Condvar,
}

impl RecheckSlot {
    fn state(&self) -> MutexGuard<'_, RecheckState> {
        // The check runs outside the lock, so a poisoned lock holds a
        // complete state.
        self.state
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    fn claim(&self) -> Option<RecheckJob> {
        let mut state = self.state();
        if !matches!(*state, RecheckState::Waiting(_)) {
            return None;
        }
        match std::mem::replace(&mut *state, RecheckState::Running) {
            RecheckState::Waiting(job) => Some(job),
            _ => None,
        }
    }

    fn run(&self, job: RecheckJob) {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(job));
        *self.state() = RecheckState::Finished(result);
        self.finished.notify_all();
    }

    fn run_if_waiting(&self) {
        if let Some(job) = self.claim() {
            self.run(job);
        }
    }
}

/// A Build recheck that may still be running. [`Self::join`] waits for it,
/// running it on the calling thread if no worker has started it.
pub(super) struct PendingRecheck(Option<Arc<RecheckSlot>>);

impl PendingRecheck {
    fn start(job: impl FnOnce() -> CheckedBuildRecheck + Send + 'static) -> Self {
        let slot = Arc::new(RecheckSlot {
            state: Mutex::new(RecheckState::Waiting(Box::new(job))),
            finished: Condvar::new(),
        });
        // Off a budget worker no long-lived pool exists to run the check, so
        // it runs when its result is needed.
        if worker_budget::on_budget_worker() {
            let shared = Arc::clone(&slot);
            worker_budget::spawn(move || shared.run_if_waiting());
        }
        Self(Some(slot))
    }

    /// The recheck's result. A panic inside the check resumes here.
    fn join(mut self) -> Option<CheckedBuildRecheck> {
        let slot = self.0.take()?;
        let mut state = slot.state();
        if matches!(*state, RecheckState::Waiting(_)) {
            let job = match std::mem::replace(&mut *state, RecheckState::Spent) {
                RecheckState::Waiting(job) => job,
                _ => unreachable!("matched Waiting state"),
            };
            drop(state);
            return Some(job());
        }
        while matches!(*state, RecheckState::Running) {
            state = slot
                .finished
                .wait(state)
                .unwrap_or_else(|poisoned| poisoned.into_inner());
        }
        match std::mem::replace(&mut *state, RecheckState::Spent) {
            RecheckState::Finished(Ok(checked)) => Some(checked),
            RecheckState::Finished(Err(panic)) => {
                drop(state);
                std::panic::resume_unwind(panic)
            }
            _ => None,
        }
    }
}

impl Drop for PendingRecheck {
    /// A recheck whose Product was abandoned is not started; one already
    /// running finishes on its worker and its result is discarded.
    fn drop(&mut self) {
        let Some(slot) = self.0.take() else {
            return;
        };
        let mut state = slot.state();
        if matches!(*state, RecheckState::Waiting(_)) {
            *state = RecheckState::Spent;
        }
    }
}

impl PlannedProduct {
    /// Applies a completed recheck to this Product, refusing missing or mismatched results.
    pub(super) fn settle_recheck(
        mut self,
        owed: Option<Arc<()>>,
        checked: Option<CheckedBuildRecheck>,
    ) -> Result<Self, CompileFailure> {
        let Some(owed) = owed else {
            return Ok(self);
        };
        let checked = CheckedBuildRecheck::owed_to(&owed, checked)?;
        self.timings.extend(&checked.timings);
        let spent = checked.result?;
        self.evaluated.source_completion_accounting.append(spent);
        if self.evaluated.subject_validation == BuildSubjectValidation::NeedsOwnerCheck {
            self.evaluated.subject_validation = BuildSubjectValidation::Checked;
        }
        Ok(self)
    }
}

/// Dependency Product with an in-flight Build recheck; callers may read its
/// handoff before [`Self::settle`] waits for the recheck to pass.
pub struct PendingProduct {
    product: PlannedProduct,
    owed: Option<(Arc<()>, PendingRecheck)>,
}

impl PendingProduct {
    pub(super) fn new(product: PlannedProduct, owed: Option<(Arc<()>, PendingRecheck)>) -> Self {
        Self { product, owed }
    }

    /// The Build handoff of this Product for `profile`. It reads nothing the
    /// recheck produces.
    pub fn build_handoff(
        &self,
        profile: target::TargetProfile,
    ) -> Result<package_compilation::PackageBuildHandoff, CompileFailure> {
        self.product.build_handoff(profile)
    }

    /// Like [`Self::build_handoff`], recording resolution and handoff timings.
    pub fn build_handoff_with_timings(
        &self,
        profile: target::TargetProfile,
        timings: &mut CompileTimings,
    ) -> Result<package_compilation::PackageBuildHandoff, CompileFailure> {
        self.product.build_handoff_with_timings(profile, timings)
    }

    /// Waits for the recheck and returns the Product if it passed.
    pub fn settle(self) -> Result<PlannedProduct, CompileFailure> {
        let (owed, checked) = match self.owed {
            Some((token, pending)) => (Some(token), pending.join()),
            None => (None, None),
        };
        self.product.settle_recheck(owed, checked)
    }

    /// Releases the Product to `omega --check` while its Build recheck runs in
    /// parallel. The caller must settle the returned [`OwedBuildRecheck`] before
    /// reporting results; a failed recheck overrides the Product's result and
    /// validates the recheck's own timings and charges.
    pub fn release_for_check(self) -> (PlannedProduct, Option<OwedBuildRecheck>) {
        let owed = self
            .owed
            .map(|(token, pending)| OwedBuildRecheck { token, pending });
        (self.product, owed)
    }
}

/// The Build recheck of a Product released by [`PendingProduct::release_for_check`].
#[must_use = "a refused Build recheck refuses the Product it checked"]
pub struct OwedBuildRecheck {
    token: Arc<()>,
    pending: PendingRecheck,
}

impl OwedBuildRecheck {
    /// Waits for the recheck, validates its charges, and returns its measured timings.
    pub fn settle(self) -> Result<CompileTimings, CompileFailure> {
        let checked = CheckedBuildRecheck::owed_to(&self.token, self.pending.join())?;
        checked.result?.validate_charges().map_err(|reason| {
            CompileFailure::from(vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ])
        })?;
        Ok(checked.timings)
    }
}

/// Rejoin and judge an eligible standalone Build stage directly over frozen
/// `SyntaxTrees` and Stage 02–07 additive side-tables without constructing
/// legacy `TypedTrees`.
pub fn rejoin_build_stage_via_side_tables(
    stage: source_compiler::BuildStageSource,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    declaration: &source_admission::RetainedDeclaration,
    timings: &mut CompileTimings,
) -> Result<source_compiler::SideTableBuildJudgment, CompileFailure> {
    let (interval, entry_item) =
        stage.rejoin_build_entry_side_table(subject, declaration, timings)?;
    interval
        .judge_and_publish_with_timings(
            entry_item,
            terminal_codec::TerminalPublication::Invocation,
            timings,
        )
        .map_err(Into::into)
}

/// Runs `body` on the invocation's worker budget so spawned rechecks use
/// budgeted workers rather than small-stack threads.
pub fn with_build_rechecks<R: Send>(body: impl FnOnce() -> R + Send) -> R {
    worker_budget::within_budget(body)
}

/// Returns true if a spawned recheck can outlive the caller (already on the
/// worker budget; otherwise `with_build_rechecks` must wait before returning).
pub fn rechecks_outlive_caller() -> bool {
    worker_budget::on_budget_worker()
}

#[cfg(test)]
mod tests {
    use super::{CheckedBuildRecheck, PendingRecheck};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};

    fn passed(product: &Arc<()>) -> CheckedBuildRecheck {
        CheckedBuildRecheck {
            product: Arc::clone(product),
            result: Ok(Default::default()),
            timings: Default::default(),
        }
    }

    /// Rejects missing results and results produced for another Product.
    #[test]
    fn a_recheck_result_settles_only_the_product_that_owes_it() {
        let [first, second] = [Arc::new(()), Arc::new(())];
        let owner = Arc::clone(&first);
        let checked = PendingRecheck::start(move || passed(&owner)).join();
        assert!(CheckedBuildRecheck::owed_to(&second, checked).is_err());
        let owner = Arc::clone(&first);
        let checked = PendingRecheck::start(move || passed(&owner)).join();
        assert!(CheckedBuildRecheck::owed_to(&first, checked).is_ok());
        // A missing result is refused.
        assert!(CheckedBuildRecheck::owed_to(&first, None).is_err());
    }

    /// Preserves a recheck failure when settling the Product.
    #[test]
    fn a_refused_recheck_refuses_its_product() {
        let product = Arc::new(());
        let owner = Arc::clone(&product);
        let checked = PendingRecheck::start(move || CheckedBuildRecheck {
            result: Err(super::refusal("recheck refused".into())),
            ..passed(&owner)
        })
        .join();
        let settled = CheckedBuildRecheck::owed_to(&product, checked).unwrap();
        let refusal = settled.result.unwrap_err().into_diagnostics();
        assert_eq!(
            refusal[0].message,
            "Build activation failed: recheck refused"
        );
    }

    /// Runs unclaimed rechecks on the waiting thread and never runs them twice.
    #[test]
    fn the_waiting_thread_runs_a_recheck_no_worker_started() {
        let budget = worker_budget::ExecutionBudget::with_workers(1).unwrap();
        let runs = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let checked = budget.run(|| {
            let product = Arc::new(());
            let counted = Arc::clone(&runs);
            let owner = Arc::clone(&product);
            // The only worker is this thread, so the spawned job cannot start
            // before `join`.
            let pending = PendingRecheck::start(move || {
                counted.fetch_add(1, Ordering::SeqCst);
                passed(&owner)
            });
            CheckedBuildRecheck::owed_to(&product, pending.join()).is_ok()
        });
        // Running another operation lets the worker reach the queued job,
        // which finds the check already claimed.
        budget.run(|| ());
        assert!(checked);
        assert_eq!(runs.load(Ordering::SeqCst), 1);
    }

    /// Skips unstarted rechecks once dropped.
    #[test]
    fn a_dropped_recheck_that_never_started_never_runs() {
        let ran = Arc::new(AtomicBool::new(false));
        let observed = Arc::clone(&ran);
        let product = Arc::new(());
        drop(PendingRecheck::start(move || {
            observed.store(true, Ordering::SeqCst);
            passed(&product)
        }));
        assert!(!ran.load(Ordering::SeqCst));
    }

    /// Settles a released Product only with its own result and preserves failures.
    #[test]
    fn a_released_products_recheck_settles_only_with_its_own_result() {
        let owed = |token: &Arc<()>, made_for: &Arc<()>, refused: bool| {
            let made_for = Arc::clone(made_for);
            super::OwedBuildRecheck {
                token: Arc::clone(token),
                pending: PendingRecheck::start(move || CheckedBuildRecheck {
                    result: if refused {
                        Err(super::refusal("recheck refused".into()))
                    } else {
                        Ok(Default::default())
                    },
                    ..passed(&made_for)
                }),
            }
        };
        let [product, other] = [Arc::new(()), Arc::new(())];
        assert!(owed(&product, &product, false).settle().is_ok());
        assert!(owed(&product, &other, false).settle().is_err());
        let refusal = owed(&product, &product, true)
            .settle()
            .unwrap_err()
            .into_diagnostics();
        assert_eq!(
            refusal[0].message,
            "Build activation failed: recheck refused"
        );
    }

    /// Re-raises panics from the recheck on the waiting thread.
    #[test]
    fn a_panicking_recheck_panics_where_it_is_awaited() {
        let pending = PendingRecheck::start(|| panic!("recheck panicked"));
        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| pending.join()));
        assert!(unwound.is_err());
    }
}

#[doc(hidden)]
pub mod test_support {
    use super::{BuildRecheck, CheckedBuildRecheck, PlannedProduct};
    use crate::ReturnedPlanningStage;
    use crate::build_execution::{BuildSubjectValidation, CompileFailure};
    use package_compilation::PackageCompilationInputs;
    use std::path::PathBuf;
    use std::sync::Arc;

    pub struct RecheckHandle(BuildRecheck);
    pub struct CheckedHandle(CheckedBuildRecheck);

    impl RecheckHandle {
        pub fn has_product_scope_files(&self) -> bool {
            self.0
                .files
                .selected_files()
                .any(|file| file.dependency_scope == source_provenance::DependencyScope::Product)
        }

        pub fn contains_path(&self, path: &std::path::Path) -> bool {
            let expected = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
            self.0
                .files
                .selected_files()
                .any(|file| file.path == expected)
        }

        pub fn run(self) -> CheckedHandle {
            CheckedHandle(self.0.run())
        }
    }

    impl CheckedHandle {
        pub fn into_result(self) -> Result<(), CompileFailure> {
            self.0.result.map(|_| ())
        }
    }

    pub fn complete_unchecked(
        returned: ReturnedPlanningStage,
        inputs: &PackageCompilationInputs,
    ) -> PlannedProduct {
        let (source, evaluated) = returned.complete_activation(Some(inputs)).unwrap();
        source
            .open_unchecked(evaluated, Some(inputs), false)
            .unwrap()
    }

    pub fn subject_validation(product: &PlannedProduct) -> BuildSubjectValidation {
        product.evaluated.subject_validation
    }

    pub fn constants_read_len(product: &PlannedProduct) -> usize {
        product.evaluated.constants.read.len()
    }

    pub fn constants_read_debug(product: &PlannedProduct) -> String {
        format!("{:?}", product.evaluated.constants.read)
    }

    pub fn swap_first_constant_value_with_second(product: &mut PlannedProduct) {
        let mismatched_value = product.evaluated.constants.read[1].value.clone();
        product.evaluated.constants.read[0].value = mismatched_value;
    }

    pub fn has_product_scope_files(product: &PlannedProduct) -> bool {
        product
            .source
            .parsed
            .files
            .selected_files()
            .any(|file| file.dependency_scope == source_provenance::DependencyScope::Product)
    }

    pub fn owed_recheck(product: &PlannedProduct) -> Option<(RecheckHandle, Arc<()>)> {
        BuildRecheck::owed_by(product).map(|(recheck, token)| (RecheckHandle(recheck), token))
    }

    pub fn settle_recheck(
        product: PlannedProduct,
        token: Arc<()>,
        checked: CheckedHandle,
    ) -> Result<PlannedProduct, CompileFailure> {
        product.settle_recheck(Some(token), Some(checked.0))
    }

    pub fn canonical_path(path: &std::path::Path) -> PathBuf {
        path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
    }
}
