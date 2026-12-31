#![deny(clippy::wildcard_enum_match_arm)]
// Holds Stage 06's checker-accepted `Elaboration`, per-obligation proof seals,
// optional Psi optimization record, and opt-in semantic fact accounting rows,
// and prepares them for Stage 07 publication.
//
// Construction of `CheckedProgram` and `CheckedPublication` requires a
// `CheckerIssuer` token from the sibling `issuer` module. When Stage 07 calls
// `prepare_publication` (or `prepare_build_invocation` for Build dependency
// waits), we:
// 1. Validate that the closure is concrete and publishable — no installation
//    reach refinement, no abstract/generic check-form leftovers, no static
//    value parameters or rigid values, no undeclared machines, and valid
//    activation storage.
// 2. Withhold unpublishable `ensures` clauses that reference `ClauseOperand::Construction`
//    (dropping a guarantee only publishes less; `requires` are never dropped),
//    recording any withheld guarantees when opt-in accounting is active.
// 3. Close the `TerminalModule`, run preparation/wait/inventory admission, and
//    retain the `EvidenceSeals` beside the closed module inside
//    `CheckedPublicationModule`.

// Scope boundary: `CheckedProgram` is read-only downstream of Stage 06;
// `./target/release/xtask check-boundary` enforces that only Stage 06 can import
// `CheckerIssuer`. Package-review inventories cannot be published as executable
// programs or invocation code, and executed Psi optimizations cannot be
// published through the invocation path because they require a portable
// optimization record.
#![forbid(unsafe_code)]

pub mod checked_facts;
#[path = "issuer/issuer.rs"]
pub mod issuer;

pub use checked_facts::{
    CheckedFact, CheckedFactTransport, CheckedSemanticFacts, MachineBoundaryAccounting,
    UnresolvedCheckedFact, UnresolvedFactReason, WithheldGuaranteeFact,
};
pub use terminal_check_tables::mathematics::CheckedNamedMathematicalExports;

use crate::issuer::CheckerIssuer;
use semantic_vocabulary::{FactTransportValidationError, MachineId};
use std::sync::Arc;
use terminal_check_tables::compilation::CompilationForPublication;
use terminal_check_tables::program::Elaboration;
pub use terminal_check_tables::program::PublicationPurpose;
use terminal_codec::{CanonicalTerminalArtifact, EvidenceSealList, ObligationEvidenceSeal};

/// Root lowered program accepted by Stage 06, paired with one proof seal per
/// checked operation, optional opt-in semantic fact accounting rows, and any
/// rechecked optimization record.
///
/// Only Stage 06 can construct one; downstream stages have read-only access.
#[derive(Debug)]
pub struct CheckedProgram {
    elaboration: Elaboration,
    seals: EvidenceSealList, // One proof seal per checked operation in `elaboration`.
    optimization: Option<terminal_codec::PendingOptimization>, // Present only when Psi optimizations ran and were rechecked.
    semantic_facts: Option<Arc<CheckedSemanticFacts>>, // `None` in default compilation; populated only under opt-in accounting.
    named_mathematical_exports: Option<Arc<CheckedNamedMathematicalExports>>, // `None` unless the Build selected named mathematical exports.
    published: Option<terminal_codec::ClosedTerminalModule>, // Identity source after moving the module into publication.
    tables_validated: bool, // True once `validate_rigid_values` succeeded and `CheckTables` were released.
    guarantees_withheld: bool, // True once unpublishable `ensures` clauses were withheld on `elaboration.module`.
    cached_wire: std::sync::OnceLock<(
        Box<[u8]>,
        terminal_codec::ClosedTypeCatalog,
        terminal_psi::TerminalPsiIdentity,
    )>, // Pre-encoded canonical wire bytes cached when `canonical_identity` runs before publication.
    cached_identity: std::sync::OnceLock<terminal_psi::TerminalPsiIdentity>, // Cached canonical identity of `elaboration.module`.
}

/// Inputs produced by Stage 06 when wrapping a checker-accepted program.
pub struct CheckedProgramJudgment {
    pub elaboration: Elaboration,
    pub seals: EvidenceSealList,
    pub optimization: Option<terminal_codec::PendingOptimization>,
    pub semantic_facts: Option<Arc<CheckedSemanticFacts>>,
    pub named_mathematical_exports: Option<Arc<CheckedNamedMathematicalExports>>,
}

impl CheckedProgram {
    /// Wraps a checker-accepted program. Only Stage 06 can supply `CheckerIssuer`,
    /// enforced by `./target/release/xtask check-boundary`.
    pub fn from_judgment(
        _issuer: CheckerIssuer,
        judgment: CheckedProgramJudgment,
    ) -> Result<Self, terminal_codec::CodecError> {
        let CheckedProgramJudgment {
            elaboration,
            seals,
            optimization,
            semantic_facts,
            named_mathematical_exports,
        } = judgment;
        Ok(Self {
            elaboration,
            seals,
            optimization,
            semantic_facts,
            named_mathematical_exports,
            published: None,
            tables_validated: false,
            guarantees_withheld: false,
            cached_wire: Default::default(),
            cached_identity: Default::default(),
        })
    }

    /// Returns the checked `TerminalModule`, reading from `published` once
    /// ownership moved into `ClosedTerminalModule` (zero-clone handoff).
    pub fn module(&self) -> &terminal_psi::TerminalModule {
        match &self.published {
            Some(closed) => closed.module(),
            None => &self.elaboration.module,
        }
    }

    /// Returns the canonical `TerminalPsiIdentity` of `self.elaboration().module`,
    /// using the shared closed module after ownership transfer.
    pub fn canonical_identity(
        &self,
    ) -> Result<terminal_psi::TerminalPsiIdentity, terminal_codec::CodecError> {
        if let Some(closed) = &self.published {
            return Ok(closed.identity());
        }
        if let Some((_, _, identity)) = self.cached_wire.get() {
            return Ok(*identity);
        }
        if let Some(&identity) = self.cached_identity.get() {
            return Ok(identity);
        }
        if self.optimization.is_some() || self.guarantees_withheld {
            let (bytes, types) =
                terminal_codec::sealing::encode_closed_execution_module(&self.elaboration.module)?;
            let identity = terminal_psi::TerminalPsiIdentity {
                vocabulary_marker: self.elaboration.module.vocabulary_marker,
                program_fingerprint: terminal_codec::sealing::encoded_fingerprint(
                    &self.elaboration.module,
                    &bytes,
                ),
            };
            let _ = self
                .cached_wire
                .set((bytes.into_boxed_slice(), types, identity));
            return Ok(identity);
        }
        let identity = terminal_codec::terminal_psi_identity(&self.elaboration.module)?;
        let _ = self.cached_identity.set(identity);
        Ok(identity)
    }

    pub fn elaboration(&self) -> &Elaboration {
        &self.elaboration
    }

    pub fn optimization(&self) -> Option<&terminal_codec::PendingOptimization> {
        self.optimization.as_ref()
    }

    pub fn semantic_facts(&self) -> Option<&Arc<CheckedSemanticFacts>> {
        self.semantic_facts.as_ref()
    }

    pub fn named_mathematical_exports(&self) -> Option<&Arc<CheckedNamedMathematicalExports>> {
        self.named_mathematical_exports.as_ref()
    }

    pub fn prepare_publication(&self) -> Result<CheckedPublicationModule, PublicationError> {
        self.prepare_for(self.elaboration.purpose)
    }

    /// Validates that no rigid values remain in `elaboration.tables` and
    /// immediately releases Stage 06 `CheckTables` before dependency admission
    /// and Stage 07 sealing. For unoptimized portable programs, also withholds
    /// unpublishable `ensures` clauses now so `canonical_identity()` matches
    /// the final published identity without rehydrating the module later.
    ///
    /// Returns `Ok(true)` when `canonical_identity()` already reflects the
    /// exact final published module identity (safe for pre-emit admission).
    pub fn prepare_for_portable_admission(&mut self) -> Result<bool, PublicationError> {
        if !self.tables_validated {
            validate_rigid_values(&self.elaboration)?;
            self.tables_validated = true;
            drop_check_tables(&mut self.elaboration);
        }
        if self.published.is_none()
            && self.elaboration.purpose == PublicationPurpose::Program
            && self.optimization.is_none()
            && !self.guarantees_withheld
        {
            let (withheld, any_withheld) = withhold_unpublishable_guarantees(
                &mut self.elaboration.module,
                self.semantic_facts.is_some(),
            );
            if !withheld.is_empty()
                && let Some(existing) = self.semantic_facts.as_ref()
            {
                let mut combined = existing.as_ref().clone();
                combined.withheld_guarantees.extend(withheld);
                combined.sort_by_machine();
                self.semantic_facts = Some(Arc::new(combined));
            }
            if any_withheld {
                self.cached_identity = Default::default();
                self.cached_wire = Default::default();
            }
            self.guarantees_withheld = true;
        }
        Ok(self.published.is_some() || self.optimization.is_some() || self.guarantees_withheld)
    }

    /// Moves the checked module directly into publication, streaming portable
    /// publications straight into canonical Format 332 wire bytes so unpacked
    /// `TerminalModule` bodies can be released on export. Deployment keeps the
    /// checked module for native compilation. When
    /// `compact_remainder` is true on a portable `Program`, also drops heavy
    /// source-map/name/conformance tables from `self.elaboration` while
    /// retaining compact machine/boundary/supplied indices for summaries.
    pub fn prepare_publication_owned(
        mut self,
        kind: terminal_codec::TerminalPublication,
        compact_remainder: bool,
        consumer: terminal_codec::PublicationUse,
    ) -> Result<(CheckedPublicationModule, Self), PublicationError> {
        let purpose = self.elaboration.purpose;
        if self.elaboration.purpose == PublicationPurpose::PackageReview
            && purpose != self.elaboration.purpose
        {
            return Err(PublicationError::Semantic(
                "a reviewed inventory cannot be published as a program".into(),
            ));
        }
        validate_with_tables(&self.elaboration, self.module(), !self.tables_validated)?;
        let lowered_instructions = self.elaboration.lowered_instruction_count();
        let request = FinalizePublicationRequest {
            purpose,
            waits: &[],
            optimization: self.optimization.as_ref(),
            semantic_facts: self.semantic_facts.as_ref(),
            named_mathematical_exports: self.named_mathematical_exports.as_ref(),
            lowered_instructions,
        };
        let (prepared, semantic_facts) = if let Some(published) = self.published.take() {
            finish_closed_publication(
                request,
                published,
                self.seals.clone(),
                self.semantic_facts.clone(),
            )?
        } else {
            let mut module = std::mem::replace(
                &mut self.elaboration.module,
                terminal_psi::TerminalModule::declarations(),
            );
            let pre_encoded = self.cached_wire.take();
            match (kind, purpose) {
                (terminal_codec::TerminalPublication::Portable, PublicationPurpose::Program) => {
                    if let Some((bytes, types, identity)) = pre_encoded {
                        let closed =
                            terminal_codec::ClosedTerminalModule::for_pre_encoded_publication(
                                module,
                                bytes.into_vec(),
                                types,
                                identity,
                                consumer,
                            );
                        finish_closed_publication(
                            request,
                            closed,
                            self.seals.clone(),
                            self.semantic_facts.clone(),
                        )?
                    } else {
                        let (withheld, _) =
                            if self.optimization.is_some() || self.guarantees_withheld {
                                (Vec::new(), false)
                            } else {
                                withhold_unpublishable_guarantees(
                                    &mut module,
                                    self.semantic_facts.is_some(),
                                )
                            };
                        let semantic_facts =
                            match (self.semantic_facts.as_ref(), withheld.is_empty()) {
                                (None, _) => None,
                                (Some(existing), true) => Some(Arc::clone(existing)),
                                (Some(existing), false) => {
                                    let mut combined = existing.as_ref().clone();
                                    combined.withheld_guarantees.extend(withheld);
                                    combined.sort_by_machine();
                                    Some(Arc::new(combined))
                                }
                            };
                        let closed = terminal_codec::ClosedTerminalModule::for_publication(module)
                            .map_err(PublicationError::Seals)?;
                        finish_closed_publication(
                            request,
                            closed,
                            self.seals.clone(),
                            semantic_facts,
                        )?
                    }
                }
                (
                    terminal_codec::TerminalPublication::Portable,
                    PublicationPurpose::PackageReview,
                )
                | (terminal_codec::TerminalPublication::Invocation, _)
                | (terminal_codec::TerminalPublication::LayoutPolicyInvocation, _) => {
                    finalize_publication_module(request, module, self.seals.clone())?
                }
            }
        };
        // Proof checking and publication sealing have finished; release the
        // per-machine `CheckTables` and `seals` from the summary remainder so
        // downstream publication and native stages never retain them.
        self.tables_validated = true;
        drop_check_tables(&mut self.elaboration);
        let seals = std::mem::take(&mut self.seals);
        drop(seals);
        if compact_remainder
            && kind == terminal_codec::TerminalPublication::Portable
            && purpose == PublicationPurpose::Program
        {
            compact_portable_elaboration(&mut self.elaboration);
        }
        self.published = Some(prepared.module.clone());
        self.semantic_facts = semantic_facts;
        Ok((prepared, self))
    }

    pub fn prepare_for(
        &self,
        purpose: PublicationPurpose,
    ) -> Result<CheckedPublicationModule, PublicationError> {
        self.prepare_with_waits(purpose, &[])
    }

    /// The source compiler issues the dependency requests for this Build.
    /// Ordinary programs and package inventories carry no such authority.
    pub fn prepare_build_invocation(
        &self,
        waits: &[terminal_codec::BuildTransfer],
    ) -> Result<CheckedPublicationModule, PublicationError> {
        self.prepare_with_waits(PublicationPurpose::Program, waits)
    }

    fn prepare_with_waits(
        &self,
        purpose: PublicationPurpose,
        waits: &[terminal_codec::BuildTransfer],
    ) -> Result<CheckedPublicationModule, PublicationError> {
        if let Some(published) = &self.published {
            if self.elaboration.purpose == PublicationPurpose::PackageReview
                && purpose != self.elaboration.purpose
            {
                return Err(PublicationError::Semantic(
                    "a reviewed inventory cannot be published as a program".into(),
                ));
            }
            validate_with_tables(
                &self.elaboration,
                published.module(),
                !self.tables_validated,
            )?;
            return finish_closed_publication(
                FinalizePublicationRequest {
                    purpose,
                    waits,
                    optimization: self.optimization.as_ref(),
                    semantic_facts: self.semantic_facts.as_ref(),
                    named_mathematical_exports: self.named_mathematical_exports.as_ref(),
                    lowered_instructions: self.elaboration.lowered_instruction_count(),
                },
                published.clone(),
                self.seals.clone(),
                self.semantic_facts.clone(),
            )
            .map(|(prepared, _)| prepared);
        }
        prepare(
            purpose,
            waits,
            &self.elaboration,
            self.seals.clone(),
            self.optimization.as_ref(),
            self.semantic_facts.as_ref(),
            self.named_mathematical_exports.as_ref(),
        )
    }

    /// Opt-in Stage 06 -> Stage 07 boundary accounting against an actually
    /// published `CanonicalTerminalArtifact`.
    pub fn account_publication_boundary(
        &self,
        published: &CanonicalTerminalArtifact,
    ) -> Result<Vec<MachineBoundaryAccounting>, Vec<FactTransportValidationError>> {
        let Some(existing) = &self.semantic_facts else {
            return CheckedSemanticFacts::default().account_publication_boundary(published);
        };
        let withheld = collect_unpublishable_guarantees(self.module());
        if withheld.is_empty() {
            return existing.account_publication_boundary(published);
        }
        let mut combined = existing.as_ref().clone();
        combined.withheld_guarantees.extend(withheld);
        combined.sort_by_machine();
        combined.account_publication_boundary(published)
    }
}

impl Drop for CheckedProgram {
    fn drop(&mut self) {
        if worker_budget::current_workers() <= 1
            || (self.elaboration.module.machines.len() < 64
                && self.elaboration.tables.machines.len() < 64)
        {
            return;
        }
        use worker_budget::prelude::*;
        let machines = std::mem::take(&mut self.elaboration.module.machines);
        let tables = std::mem::take(&mut self.elaboration.tables.machines).into_values();
        // Run the parallel drops sequentially to avoid nested rayon contention
        // and mimalloc cross-thread free thrashing.
        machines.into_par_iter().with_max_len(16).for_each(drop);
        tables.into_par_iter().with_max_len(16).for_each(drop);
    }
}

/// Builds a publication module directly from Stage 06's checked closure and
/// seals. Used by checker tests; other callers use `CheckedProgram`.
pub fn prepare_accepted_publication(
    _issuer: CheckerIssuer,
    elaboration: &Elaboration,
    seals: &[ObligationEvidenceSeal],
    optimization: Option<&terminal_codec::PendingOptimization>,
) -> Result<CheckedPublicationModule, PublicationError> {
    prepare(
        PublicationPurpose::Program,
        &[],
        elaboration,
        EvidenceSealList::new(seals.to_vec()),
        optimization,
        None,
        None,
    )
}

/// Stage 06's verdict for one lowered compilation, typed by `Input` so results
/// from different lowering pipelines cannot be mixed.
pub struct CheckedPublication<Input: CompilationForPublication> {
    source: Input::Source,
    program: Arc<CheckedProgram>,
    // Checked generic templates and conformance proofs; not directly executable.
    further_forms: Arc<[Arc<Elaboration>]>,
}

impl<Input: CompilationForPublication> CheckedPublication<Input> {
    /// Pairs `Input::Source` with its accepted `CheckedProgram` and checked
    /// generic/conformance forms (`further_forms`). Restricted to Stage 06.
    pub fn from_judgment(
        _issuer: CheckerIssuer,
        source: Input::Source,
        program: Arc<CheckedProgram>,
        further_forms: Arc<[Arc<Elaboration>]>,
    ) -> Self {
        Self {
            source,
            program,
            further_forms,
        }
    }

    /// Unpacks the source, accepted root program, and auxiliary checked forms.
    pub fn into_source_and_program(
        self,
    ) -> (Input::Source, Arc<CheckedProgram>, Arc<[Arc<Elaboration>]>) {
        (self.source, self.program, self.further_forms)
    }

    pub fn program(&self) -> &Arc<CheckedProgram> {
        &self.program
    }

    pub fn checked_instruction_count(&self) -> u64 {
        let mut total = self
            .program
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.blocks.iter())
            .fold(0u64, |total, block| {
                total.saturating_add(block.operations.len() as u64 + 1)
            });
        for form in self.further_forms.iter() {
            total = total.saturating_add(form.lowered_instruction_count());
        }
        total
    }

    pub fn obligation_count(&self) -> u64 {
        let mut total = self.program.elaboration.obligation_count();
        for form in self.further_forms.iter() {
            total = total.saturating_add(form.obligation_count());
        }
        total
    }
}

/// Why an accepted closure could not be published.
#[derive(Debug)]
pub enum PublicationError {
    /// Conditional installation refinement is a proof check, not runnable code.
    InstallationReachRefinement,
    /// Closure still contains unspecialized generic or abstract items and cannot
    /// be published as an executable program.
    GenericCheckForm(Box<str>),
    /// Machine lacks a declaration identity (`Elaboration::undeclared`).
    /// product.md: "Source-produced machine bodies retain a portable checked declaration identity".
    Undeclared(MachineId, &'static str),
    /// Module fails a Terminal Psi semantic validation check.
    Semantic(Box<str>),
    Artifact(terminal_codec::CanonicalTerminalArtifactError),
    Seals(terminal_codec::CodecError),
}

/// Closed Terminal Psi module, proof seals, and preserved Stage 06 semantic
/// facts ready for publication, with no retained typed trees or checker tables.
pub struct CheckedPublicationModule {
    purpose: PublicationPurpose, // Guards `publish_invocation` against package-review inventories.
    module: terminal_codec::ClosedTerminalModule,
    optimization: Option<terminal_codec::PendingOptimization>,
    seals: terminal_codec::DeferredEvidence,
    semantic_facts: Option<Arc<CheckedSemanticFacts>>,
    named_mathematical_exports: Option<Arc<CheckedNamedMathematicalExports>>,
    lowered_instructions: u64,
}

impl CheckedPublicationModule {
    pub fn module(&self) -> &terminal_psi::TerminalModule {
        self.module.module()
    }

    pub fn lowered_instruction_count(&self) -> u64 {
        self.lowered_instructions
    }

    pub fn semantic_facts(&self) -> Option<&Arc<CheckedSemanticFacts>> {
        self.semantic_facts.as_ref()
    }

    pub fn named_mathematical_exports(&self) -> Option<&Arc<CheckedNamedMathematicalExports>> {
        self.named_mathematical_exports.as_ref()
    }

    pub fn publish(
        self,
    ) -> Result<
        (
            terminal_codec::CanonicalTerminalArtifact,
            terminal_codec::DeferredEvidence,
            Option<Arc<CheckedSemanticFacts>>,
        ),
        PublicationError,
    > {
        let Self {
            module,
            seals,
            optimization,
            semantic_facts,
            ..
        } = self;
        let artifact =
            terminal_codec::CanonicalTerminalArtifact::from_checked_output(module, optimization)
                .map_err(PublicationError::Artifact)?;
        Ok((artifact, seals, semantic_facts))
    }

    pub fn publish_invocation(
        self,
    ) -> Result<
        (
            terminal_codec::InvocationTerminalCode,
            terminal_codec::DeferredEvidence,
            Option<Arc<CheckedSemanticFacts>>,
        ),
        PublicationError,
    > {
        if self.purpose != PublicationPurpose::Program {
            return Err(PublicationError::Semantic(
                "package review cannot issue invocation code".into(),
            ));
        }
        let Self {
            module,
            seals,
            optimization,
            semantic_facts,
            ..
        } = self;
        if optimization.is_some() {
            return Err(PublicationError::Semantic(
                "executed Psi optimizations require their portable publication record".into(),
            ));
        }
        let artifact = terminal_codec::InvocationTerminalCode::from_closed_module(module)
            .map_err(PublicationError::Seals)?;
        Ok((artifact, seals, semantic_facts))
    }
}

struct FinalizePublicationRequest<'a> {
    purpose: PublicationPurpose,
    waits: &'a [terminal_codec::BuildTransfer],
    optimization: Option<&'a terminal_codec::PendingOptimization>,
    semantic_facts: Option<&'a Arc<CheckedSemanticFacts>>,
    named_mathematical_exports: Option<&'a Arc<CheckedNamedMathematicalExports>>,
    lowered_instructions: u64,
}

fn finalize_publication_module(
    request: FinalizePublicationRequest<'_>,
    mut module: terminal_psi::TerminalModule,
    seals: EvidenceSealList,
) -> Result<(CheckedPublicationModule, Option<Arc<CheckedSemanticFacts>>), PublicationError> {
    let semantic_facts = request.semantic_facts;
    let (withheld, _) = withhold_unpublishable_guarantees(&mut module, semantic_facts.is_some());
    let semantic_facts = match (semantic_facts, withheld.is_empty()) {
        (None, _) => None,
        (Some(existing), true) => Some(Arc::clone(existing)),
        (Some(existing), false) => {
            let mut combined = existing.as_ref().clone();
            combined.withheld_guarantees.extend(withheld);
            combined.sort_by_machine();
            Some(Arc::new(combined))
        }
    };
    let module =
        terminal_codec::ClosedTerminalModule::new(module).map_err(PublicationError::Seals)?;
    finish_closed_publication(request, module, seals, semantic_facts)
}

fn finish_closed_publication(
    request: FinalizePublicationRequest<'_>,
    mut module: terminal_codec::ClosedTerminalModule,
    seals: EvidenceSealList,
    semantic_facts: Option<Arc<CheckedSemanticFacts>>,
) -> Result<(CheckedPublicationModule, Option<Arc<CheckedSemanticFacts>>), PublicationError> {
    let FinalizePublicationRequest {
        purpose,
        waits,
        optimization,
        named_mathematical_exports,
        lowered_instructions,
        ..
    } = request;
    match purpose {
        PublicationPurpose::Program if !waits.is_empty() => {
            module
                .review_build_waits(waits)
                .map_err(|reason| PublicationError::Semantic(reason.into_boxed_str()))?;
        }
        PublicationPurpose::Program => {
            module
                .admit_psi_preparation()
                .map_err(|reason| PublicationError::Semantic(reason.into_boxed_str()))?;
        }
        PublicationPurpose::PackageReview => {
            module
                .review_package_inventory()
                .map_err(|reason| PublicationError::Semantic(reason.into_boxed_str()))?;
        }
    }
    let retained_facts = semantic_facts.as_ref().map(Arc::clone);
    Ok((
        CheckedPublicationModule {
            purpose,
            seals: module.deferred_evidence(seals),
            module,
            optimization: optimization.cloned(),
            semantic_facts,
            named_mathematical_exports: named_mathematical_exports.cloned(),
            lowered_instructions,
        },
        retained_facts,
    ))
}

fn prepare(
    purpose: PublicationPurpose,
    waits: &[terminal_codec::BuildTransfer],
    elaboration: &Elaboration,
    seals: EvidenceSealList,
    optimization: Option<&terminal_codec::PendingOptimization>,
    semantic_facts: Option<&Arc<CheckedSemanticFacts>>,
    named_mathematical_exports: Option<&Arc<CheckedNamedMathematicalExports>>,
) -> Result<CheckedPublicationModule, PublicationError> {
    if elaboration.purpose == PublicationPurpose::PackageReview && purpose != elaboration.purpose {
        return Err(PublicationError::Semantic(
            "a reviewed inventory cannot be published as a program".into(),
        ));
    }
    validate(elaboration, &elaboration.module)?;
    let lowered_instructions = elaboration.lowered_instruction_count();
    let module = elaboration.module.clone();
    let (prepared, _) = finalize_publication_module(
        FinalizePublicationRequest {
            purpose,
            waits,
            optimization,
            semantic_facts,
            named_mathematical_exports,
            lowered_instructions,
        },
        module,
        seals,
    )?;
    Ok(prepared)
}

fn proposition_is_publishable(proposition: &semantic_vocabulary::Proposition) -> bool {
    use semantic_vocabulary::Proposition;
    match proposition {
        Proposition::DeclarationIdentity(identity) => identity.is_portable(),
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            parts.iter().all(proposition_is_publishable)
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => proposition_is_publishable(premise) && proposition_is_publishable(conclusion),
        Proposition::IsMere(inner)
        | Proposition::Squash(inner)
        | Proposition::Boxed(inner)
        | Proposition::Universal { body: inner, .. } => proposition_is_publishable(inner),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => true,
    }
}

/// Read-only scan of machine `ensures` clauses that `withhold_unpublishable_guarantees`
/// would drop on publication, avoiding a full `TerminalModule` clone during boundary accounting.
fn collect_unpublishable_guarantees(
    module: &terminal_psi::TerminalModule,
) -> Vec<WithheldGuaranteeFact> {
    let mut withheld = Vec::new();
    if worker_budget::current_workers() > 1 && module.machines.len() >= 64 {
        use worker_budget::prelude::*;
        let chunks: Vec<Vec<WithheldGuaranteeFact>> = module
            .machines
            .par_chunks(128)
            .map(|chunk| {
                let mut local = Vec::new();
                for machine in chunk {
                    let machine_id = machine.id;
                    for clause in &machine.contract.ensures {
                        if !proposition_is_publishable(&clause.proposition) {
                            local.push(WithheldGuaranteeFact {
                                machine: machine_id,
                                obligation: clause.obligation,
                            });
                        }
                    }
                }
                local
            })
            .collect();
        for chunk in chunks {
            if !chunk.is_empty() {
                withheld.extend(chunk);
            }
        }
    } else {
        for machine in &module.machines {
            let machine_id = machine.id;
            for clause in &machine.contract.ensures {
                if !proposition_is_publishable(&clause.proposition) {
                    withheld.push(WithheldGuaranteeFact {
                        machine: machine_id,
                        obligation: clause.obligation,
                    });
                }
            }
        }
    }
    withheld
}

/// A guarantee that equates a call with a value built from earlier values,
/// such as `Identity(decode(frame), Ok { value: pair })`, was checked in this
/// program, and its callers here used it. A Psi module never publishes a
/// built value (`ClauseOperand::Construction`), so the published header keeps
/// the rest of the contract without it: dropping a guarantee only publishes
/// less. When opt-in accounting is active (`record_withheld`), each withheld
/// machine guarantee is recorded as a [`WithheldGuaranteeFact`] so Stage 06->07
/// accounting never loses it silently. An entry requirement is never dropped,
/// because a consumer must still establish it.
pub fn withhold_unpublishable_guarantees(
    module: &mut terminal_psi::TerminalModule,
    record_withheld: bool,
) -> (Vec<WithheldGuaranteeFact>, bool) {
    let mut withheld = Vec::new();
    let mut any_withheld = false;
    if worker_budget::current_workers() > 1 && module.machines.len() >= 64 {
        use worker_budget::prelude::*;
        let chunk_outcomes: Vec<(Vec<WithheldGuaranteeFact>, bool)> = module
            .machines
            .par_chunks_mut(128)
            .map(|chunk| {
                let mut local_withheld = Vec::new();
                let mut local_any = false;
                for machine in chunk {
                    let machine_id = machine.id;
                    machine.contract.ensures.retain(|clause| {
                        let keep = proposition_is_publishable(&clause.proposition);
                        if !keep {
                            local_any = true;
                            if record_withheld {
                                local_withheld.push(WithheldGuaranteeFact {
                                    machine: machine_id,
                                    obligation: clause.obligation,
                                });
                            }
                        }
                        keep
                    });
                }
                (local_withheld, local_any)
            })
            .collect();
        for (local_withheld, local_any) in chunk_outcomes {
            any_withheld |= local_any;
            if record_withheld && !local_withheld.is_empty() {
                withheld.extend(local_withheld);
            }
        }
    } else {
        for machine in &mut module.machines {
            let machine_id = machine.id;
            machine.contract.ensures.retain(|clause| {
                let keep = proposition_is_publishable(&clause.proposition);
                if !keep {
                    any_withheld = true;
                    if record_withheld {
                        withheld.push(WithheldGuaranteeFact {
                            machine: machine_id,
                            obligation: clause.obligation,
                        });
                    }
                }
                keep
            });
        }
    }
    for contract in &mut module.execution.declaration_contracts {
        contract.ensures.retain(|clause| {
            let keep = proposition_is_publishable(&clause.proposition);
            if !keep {
                any_withheld = true;
            }
            keep
        });
    }
    (withheld, any_withheld)
}

fn drop_check_tables(elaboration: &mut Elaboration) {
    let tables = std::mem::take(&mut elaboration.tables.machines).into_values();
    if worker_budget::current_workers() > 1 && tables.len() >= 64 {
        use worker_budget::prelude::*;
        tables.into_par_iter().with_max_len(16).for_each(drop);
    } else {
        drop(tables);
    }
    elaboration.tables = Default::default();
}

fn compact_portable_elaboration(elaboration: &mut Elaboration) {
    let mut sources = std::mem::take(&mut elaboration.sources);
    let mut names = std::mem::take(&mut elaboration.names);
    let clause_applications = std::mem::take(&mut elaboration.clause_applications);
    let static_conformances = std::mem::take(&mut elaboration.static_conformances);
    let external_provider_candidates =
        std::mem::take(&mut elaboration.external_provider_candidates);
    let domain_sources = std::mem::take(&mut elaboration.domain_sources);
    let predicate_sources = std::mem::take(&mut elaboration.predicate_sources);
    let callable_requires_origins = std::mem::take(&mut elaboration.callable_requires_origins);
    let record_spans = std::mem::take(&mut elaboration.record_spans);
    if worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        if sources.len() >= 64
            && let Some(unique_sources) = sources.get_mut_if_unique()
        {
            std::mem::take(unique_sources)
                .into_values()
                .into_par_iter()
                .with_max_len(32)
                .for_each(drop);
        }
        if names.len() >= 64
            && let Some(unique_names) = names.get_mut_if_unique()
        {
            std::mem::take(unique_names)
                .into_values()
                .into_par_iter()
                .with_max_len(32)
                .for_each(drop);
        }
    }
    drop((
        sources,
        names,
        clause_applications,
        static_conformances,
        external_provider_candidates,
        domain_sources,
        predicate_sources,
        callable_requires_origins,
        record_spans,
    ));
}

fn count_rigid_values(elaboration: &Elaboration) -> (Option<String>, usize) {
    if worker_budget::current_workers() > 1 && elaboration.tables.machines.len() >= 128 {
        use worker_budget::prelude::*;
        let entries: Vec<_> = elaboration.tables.machines.iter().collect();
        let chunk_results: Vec<_> = entries
            .par_chunks(128)
            .map(|chunk| {
                let mut local_first = None;
                let mut local_count = 0usize;
                for &(machine, row) in chunk {
                    for (value, value_row) in row.values.iter() {
                        if let Some(rigid) = value_row.rigid {
                            if local_first.is_none() {
                                local_first = Some(format!("({machine:?}, {value:?}, {rigid:?})"));
                            }
                            local_count += 1;
                        }
                    }
                }
                (local_first, local_count)
            })
            .collect();
        let mut first_rigid = None;
        let mut rigid_count = 0usize;
        for (local_first, local_count) in chunk_results {
            if first_rigid.is_none() {
                first_rigid = local_first;
            }
            rigid_count += local_count;
        }
        (first_rigid, rigid_count)
    } else {
        let mut first_rigid = None;
        let mut rigid_count = 0usize;
        for (machine, row) in elaboration.tables.machines.iter() {
            for (value, value_row) in row.values.iter() {
                if let Some(rigid) = value_row.rigid {
                    if first_rigid.is_none() {
                        first_rigid = Some(format!("({machine:?}, {value:?}, {rigid:?})"));
                    }
                    rigid_count += 1;
                }
            }
        }
        (first_rigid, rigid_count)
    }
}

fn validate_rigid_values(elaboration: &Elaboration) -> Result<(), PublicationError> {
    let (first_rigid, rigid_count) = count_rigid_values(elaboration);
    if rigid_count != 0 {
        let first_rigid_text = first_rigid.as_deref().unwrap_or("None");
        return Err(PublicationError::GenericCheckForm(
            format!(
                "abstract requirements: {} (first {:?}); check-form envelopes: {} (first {:?}); open source binders: {} (first {:?}); static-value machines: 0 (first None); rigid values: {} (first Some({}))",
                elaboration.requirements.len(),
                elaboration.requirements.first(),
                elaboration.check_form_envelopes.len(),
                elaboration
                    .check_form_envelopes
                    .first()
                    .map(|row| row.machine),
                elaboration.generic_binders.len(),
                elaboration.generic_binders.first(),
                rigid_count,
                first_rigid_text,
            )
            .into_boxed_str(),
        ));
    }
    Ok(())
}

fn validate(
    elaboration: &Elaboration,
    module: &terminal_psi::TerminalModule,
) -> Result<(), PublicationError> {
    validate_with_tables(elaboration, module, true)
}

fn validate_with_tables(
    elaboration: &Elaboration,
    module: &terminal_psi::TerminalModule,
    check_rigid_tables: bool,
) -> Result<(), PublicationError> {
    if elaboration.installation_bound_refinement.is_some() {
        return Err(PublicationError::InstallationReachRefinement);
    }
    let mut first_static = None;
    let mut static_count = 0usize;
    for (machine, count) in elaboration.value_parameters.iter() {
        if *count != 0 {
            if first_static.is_none() {
                first_static = Some((machine, count));
            }
            static_count += 1;
        }
    }
    let (first_rigid, rigid_count) = if check_rigid_tables {
        count_rigid_values(elaboration)
    } else {
        (None, 0)
    };
    if !elaboration.requirements.is_empty()
        || !elaboration.static_reach_parameters.is_empty()
        || !elaboration.static_reach_applications.is_empty()
        || !elaboration.static_reach_summaries.is_empty()
        || !elaboration.generic_callable_declarations.is_empty()
        || !elaboration.check_form_envelopes.is_empty()
        || !elaboration.generic_binders.is_empty()
        || !elaboration.generic_storage.is_empty()
        || !elaboration.nominal_calls.is_empty()
        || !elaboration.nominal_types.is_empty()
        || module
            .types
            .structural_types
            .iter()
            .any(|row| matches!(row.shape, terminal_psi::StructuralTypeShape::TypeParameter))
        || static_count != 0
        || rigid_count != 0
    {
        return Err(PublicationError::GenericCheckForm(
            format!(
                "abstract requirements: {} (first {:?}); check-form envelopes: {} (first {:?}); open source binders: {} (first {:?}); static-value machines: {} (first {:?}); rigid values: {} (first {:?})",
                elaboration.requirements.len(),
                elaboration.requirements.first(),
                elaboration.check_form_envelopes.len(),
                elaboration
                    .check_form_envelopes
                    .first()
                    .map(|row| row.machine),
                elaboration.generic_binders.len(),
                elaboration.generic_binders.first(),
                static_count,
                first_static,
                rigid_count,
                first_rigid,
            )
            .into_boxed_str(),
        ));
    }
    if let Some((machine, reason)) = elaboration.undeclared.first() {
        return Err(PublicationError::Undeclared(*machine, reason));
    }
    terminal_semantics::activation_storage::validate_module(module)
        .map_err(|reason| PublicationError::Semantic(Box::from(reason)))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue, ContractId, ObligationId,
        Proposition, ScalarTerm, ScalarType, StructuralTypeId,
    };
    use terminal_psi::ContractClause;

    fn identity_clause(id: u64, values: Vec<ClauseValue>) -> ContractClause {
        ContractClause {
            obligation: ObligationId::new(id).unwrap(),
            proposition: Proposition::DeclarationIdentity(ClauseIdentity {
                values,
                left: 0,
                right: 0,
            }),
        }
    }

    #[test]
    fn withhold_drops_unpublishable_ensures_but_never_drops_requires() {
        let mut module = terminal_psi::TerminalModule::declarations();
        let portable_val = ClauseValue {
            carrier: ClauseCarrier::Scalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
            operand: ClauseOperand::Scalar(ScalarTerm::Boolean(true)),
        };
        let non_portable_val = ClauseValue {
            carrier: ClauseCarrier::Structural(StructuralTypeId::new(1).unwrap()),
            operand: ClauseOperand::Construction {
                case: None,
                arguments: Vec::new(),
            },
        };
        let portable = identity_clause(1, vec![portable_val]);
        let unpublishable = identity_clause(2, vec![non_portable_val]);
        let conj_unpublishable = ContractClause {
            obligation: ObligationId::new(3).unwrap(),
            proposition: Proposition::Conjunction(vec![
                portable.proposition.clone(),
                unpublishable.proposition.clone(),
            ]),
        };
        let impl_publishable = ContractClause {
            obligation: ObligationId::new(4).unwrap(),
            proposition: Proposition::Implication {
                premise: Box::new(Proposition::Truth),
                conclusion: Box::new(portable.proposition.clone()),
            },
        };
        let impl_unpublishable_premise = ContractClause {
            obligation: ObligationId::new(5).unwrap(),
            proposition: Proposition::Implication {
                premise: Box::new(unpublishable.proposition.clone()),
                conclusion: Box::new(Proposition::Truth),
            },
        };

        let mut contract = terminal_psi::MachineContract::empty(ContractId::new(1).unwrap());
        contract.requires.push(unpublishable.proposition.clone());
        contract.ensures.push(portable.clone());
        contract.ensures.push(unpublishable);
        contract.ensures.push(conj_unpublishable);
        contract.ensures.push(impl_publishable.clone());
        contract.ensures.push(impl_unpublishable_premise);
        module.execution.declaration_contracts.push(contract);

        let (withheld, any_withheld) = withhold_unpublishable_guarantees(&mut module, true);

        let retained = &module.execution.declaration_contracts[0];
        assert_eq!(retained.requires.len(), 1);
        assert_eq!(retained.ensures.len(), 2);
        assert_eq!(retained.ensures[0], portable);
        assert_eq!(retained.ensures[1], impl_publishable);
        assert!(withheld.is_empty());
        assert!(any_withheld);
    }

    #[test]
    fn account_publication_boundary_passes_when_intact_and_fails_closed_when_seal_or_guarantee_missing()
     {
        use semantic_vocabulary::{
            BlockId, BoundaryDisposition, DischargeReason, EdgeId, FactFamily, FactSubjectIdentity,
            FactValidityScope, SupportingEvidenceKind,
        };
        use terminal_psi::{
            Block, MachineContract, RegisterTargetApplicability, TerminalMachine, Terminator,
        };

        let machine_id = MachineId::new(1).unwrap();
        let block_id = BlockId::new(1).unwrap();
        let machine = TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: machine_id,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block_id,
            blocks: vec![Block::plain(
                block_id,
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new().into(),
                },
            )]
            .into(),
            contract: MachineContract::empty(ContractId::new(1).unwrap()),
        };
        let mut module = terminal_psi::TerminalModule::for_entry(machine_id);
        module.machines.push(machine);

        let digest = [0x3c; 32];
        let obligation_id = ObligationId::new(1).unwrap();
        let withheld_obligation = ObligationId::new(2).unwrap();
        let mut facts = CheckedSemanticFacts::default();
        facts.facts.push(CheckedFact {
            machine: machine_id,
            obligation: Some(obligation_id),
            fact_family: FactFamily::ArithmeticRange,
            subject: FactSubjectIdentity::TerminatorSite(block_id.get()),
            validity_scope: FactValidityScope::BlockDominated(block_id.get()),
            evidence_kind: SupportingEvidenceKind::KernelProofDigest(digest),
            transport: CheckedFactTransport::ClosedAtCheck(BoundaryDisposition::Discharged {
                reason: DischargeReason::CheckedConsumerSatisfied,
                witness_site: obligation_id.get(),
            }),
        });
        facts.facts.push(CheckedFact {
            machine: machine_id,
            obligation: Some(withheld_obligation),
            fact_family: FactFamily::RelationalOrderEquality,
            subject: FactSubjectIdentity::TerminatorSite(block_id.get()),
            validity_scope: FactValidityScope::MachineEntry,
            evidence_kind: SupportingEvidenceKind::CheckedObligationVerdict(
                withheld_obligation.get(),
            ),
            transport: CheckedFactTransport::PublishedGuarantee,
        });
        facts.withheld_guarantees.push(WithheldGuaranteeFact {
            machine: machine_id,
            obligation: withheld_obligation,
        });
        facts.sort_by_machine();

        let closed = terminal_codec::ClosedTerminalModule::new(module).unwrap();
        let identity = closed.identity();
        let record = terminal_codec::PsiOptimizationExecutionRecord::new(
            optimization::PsiOptimizationSelections::default(),
            identity,
            identity,
        )
        .unwrap();
        let base_artifact =
            CanonicalTerminalArtifact::from_closed_parts(closed, record, None).unwrap();

        // Positive twin: closed-at-check + explicitly withheld guarantee pass cleanly.
        let accounting = facts
            .account_publication_boundary(&base_artifact)
            .expect("intact accounting with withheld guarantee must pass");
        assert_eq!(accounting.len(), 1);
        assert!(accounting[0].1.is_accounting_clean());
        assert_eq!(accounting[0].1.discharged, 2);

        // Negative twin 1: missing PSIOEVD seal fails closed with UnexplainedFactLoss.
        let mut missing_seal_facts = facts.clone();
        missing_seal_facts.facts.push(CheckedFact {
            machine: machine_id,
            obligation: Some(ObligationId::new(9).unwrap()),
            fact_family: FactFamily::OperationSafetyObligation,
            subject: FactSubjectIdentity::OperationSite {
                block_id: block_id.get(),
                operation_id: 9,
            },
            validity_scope: FactValidityScope::PostOperation(9),
            evidence_kind: SupportingEvidenceKind::SealedObligation([0x77; 32]),
            transport: CheckedFactTransport::Sealed,
        });
        missing_seal_facts.sort_by_machine();
        let missing_seal_errors = missing_seal_facts
            .account_publication_boundary(&base_artifact)
            .expect_err("missing PSIOEVD seal must fail closed");
        assert!(missing_seal_errors.iter().any(|error| matches!(
            error,
            FactTransportValidationError::UnexplainedFactLoss {
                fact_family: FactFamily::OperationSafetyObligation,
                ..
            }
        )));

        // Negative twin 2: unpublished guarantee not listed as withheld fails closed.
        let mut missing_guarantee_facts = facts;
        missing_guarantee_facts.withheld_guarantees.clear();
        let missing_guarantee_errors = missing_guarantee_facts
            .account_publication_boundary(&base_artifact)
            .expect_err("silently dropped guarantee must fail closed");
        assert!(missing_guarantee_errors.iter().any(|error| matches!(
            error,
            FactTransportValidationError::UnexplainedFactLoss {
                fact_family: FactFamily::RelationalOrderEquality,
                ..
            }
        )));
    }

    #[test]
    fn withholds_non_portable_identity_inside_modal_and_universal_wrappers() {
        use semantic_vocabulary::{
            BlockId, ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue, EdgeId,
            IntegerSign, IntegerType, ObligationId, PlaceId, Proposition, ScalarType,
            StructuralTypeId,
        };
        use terminal_psi::{
            Block, ContractClause, MachineContract, RegisterTargetApplicability, TerminalMachine,
            TerminalModule, Terminator,
        };

        let non_portable = ClauseIdentity {
            values: vec![
                ClauseValue {
                    carrier: ClauseCarrier::Scalar(ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                    )),
                    operand: ClauseOperand::Construction {
                        case: None,
                        arguments: Vec::new(),
                    },
                },
                ClauseValue {
                    carrier: ClauseCarrier::Scalar(ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                    )),
                    operand: ClauseOperand::Construction {
                        case: None,
                        arguments: Vec::new(),
                    },
                },
            ],
            left: 0,
            right: 1,
        };
        assert!(!non_portable.is_portable());
        let leaf = Proposition::DeclarationIdentity(non_portable);
        let machine_id = MachineId::new(1).unwrap();
        let entry = BlockId::new(1).unwrap();
        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.ensures = vec![
            ContractClause {
                obligation: ObligationId::new(1).unwrap(),
                proposition: Proposition::IsMere(Box::new(leaf.clone())),
            },
            ContractClause {
                obligation: ObligationId::new(2).unwrap(),
                proposition: Proposition::Squash(Box::new(leaf.clone())),
            },
            ContractClause {
                obligation: ObligationId::new(3).unwrap(),
                proposition: Proposition::Boxed(Box::new(leaf.clone())),
            },
            ContractClause {
                obligation: ObligationId::new(4).unwrap(),
                proposition: Proposition::Universal {
                    carrier: StructuralTypeId::new(1).unwrap(),
                    binder: PlaceId::new(1).unwrap(),
                    body: Box::new(leaf),
                },
            },
            ContractClause {
                obligation: ObligationId::new(5).unwrap(),
                proposition: Proposition::IsMere(Box::new(Proposition::Truth)),
            },
        ];
        let mut module = TerminalModule::for_entry(machine_id);
        module.machines.push(TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: machine_id,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry,
            blocks: vec![Block::plain(
                entry,
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new().into(),
                },
            )]
            .into(),
            contract,
        });

        let collected = collect_unpublishable_guarantees(&module);
        let (withheld, any_withheld) = withhold_unpublishable_guarantees(&mut module, true);
        assert!(any_withheld);
        assert_eq!(collected, withheld);
        let withheld_obligations: Vec<u64> =
            withheld.iter().map(|fact| fact.obligation.get()).collect();
        assert_eq!(withheld_obligations, vec![1, 2, 3, 4]);
        let retained_obligations: Vec<u64> = module.machines[0]
            .contract
            .ensures
            .iter()
            .map(|clause| clause.obligation.get())
            .collect();
        assert_eq!(retained_obligations, vec![5]);
    }

    #[test]
    fn prepare_for_portable_admission_releases_tables_withholds_guarantees_and_fails_closed_on_rigid_values()
     {
        use semantic_vocabulary::{
            BlockId, ClauseCarrier, ClauseIdentity, ClauseOperand, ClauseValue, EdgeId,
            IntegerSign, IntegerType, ObligationId, Proposition, ScalarType,
        };
        use terminal_psi::{
            Block, ContractClause, MachineContract, RegisterTargetApplicability, TerminalMachine,
            TerminalModule, Terminator,
        };

        let make_program = |with_rigid: bool| {
            let machine_id = MachineId::new(1).unwrap();
            let entry = BlockId::new(1).unwrap();
            let non_portable = ClauseIdentity {
                values: vec![ClauseValue {
                    carrier: ClauseCarrier::Scalar(ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                    )),
                    operand: ClauseOperand::Construction {
                        case: None,
                        arguments: Vec::new(),
                    },
                }],
                left: 0,
                right: 0,
            };
            let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
            contract.ensures.push(ContractClause {
                obligation: ObligationId::new(1).unwrap(),
                proposition: Proposition::DeclarationIdentity(non_portable),
            });
            let mut module = TerminalModule::for_entry(machine_id);
            module.machines.push(TerminalMachine {
                call_formations: Default::default(),
                assembly_target_requirement: RegisterTargetApplicability::Any,
                assembly_verbatim: false,
                id: machine_id,
                attachment: None,
                ranked_scc: None,
                structural_places: Default::default(),
                block_entry_claims: Default::default(),
                loan_completions: Default::default(),
                content_identity_reshuffles: Default::default(),
                content_partition_compositions: Default::default(),
                entry,
                blocks: vec![Block::plain(
                    entry,
                    Vec::new(),
                    Terminator::ReturnUnit {
                        edge: EdgeId::new(1).unwrap(),
                        cleanup_actions: Vec::new().into(),
                    },
                )]
                .into(),
                contract,
            });
            let mut elaboration = Elaboration {
                purpose: PublicationPurpose::Program,
                installation_bound_refinement: None,
                module,
                tables: terminal_check_tables::CheckTables::default(),
                sources: Default::default(),
                boundaries: Default::default(),
                boundary_owners: Default::default(),
                boundary_files: Vec::new(),
                build_record_names: Vec::new(),
                record_spans: Vec::new(),
                build_protocol_boundaries: Vec::new(),
                build_request_boundaries: Vec::new(),
                names: Default::default(),
                callable_requires_origins: Default::default(),
                data_type_requires_origins: Vec::new(),
                data_requires_origins: Vec::new(),
                domain_sources: Default::default(),
                calling_relationship_spans: Vec::new(),
                machines: Default::default(),
                private_inputs: Vec::new(),
                private_helpers: Vec::new(),
                requirements: Vec::new(),
                root_witness_callees: Vec::new(),
                requirement_ceilings: Default::default(),
                selections: Vec::new(),
                applications: Vec::new(),
                value_parameters: Default::default(),
                generic_binders: Vec::new(),
                generic_storage: Vec::new(),
                nominal_types: Vec::new(),
                nominal_calls: Vec::new(),
                value_arguments: Default::default(),
                generic_templates: Vec::new(),
                conformance_witnesses: Vec::new(),
                supplied: Vec::new(),
                provider_candidate_intents: Vec::new(),
                witness_boundary_conformances: Vec::new(),
                undeclared: Vec::new(),
                check_form_envelopes: Vec::new(),
                static_reach_parameters: Vec::new(),
                static_reach_applications: Vec::new(),
                static_reach_summaries: Vec::new(),
                generic_callable_declarations: Vec::new(),
                reach: Default::default(),
                external_provider_candidates: Vec::new(),
                static_schemas: Vec::new(),
                static_conformances: Vec::new(),
                predicate_sources: Vec::new(),
                clause_applications: Vec::new(),
                build_selection_calls: Vec::new(),
                calling_policy_requests: Vec::new(),
                callback_bound_violations: Vec::new(),
                boundary_display_names: Vec::new(),
            };
            let mut row = terminal_check_tables::MachineTables::default();
            if with_rigid {
                row.values.push(terminal_check_tables::values::ValueRow {
                    scalar_type: terminal_check_tables::values::RigidType::DECLARED_AS,
                    origin: terminal_check_tables::values::ValueOrigin::MachineParameter {
                        position: 0,
                    },
                    rigid: Some(terminal_check_tables::values::RigidType(0)),
                });
            }
            let pushed_id = elaboration.tables.machines.push(row);
            assert_eq!(pushed_id, machine_id);
            CheckedProgram {
                elaboration,
                seals: EvidenceSealList::default(),
                optimization: None,
                semantic_facts: None,
                named_mathematical_exports: None,
                published: None,
                tables_validated: false,
                guarantees_withheld: false,
                cached_wire: Default::default(),
                cached_identity: Default::default(),
            }
        };

        // Negative twin: rigid value in CheckTables fails closed.
        let mut rigid_program = make_program(true);
        assert!(matches!(
            rigid_program.prepare_for_portable_admission(),
            Err(PublicationError::GenericCheckForm(_))
        ));

        // Positive twin: releases CheckTables, withholds unpublishable ensures,
        // and fixes canonical_identity() to match the published artifact identity.
        for consumer in [
            terminal_codec::PublicationUse::Export,
            terminal_codec::PublicationUse::Deployment,
        ] {
            let mut clean_program = make_program(false);
            let ready = clean_program
                .prepare_for_portable_admission()
                .expect("valid checked program prepares cleanly");
            assert!(ready);
            assert!(clean_program.elaboration.tables.machines.is_empty());
            assert!(
                clean_program.module().machines[0]
                    .contract
                    .ensures
                    .is_empty()
            );
            let pre_emit_identity = clean_program.canonical_identity().expect("identity");
            let (prepared_pub, remainder) = clean_program
                .prepare_publication_owned(
                    terminal_codec::TerminalPublication::Portable,
                    true,
                    consumer,
                )
                .expect("owned portable publication succeeds");
            let (artifact, _, _) = prepared_pub.publish().expect("publish");
            assert_eq!(artifact.view().identity(), pre_emit_identity);
            assert!(remainder.elaboration.sources.is_empty());
            assert!(remainder.elaboration.names.is_empty());
        }
    }
}
