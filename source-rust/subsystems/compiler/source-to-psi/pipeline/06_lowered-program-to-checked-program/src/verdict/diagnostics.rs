//! Verdict rejection payloads, source-location rosters, and diagnostic formatting.

use diagnostics::{CheckingRefusalKind, Diagnostic};
use semantic_vocabulary::{MachineId, ObligationId};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::program::{Elaboration, SourceOrigin};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason, UnprovedCause};

use super::RouteVerdict;
use crate::refusal;

/// A rejection's error, placed at its source when the checker knows where.
fn error_at(
    kind: CheckingRefusalKind,
    message: impl Into<String>,
    span: Option<source_text::SourceSpan>,
) -> Diagnostic {
    let diagnostic = Diagnostic::error(message).with_refusal_kind(kind);
    match span {
        Some(span) => diagnostic.with_source_span(span),
        None => diagnostic,
    }
}

fn obligation_refusal_kind(kind: ObligationKind) -> CheckingRefusalKind {
    match kind {
        ObligationKind::ExecutableMembership { .. } | ObligationKind::IrrefutableCase { .. } => {
            CheckingRefusalKind::UnprovedDomainMembership
        }
        ObligationKind::IntegerWidthPositive { .. } => {
            CheckingRefusalKind::UnprovedIntegerWidthPositive
        }
        ObligationKind::OperationSafety { .. } => CheckingRefusalKind::UnprovedOperationSafety,
        ObligationKind::TheoremRequirement { .. } => {
            CheckingRefusalKind::UnprovedTheoremRequirement
        }
        ObligationKind::CallRequirement { .. } | ObligationKind::CollectionRequirement { .. } => {
            CheckingRefusalKind::UnprovedCallRequirement
        }
        ObligationKind::NormalGuarantee { .. } | ObligationKind::PublishedGuarantee { .. } => {
            CheckingRefusalKind::UnprovedGuarantee
        }
        ObligationKind::DataDomain { .. } => CheckingRefusalKind::UnprovedDataDomain,
        ObligationKind::ArrivalInvariant { .. } => CheckingRefusalKind::UnprovedArrivalInvariant,
        ObligationKind::CrashCoverage { .. } => CheckingRefusalKind::UnprovedCrashCoverage,
        ObligationKind::WellFoundedness { .. } | ObligationKind::RankComparison { .. } => {
            CheckingRefusalKind::UnprovedTermination
        }
        ObligationKind::Claim { .. }
        | ObligationKind::Loan { .. }
        | ObligationKind::RestorationWindow { .. }
        | ObligationKind::DomainDebt { .. }
        | ObligationKind::EstablishmentDebt { .. } => {
            CheckingRefusalKind::UnprovedConservedObligation
        }
        ObligationKind::RecordIndexCompatibility { .. } => {
            CheckingRefusalKind::UnprovedRecordIndexCompatibility
        }
    }
}

/// A lowered row exists before the source checker runs. A private-cell
/// progress obligation only arises after the selected call path identifies
/// the storage and its possible writers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObligationSource {
    Lowered(ObligationId),
    SynchronizationProgress(semantic_vocabulary::OperationId),
}

/// One obligation the prover could not discharge.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnprovedObligation {
    pub machine: MachineId,
    pub source: ObligationSource,
    pub kind: ObligationKind,
    /// Where the obligation arises in the source, from elaboration's own
    /// source correspondence.
    pub site: SourceOrigin,
    pub cause: UnprovedCause,
    /// The prover's or kernel's own account. Diagnostic text only.
    pub detail: String,
    /// What was not proved, using the source correspondence (`describe`):
    /// for example "cannot prove requires contract
    /// for call halve from run: count > 1". Diagnostic text only.
    pub statement: String,
    /// For a data type's clause that was not proved again where an open
    /// invariant window is consumed: that consumption point. `site` is then
    /// the write that opened the window.
    /// `wiki/spec/language/dependent_values.md`: "An unclosed window rejects
    /// with both the opening write or storage cast and the failing
    /// consumption point."
    pub consumed: Option<ConsumptionSite>,
}

/// `statement` ending with a period.
fn closed_sentence(statement: &str) -> std::borrow::Cow<'_, str> {
    if statement.ends_with('.') {
        std::borrow::Cow::Borrowed(statement)
    } else {
        std::borrow::Cow::Owned(format!("{statement}."))
    }
}

/// Where an open invariant window is consumed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConsumptionSite {
    /// The operation, edge or block that consumes the value.
    pub at: Construct,
    /// Where that construct arises in the source.
    pub site: SourceOrigin,
}

impl UnprovedObligation {
    /// The message: what was not proved, then why, in parentheses: the
    /// cause and the prover's own note. For an unclosed window it says so,
    /// and that the clause was left unproved by a prior write, never that it
    /// is false.
    pub fn message(&self) -> String {
        match self.consumed {
            // Keep the unproved condition a complete sentence, with its
            // search cause separate from the authored obligation.
            None => format!(
                "{} ({}: {})",
                closed_sentence(&self.statement),
                self.cause.describe(),
                self.detail
            ),
            Some(_) => format!(
                "{} inside an open default-domain invariant window: a prior write left the clause \
                 unproved and this use consumes the value before it is proved again ({}: {})",
                self.statement,
                self.cause.describe(),
                self.detail
            ),
        }
    }

    /// The `Reject` diagnostic, for an entry of `RouteVerdict::Rejected`.
    /// An entry of `Incomplete` must not be published through it: see the
    /// module comment. For an unclosed window it is placed at the failing
    /// consumption point, and `opening_diagnostic` names the write.
    pub fn reject_diagnostic(&self) -> Diagnostic {
        let kind = if self.consumed.is_some() {
            CheckingRefusalKind::UnclosedInvariantWindow
        } else {
            obligation_refusal_kind(self.kind)
        };
        error_at(
            kind,
            self.message(),
            self.consumed
                .map_or(self.site, |consumed| consumed.site)
                .span(),
        )
    }

    /// For an unclosed window, the second diagnostic of the rejection: the
    /// write that opened it, at that write.
    pub fn opening_diagnostic(&self) -> Option<Diagnostic> {
        self.consumed?;
        Some(error_at(
            CheckingRefusalKind::InvariantWindowOpening,
            format!(
                "this write opens the invariant window: it is not shown to keep {}",
                describe_kind(self.kind)
            ),
            self.site.span(),
        ))
    }
}

/// One use of storage that is not established on every path to it: the
/// zeroed storage of a gated type, a payload of a case the sum does not
/// hold, or a dispatch with no arm for a declared case.
/// `wiki/spec/language/dependent_values.md`: "Otherwise the type is gated:
/// construction or checked qualification must establish the domain before
/// observation."
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnestablishedUse {
    pub machine: MachineId,
    /// The operation, edge or block that uses the storage.
    pub at: Construct,
    /// Where that construct arises in the source. `None` only when
    /// elaboration itself refused the closure, so no source correspondence
    /// exists to look the construct up in; a position is never guessed.
    pub site: Option<SourceOrigin>,
    /// The judgment's own account. Diagnostic text only.
    pub detail: String,
    /// When the use observes the zeroed storage of a gated type: where that
    /// storage was declared, the write that opened its establishment debt.
    pub declared: Option<SourceOrigin>,
}

impl UnestablishedUse {
    /// The message, opening with a stable part corpus expectations can match.
    pub fn message(&self) -> String {
        format!("unestablished storage: {}", self.detail)
    }

    /// The `Reject` diagnostic.
    pub fn reject_diagnostic(&self) -> Diagnostic {
        error_at(
            CheckingRefusalKind::UnestablishedStorage,
            self.message(),
            self.site.and_then(SourceOrigin::span),
        )
    }
}

/// One language rule the program breaks. The source reader or lowered-form
/// checker found it from its own checked inputs; this records the retained
/// source position and rule without a separate scalar proof obligation. `wiki/spec/build/compiler_request.md`, "Outcomes": "Diagnostics
/// distinguish failed source checking, invalid proof, unavailable evidence
/// and receiving-policy refusal"; this is failed source checking.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleViolation {
    pub machine: MachineId,
    /// Where the program breaks the rule; `None` when the authored node
    /// carries no span. A position is never guessed.
    pub site: Option<source_text::SourceSpan>,
    /// The rule and how the program breaks it. Diagnostic text only.
    pub statement: String,
}

impl RuleViolation {
    pub fn message(&self) -> String {
        self.statement.clone()
    }

    /// The `Reject` diagnostic.
    pub fn reject_diagnostic(&self) -> Diagnostic {
        error_at(
            CheckingRefusalKind::RuleViolation,
            self.message(),
            self.site,
        )
    }
}

/// One call outside a ceiling its caller publishes: it reaches a service
/// outside the caller's service reach, or may enter a callback outside the
/// caller's `invokes`. A compile error of the program with no certificate:
/// effects.md, "A derived reach that exceeds its ceiling rejects at the call
/// that contributes the excess. The diagnostic names that call, the
/// identities its requirement declares, and the ceiling."
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExceededReach {
    pub axis: crate::ceilings::Axis,
    pub machine: MachineId,
    /// The call operation or edge.
    pub at: Construct,
    pub site: Option<SourceOrigin>,
    /// Diagnostic text only.
    pub statement: String,
}

impl ExceededReach {
    pub fn message(&self) -> String {
        match self.axis {
            crate::ceilings::Axis::Reach => format!("{} (service reach)", self.statement),
            crate::ceilings::Axis::Entries => {
                format!("{} (synchronous invocation)", self.statement)
            }
            crate::ceilings::Axis::Suspension => {
                format!("{} (suspension)", self.statement)
            }
            crate::ceilings::Axis::Blocking => format!("{} (blocking)", self.statement),
            crate::ceilings::Axis::Termination => {
                format!("{} (termination)", self.statement)
            }
        }
    }

    /// The `Reject` diagnostic.
    pub fn reject_diagnostic(&self) -> Diagnostic {
        let kind = match self.axis {
            crate::ceilings::Axis::Reach => CheckingRefusalKind::ExceededServiceReach,
            crate::ceilings::Axis::Entries => CheckingRefusalKind::ExceededSynchronousInvocation,
            crate::ceilings::Axis::Suspension => CheckingRefusalKind::ExceededSuspensionCeiling,
            crate::ceilings::Axis::Blocking => CheckingRefusalKind::ExceededBlockingCeiling,
            crate::ceilings::Axis::Termination => CheckingRefusalKind::ExceededTerminationCeiling,
        };
        error_at(kind, self.message(), self.site.and_then(SourceOrigin::span))
    }
}

pub(super) fn exceeded_reach(
    elaboration: &Elaboration,
    excess: crate::ceilings::Excess,
) -> Checked<ExceededReach> {
    let module = &elaboration.module;
    let permissions = |row: &[crate::ceilings::Permission]| {
        if row.is_empty() {
            return "none".to_owned();
        }
        row.iter()
            .map(|entry| match entry {
                crate::ceilings::Permission::Entry(
                    terminal_psi::TerminalCallableInvocation::Parameter(position),
                ) => {
                    format!("parameter {}", u64::from(*position) + 1)
                }
                crate::ceilings::Permission::Entry(
                    terminal_psi::TerminalCallableInvocation::ProjectedParameter {
                        parameter,
                        path,
                    },
                ) => format!(
                    "parameter {}{}",
                    u64::from(*parameter) + 1,
                    semantic_vocabulary::display_invocation_path(path)
                ),
                crate::ceilings::Permission::Entry(
                    terminal_psi::TerminalCallableInvocation::Service(service),
                ) => module
                    .interfaces
                    .services
                    .iter()
                    .find(|declaration| declaration.id == *service)
                    .and_then(|declaration| module.identities.text(declaration.identity))
                    .unwrap_or("an unnamed service")
                    .to_owned(),
                crate::ceilings::Permission::MaySuspend => "suspension".to_owned(),
                crate::ceilings::Permission::MayBlock => "blocking".to_owned(),
                crate::ceilings::Permission::MayDiverge => "nontermination".to_owned(),
            })
            .collect::<Vec<_>>()
            .join(" + ")
    };
    let machine_name = |machine: MachineId| {
        elaboration
            .names
            .get(machine)
            .map(|names| names.machine.as_str())
            .filter(|name| !name.is_empty())
            .unwrap_or("a machine")
    };
    let callee = match excess.callee {
        terminal_check_tables::edges::Callee::Declared(
            semantic_vocabulary::TargetMachineCallable::Machine(callee),
        ) => machine_name(callee).to_owned(),
        terminal_check_tables::edges::Callee::Declared(
            semantic_vocabulary::TargetMachineCallable::Boundary(callee),
        ) => module
            .boundary_machine(callee)
            .and_then(|declaration| module.identities.text(declaration.identity))
            .unwrap_or("a boundary requirement")
            .to_owned(),
        terminal_check_tables::edges::Callee::Selected { callable } => {
            format!("evaluated callable value {}", callable.get())
        }
    };
    let ceiling_description = match excess.axis {
        crate::ceilings::Axis::Reach => {
            format!("reaches `{}`", permissions(&excess.ceiling))
        }
        crate::ceilings::Axis::Entries => {
            format!("invokes `{}`", permissions(&excess.ceiling))
        }
        crate::ceilings::Axis::Suspension => "permits no suspension".to_owned(),
        crate::ceilings::Axis::Blocking => "permits no blocking".to_owned(),
        crate::ceilings::Axis::Termination => "guarantees termination".to_owned(),
    };
    let site = match elaboration.sources.get(excess.machine) {
        Some(sources) => Some(source_of(sources, excess.machine, excess.at)?),
        None => None,
    };
    Ok(ExceededReach {
        axis: excess.axis,
        machine: excess.machine,
        at: excess.at,
        site,
        statement: format!(
            "machine `{}` {ceiling_description} but its call of `{callee}` contributes `{}`, which adds `{}`",
            machine_name(excess.machine),
            permissions(&excess.contributes),
            permissions(&excess.outside),
        ),
    })
}

/// One loan that may not be formed where it is: a call that lends storage
/// another of its arguments lends with an incompatible access, or an
/// exclusive reborrow of storage held shared. A compile error of the program
/// of the same standing as an unproved obligation; it is a resource judgment
/// with no certificate (`places::loans`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConflictingUse {
    pub machine: MachineId,
    /// The row of a conflicting formation. A successor forwards its existing loans.
    pub loan: Option<ObligationId>,
    pub conflict: crate::LoanConflict,
    /// Where the call that forms it arises in the source.
    pub site: SourceOrigin,
    /// What the conflict is, naming the callee and binding when retained.
    /// Diagnostic text only.
    pub statement: String,
}

impl ConflictingUse {
    pub fn message(&self) -> String {
        format!("{} (conflicting loans)", self.statement)
    }

    /// The `Reject` diagnostic.
    pub fn reject_diagnostic(&self) -> Diagnostic {
        error_at(
            CheckingRefusalKind::ConflictingLoan,
            self.message(),
            self.site.span(),
        )
    }
}

/// The statement of one conflict: "state
/// `two` receives `y` as mutable more than once", where `two` is the
/// callee as declared. The callee's name and the lent binding come from the
/// reader's names; without them the statement names no binding.
pub(super) fn conflict_statement(
    elaboration: &Elaboration,
    machine: MachineId,
    tables: &terminal_check_tables::MachineTables,
    site: SourceOrigin,
    conflict: &crate::ConflictingLoan,
) -> String {
    let callee = conflict
        .invocation
        .and_then(|invocation| tables.invocations.get(invocation))
        .and_then(|row| match row.callee {
            terminal_check_tables::edges::Callee::Declared(
                semantic_vocabulary::TargetMachineCallable::Machine(callee),
            ) => Some(callee),
            terminal_check_tables::edges::Callee::Selected { .. }
            | terminal_check_tables::edges::Callee::Declared(
                semantic_vocabulary::TargetMachineCallable::Boundary(_),
            ) => None,
        })
        .and_then(|callee| elaboration.names.get(callee))
        .map(|names| names.machine.clone())
        .filter(|state| !state.is_empty());
    let lender = site.span().and_then(|span| {
        elaboration
            .names
            .get(machine)
            .and_then(|names| names.lender(span, conflict.position))
            .map(str::to_owned)
    });
    let how = match conflict.conflict {
        crate::LoanConflict::TwiceExclusive => "as mutable more than once",
        crate::LoanConflict::ExclusiveAndShared => "as both mutable and read-only",
        crate::LoanConflict::ExclusiveOfShared => {
            "as mutable through a shared reference, which grants no mutation"
        }
        crate::LoanConflict::ObserveWhileExclusive => {
            return "storage is observed outside its live exclusive reference".into();
        }
        crate::LoanConflict::ChangeWhileBorrowed => {
            return "storage is changed while a conflicting reference remains live".into();
        }
        crate::LoanConflict::ReleaseBeforeChildren => {
            return "reference release precedes its complete child-loan closure".into();
        }
        crate::LoanConflict::AccessExceedsParent => {
            return "reborrow exceeds the access of its actual source path".into();
        }
    };
    let mut statement = match (callee, lender) {
        (Some(state), Some(lender)) => format!("state `{state}` receives `{lender}` {how}"),
        (Some(state), None) => format!("state `{state}` receives one place {how}"),
        (None, Some(lender)) => format!("a borrow uses `{lender}` {how}"),
        (None, None) => format!("a borrow uses one place {how}"),
    };
    if let Some(earlier) = conflict.earlier_loan
        && let Some(span) = elaboration
            .sources
            .get(machine)
            .and_then(|s| s.obligations.get(earlier))
            .and_then(|s| s.span())
        && let Some(terminal_check_tables::names::Binder::Local(name)) =
            elaboration.names.get(machine).and_then(|n| n.binder(span))
    {
        statement.push_str(&format!(" while local borrow `{name}` is still active"));
    }
    statement
}

/// The obligation kind as a diagnostic names it. Clause positions count from
/// one, as the source does.
pub(super) fn describe_kind(kind: ObligationKind) -> String {
    match kind {
        ObligationKind::ExecutableMembership { .. } => String::from("retained domain membership"),
        ObligationKind::IrrefutableCase { .. } => String::from("irrefutable case binding"),
        ObligationKind::IntegerWidthPositive { .. } => String::from("positive integer width"),
        ObligationKind::RecordIndexCompatibility { .. } => {
            String::from("same-family record index compatibility")
        }
        ObligationKind::OperationSafety { .. } => String::from("operation safety"),
        ObligationKind::TheoremRequirement { clause, .. } => {
            format!("premise {} of the supplied theorem", u64::from(clause) + 1)
        }
        ObligationKind::CallRequirement { clause, .. } => {
            format!(
                "requires clause {} of the called machine",
                u64::from(clause) + 1
            )
        }
        ObligationKind::CollectionRequirement { clause, .. } => {
            format!(
                "requires clause {} of the collection operation",
                u64::from(clause) + 1
            )
        }
        ObligationKind::NormalGuarantee { clause, .. } => {
            format!(
                "ensures clause {} on a normal return",
                u64::from(clause) + 1
            )
        }
        ObligationKind::PublishedGuarantee { clause } => {
            format!("ensures clause {}", u64::from(clause) + 1)
        }
        ObligationKind::DataDomain { clause, .. } => {
            format!("requires clause {} of a data type", u64::from(clause) + 1)
        }
        ObligationKind::ArrivalInvariant { .. } => String::from("block invariant"),
        ObligationKind::CrashCoverage { .. } => String::from("crash coverage"),
        ObligationKind::WellFoundedness { .. } | ObligationKind::RankComparison { .. } => {
            String::from("termination")
        }
        ObligationKind::Claim { .. }
        | ObligationKind::Loan { .. }
        | ObligationKind::RestorationWindow { .. }
        | ObligationKind::DomainDebt { .. }
        | ObligationKind::EstablishmentDebt { .. } => String::from("conserved obligation"),
    }
}

pub(super) fn reject_formations(
    formations: Vec<terminal_check_tables::compilation::CallableFormationFailure>,
) -> RouteVerdict {
    RouteVerdict::Rejected {
        formations,
        violations: Vec::new(),
        unproved: Vec::new(),
        unestablished: Vec::new(),
        conflicts: Vec::new(),
        exceeded: Vec::new(),
    }
}

/// Where an operation, edge or block arises in the source, from
/// elaboration's own correspondence; a position is never guessed.
/// Where construct `at` arises in the source, when the correspondence keeps
/// a row for it.
pub(super) fn site_of(
    sources: &terminal_check_tables::program::MachineSources,
    at: Construct,
) -> Option<SourceOrigin> {
    match at {
        Construct::Operation(operation) => sources.operations.get(operation),
        Construct::Edge(edge) => sources.edges.get(edge),
        Construct::Block(block) => sources.blocks.get(block),
        Construct::Obligation(obligation) => sources.obligations.get(obligation),
        Construct::Machine
        | Construct::Value(_)
        | Construct::Place(_)
        | Construct::Invocation(_) => None,
    }
    .copied()
}

/// The names and source correspondence of one judged compilation part, used
/// to say where a refusal is. A refusal leaves the checker as a diagnostic
/// that a person must be able to find, even inside a dependency such as
/// `system`: `locate` names its machine and, when the refusal has no span of
/// its own, places it at its construct or else at the machine's declaration.
/// Machine identities are local to one part, so a roster serves only the
/// refusals of the elaboration it was taken from.
#[derive(Clone, Copy)]
pub(crate) struct Roster<'a> {
    pub(super) names: &'a arena::IdTable<MachineId, terminal_check_tables::names::MachineNames>,
    pub(super) sources:
        &'a arena::IdTable<MachineId, terminal_check_tables::program::MachineSources>,
}

impl<'a> Roster<'a> {
    pub(crate) fn of(elaboration: &'a Elaboration) -> Self {
        Self {
            names: &elaboration.names,
            sources: &elaboration.sources,
        }
    }

    pub(crate) fn locate(self, mut refused: Refusal) -> Refusal {
        let terminal_check_tables::RefusalSite::Machine(machine, concerns) = refused.site else {
            return refused;
        };
        let names = self.names.get(machine);
        if refused.source_span.is_none() {
            refused.source_span = self
                .sources
                .get(machine)
                .and_then(|sources| site_of(sources, concerns))
                .and_then(SourceOrigin::authored_span)
                .or_else(|| names.and_then(|names| names.declared));
        }
        if let Some(name) = names
            .map(|names| names.machine.as_str())
            .filter(|name| !name.is_empty())
        {
            refused.detail.push_str(&format!(" in machine `{name}`"));
        }
        refused
    }
}

pub(super) fn source_of(
    sources: &terminal_check_tables::program::MachineSources,
    machine: MachineId,
    at: Construct,
) -> Checked<SourceOrigin> {
    site_of(sources, at).ok_or_else(|| {
        refusal(
            RefusalReason::ForeignIdentity,
            machine,
            at,
            "a use of storage has no source correspondence",
        )
    })
}

pub(super) fn fall_back_or_defect(refused: Refusal) -> Checked<RouteVerdict> {
    let (reason, site) = (refused.reason, refused.site);
    match (reason, site) {
        (RefusalReason::Unsupported, _) => Ok(RouteVerdict::FallBack(refused)),
        (
            RefusalReason::ConflictingLoan(conflict),
            terminal_check_tables::RefusalSite::Machine(machine, _),
        ) => {
            let site = refused.source_span.map(SourceOrigin::Authored).unwrap_or(
                SourceOrigin::Unpositioned(
                    terminal_check_tables::program::Unpositioned::SpanAbsent,
                ),
            );
            Ok(RouteVerdict::Rejected {
                formations: Vec::new(),
                violations: Vec::new(),
                unproved: Vec::new(),
                unestablished: Vec::new(),
                conflicts: vec![ConflictingUse {
                    machine,
                    loan: None,
                    conflict,
                    site,
                    statement: refused.detail,
                }],
                exceeded: Vec::new(),
            })
        }
        // Elaboration or discharge refused the closure outright because some
        // storage is used unestablished: a rejection of the program, with no
        // source correspondence to look its construct up in.
        (
            RefusalReason::Unestablished,
            terminal_check_tables::RefusalSite::Machine(machine, at),
        ) => Ok(RouteVerdict::Rejected {
            formations: Vec::new(),
            violations: Vec::new(),
            unproved: Vec::new(),
            unestablished: vec![UnestablishedUse {
                machine,
                at,
                site: refused.source_span.map(SourceOrigin::Authored),
                detail: refused.detail,
                declared: None,
            }],
            conflicts: Vec::new(),
            exceeded: Vec::new(),
        }),
        // A language rule failed at the source position retained by the
        // reader or the lowered-form checker.
        (RefusalReason::Violation, terminal_check_tables::RefusalSite::Machine(machine, _)) => {
            Ok(RouteVerdict::Rejected {
                formations: Vec::new(),
                violations: vec![RuleViolation {
                    machine,
                    site: refused.source_span,
                    statement: refused.detail,
                }],
                unproved: Vec::new(),
                unestablished: Vec::new(),
                conflicts: Vec::new(),
                exceeded: Vec::new(),
            })
        }
        _ => Err(refused),
    }
}

/// A published `ensures` clause fails because a return's own guarantee
/// failed, and that return is already reported with its own site. The
/// clause is kept only when no return of it is reported.
pub(super) fn without_restated_clauses(
    unproved: Vec<UnprovedObligation>,
) -> Vec<UnprovedObligation> {
    let restated = |candidate: &UnprovedObligation| {
        matches!(candidate.kind, ObligationKind::PublishedGuarantee { .. })
            && unproved.iter().any(|exit| {
                exit.machine == candidate.machine
                    && matches!(
                        exit.kind,
                        ObligationKind::NormalGuarantee { published, .. }
                            if candidate.source == ObligationSource::Lowered(published)
                    )
            })
    };
    let keep: Vec<bool> = unproved.iter().map(|entry| !restated(entry)).collect();
    unproved
        .into_iter()
        .zip(keep)
        .filter_map(|(entry, keep)| keep.then_some(entry))
        .collect()
}
