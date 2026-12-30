// Defines verdict rejection payloads, maps machine-local constructs to source spans via `Roster`, converts refusals into `RouteVerdict`s, and formats user-facing rejection diagnostics.

use diagnostics::{CheckingRefusalKind, Diagnostic};
use semantic_vocabulary::{MachineId, ObligationId};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::program::{Elaboration, SourceOrigin, Unpositioned};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason, UnprovedCause};

use super::RouteVerdict;
use crate::refusal;

/// Builds a rejection error, attaching a source span when known.
#[cold]
#[inline(never)]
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
        ObligationKind::AssemblyInstructionContract { .. } => {
            CheckingRefusalKind::UnprovedAssemblyInstructionContract
        }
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

/// Where an unproved requirement came from. Lowered rows exist before
/// checking; private-cell progress checks arise only after the call path
/// identifies the storage and its writers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObligationSource {
    Lowered(ObligationId),
    SynchronizationProgress(semantic_vocabulary::OperationId),
}

/// A requirement the prover could not prove.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnprovedObligation {
    pub machine: MachineId,
    pub source: ObligationSource,
    pub kind: ObligationKind,
    /// Source location of the requirement from elaboration's source map.
    pub site: SourceOrigin,
    pub cause: UnprovedCause,
    /// Detail from the prover or kernel. Diagnostic text only.
    pub detail: std::sync::Arc<str>,
    /// Human-readable description of what failed (from `describe`), e.g.
    /// "cannot prove requires contract for call halve from run: count > 1".
    pub statement: std::sync::Arc<str>,
    /// Consumption point where an open invariant window failed to re-prove its
    /// data clause. When `Some`, `site` is the write that opened the window
    /// (`wiki/spec/language/dependent_values.md`: "An unclosed window rejects
    /// with both the opening write or storage cast and the failing
    /// consumption point.").
    pub consumed: Option<ConsumptionSite>,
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
    /// Formats what failed and why (cause and prover note). For an unclosed
    /// window, states that a prior write left the clause unproved, never that
    /// it is false.
    #[cold]
    #[inline(never)]
    pub fn message(&self) -> String {
        let suffix = match self.consumed {
            None if self.statement.ends_with('.') => "",
            None => ".",
            Some(consumption) => match consumption.site {
                SourceOrigin::Unpositioned(Unpositioned::ImplicitReturn) => "the implicit return",
                SourceOrigin::Authored(_) | SourceOrigin::Unpositioned(_) => "this use",
            },
        };
        let (window, consequence) = if self.consumed.is_some() {
            (
                " inside an open default-domain invariant window: a prior write left the clause unproved and ",
                " consumes the value before it is proved again",
            )
        } else {
            ("", "")
        };
        [
            self.statement.as_ref(),
            window,
            suffix,
            consequence,
            " (",
            self.cause.describe(),
            ": ",
            &self.detail,
            ")",
        ]
        .concat()
    }

    /// Builds the `Reject` diagnostic for `RouteVerdict::Rejected`. Do not use
    /// for `Incomplete` (see module comment). Places unclosed-window errors at
    /// the consumption point; `opening_diagnostic` points to the opening write.
    #[cold]
    #[inline(never)]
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

    /// Secondary diagnostic for an unclosed window, pointing to the write that
    /// opened it.
    #[cold]
    #[inline(never)]
    pub fn opening_diagnostic(&self) -> Option<Diagnostic> {
        self.consumed?;
        Some(error_at(
            CheckingRefusalKind::InvariantWindowOpening,
            format!(
                "cannot prove that this write preserves invariant {}",
                describe_kind(self.kind)
            ),
            self.site.span(),
        ))
    }
}

/// A storage use that is not initialized on every reaching path: zeroed gated
/// storage, an inactive sum payload, or a dispatch missing a declared case.
/// (`wiki/spec/language/dependent_values.md`: "Otherwise the type is gated:
/// construction or checked qualification must establish the domain before
/// observation.")
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnestablishedUse {
    pub machine: MachineId,
    /// Operation, edge, or block that uses the storage.
    pub at: Construct,
    /// Source location of `at`, or `None` when elaboration failed before
    /// building a source map; positions are never guessed.
    pub site: Option<SourceOrigin>,
    /// Failure explanation. Diagnostic text only.
    pub detail: std::sync::Arc<str>,
    /// The declaration or exclusive recast that opened the establishment window.
    pub declared: Option<SourceOrigin>,
}

impl UnestablishedUse {
    /// Formats the message with a stable prefix for test expectations.
    #[cold]
    #[inline(never)]
    pub fn message(&self) -> String {
        ["unestablished storage: ", &self.detail].concat()
    }

    /// The `Reject` diagnostic.
    #[cold]
    #[inline(never)]
    pub fn reject_diagnostic(&self) -> Diagnostic {
        error_at(
            CheckingRefusalKind::UnestablishedStorage,
            self.message(),
            self.site.and_then(SourceOrigin::span),
        )
    }

    /// Point back to the declaration or recast that left validity to be proved.
    #[cold]
    #[inline(never)]
    pub fn opening_note(&self) -> Option<Diagnostic> {
        let span = self.declared?.span()?;
        Some(
            Diagnostic::note("the storage first requires proof of its invariant here")
                .with_source_span(span),
        )
    }
}

/// A language rule broken by the program, caught directly by the source reader
/// or lowered-form checker without a scalar proof check. Maps to "failed source
/// checking" in `wiki/spec/build/compiler_request.md` ("Outcomes").
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuleViolation {
    pub machine: MachineId,
    /// Source span of the violation, or `None` if the node has no span.
    pub site: Option<source_text::SourceSpan>,
    /// Rule broken and why. Diagnostic text only.
    pub statement: std::sync::Arc<str>,
}

impl RuleViolation {
    #[cold]
    #[inline(never)]
    pub fn message(&self) -> String {
        self.statement.as_ref().to_owned()
    }

    /// The `Reject` diagnostic.
    #[cold]
    #[inline(never)]
    pub fn reject_diagnostic(&self) -> Diagnostic {
        error_at(
            CheckingRefusalKind::RuleViolation,
            self.message(),
            self.site,
        )
    }
}

/// A call that exceeds its caller's declared ceiling (service reach, `invokes`,
/// suspension, blocking, or termination). Reports the call, the excess
/// requirements, and the ceiling (effects.md).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExceededReach {
    pub axis: crate::ceilings::Axis,
    pub machine: MachineId,
    /// The call operation or edge.
    pub at: Construct,
    pub site: Option<SourceOrigin>,
    /// Diagnostic text only.
    pub statement: std::sync::Arc<str>,
}

impl ExceededReach {
    #[cold]
    #[inline(never)]
    pub fn message(&self) -> String {
        let suffix = match self.axis {
            crate::ceilings::Axis::Reach => " (service reach)",
            crate::ceilings::Axis::Entries => " (synchronous invocation)",
            crate::ceilings::Axis::Suspension => " (suspension)",
            crate::ceilings::Axis::Blocking => " (blocking)",
            crate::ceilings::Axis::Termination => " (termination)",
        };
        [self.statement.as_ref(), suffix].concat()
    }

    /// The `Reject` diagnostic.
    #[cold]
    #[inline(never)]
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
                ) => elaboration
                    .service_display_name(*service)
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
            .map(|names| names.machine.as_ref())
            .filter(|name| !name.is_empty())
            .unwrap_or("a machine")
    };
    use crate::ceilings::Contributor;
    use terminal_check_tables::edges::Callee;
    let contribution = match excess.contributor {
        Contributor::Call(Callee::Declared(
            semantic_vocabulary::TargetMachineCallable::Machine(id),
        )) => {
            format!("its call of `{}`", machine_name(id))
        }
        Contributor::Call(Callee::Declared(
            semantic_vocabulary::TargetMachineCallable::Boundary(id),
        )) => {
            let name = elaboration
                .boundary_display_name(id)
                .unwrap_or("a boundary requirement");
            match elaboration
                .boundary_files
                .iter()
                .find(|(boundary, _)| *boundary == id)
            {
                Some((_, file)) => format!("its call of `{file}::{name}`"),
                None => format!("its call of `{name}`"),
            }
        }
        Contributor::Call(Callee::Selected { callable }) => {
            format!("its call of `evaluated callable value {}`", callable.get())
        }
        Contributor::Operation(name) => format!("its operation `{name}`"),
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
    let caller = machine_name(excess.machine);
    let statement = if excess.axis == crate::ceilings::Axis::Termination {
        match excess.contributor {
            Contributor::Call(Callee::Declared(
                semantic_vocabulary::TargetMachineCallable::Machine(id),
            )) => format!(
                "machine `{caller}` guarantees termination but calls `{}`, which does not; declare `terminates?` on `{caller}`",
                machine_name(id),
            ),
            Contributor::Call(Callee::Declared(
                semantic_vocabulary::TargetMachineCallable::Boundary(id),
            )) => {
                let callee = elaboration
                    .boundary_display_name(id)
                    .unwrap_or("a boundary service");
                format!(
                    "machine `{caller}` guarantees termination but calls `{callee}`, which does not; declare `terminates?` on `{caller}`"
                )
            }
            Contributor::Call(Callee::Selected { callable }) => format!(
                "machine `{caller}` guarantees termination but calls `evaluated callable value {}`, which does not; declare `terminates?` on `{caller}`",
                callable.get(),
            ),
            Contributor::Operation(name) => format!(
                "machine `{caller}` {ceiling_description} but its operation `{name}` contributes `{}`, which adds `{}`",
                permissions(&excess.contributes),
                permissions(&excess.outside),
            ),
        }
    } else {
        format!(
            "machine `{caller}` {ceiling_description} but {contribution} contributes `{}`, which adds `{}`",
            permissions(&excess.contributes),
            permissions(&excess.outside),
        )
    };
    Ok(ExceededReach {
        axis: excess.axis,
        machine: excess.machine,
        at: excess.at,
        site,
        statement: std::sync::Arc::from(statement),
    })
}

/// A borrow that conflicts with another active borrow or access rule (e.g.
/// aliasing mutable arguments, or mutably reborrowing shared storage). Checked
/// as a resource error with no proof evidence (`places::loans`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConflictingUse {
    pub machine: MachineId,
    /// Borrow requirement row for a conflicting formation; `None` when forwarded.
    pub loan: Option<ObligationId>,
    pub conflict: crate::LoanConflict,
    /// Source location of the call forming the borrow.
    pub site: SourceOrigin,
    /// Description naming the callee and binding when known. Diagnostic text only.
    pub statement: std::sync::Arc<str>,
}

impl ConflictingUse {
    #[cold]
    #[inline(never)]
    pub fn message(&self) -> String {
        [self.statement.as_ref(), " (conflicting loans)"].concat()
    }

    /// The `Reject` diagnostic.
    #[cold]
    #[inline(never)]
    pub fn reject_diagnostic(&self) -> Diagnostic {
        error_at(
            CheckingRefusalKind::ConflictingLoan,
            self.message(),
            self.site.span(),
        )
    }
}

/// A named owned local gets a storage operation at its initializer. Look up
/// the binder there so a later transfer names the local that now holds it.
pub(super) fn owned_local_name<'a>(
    body: &terminal_psi::TerminalMachine,
    sources: &terminal_check_tables::program::MachineSources,
    names: &'a terminal_check_tables::names::MachineNames,
    place: semantic_vocabulary::PlaceId,
) -> Option<&'a str> {
    let span = if let Some((home, _)) = body.producing_operation(place) {
        if !matches!(
            home.kind,
            terminal_psi::OperationKind::EstablishStructuralLocal {}
        ) {
            return None;
        }
        sources.operations.get(home.id)?.span()?
    } else if let Some(declaration) = body.structural_place(place)
        && let semantic_vocabulary::StructuralPlaceKind::BlockParameter { block, .. } =
            declaration.kind
    {
        sources.blocks.get(block)?.span()?
    } else {
        return None;
    };
    match names.binder(span)? {
        terminal_check_tables::names::Binder::Local(name) => Some(name),
        terminal_check_tables::names::Binder::ReturnValue => None,
    }
}

fn retained_access_conflict(
    elaboration: &Elaboration,
    machine: MachineId,
    conflict: &crate::ConflictingLoan,
) -> Option<String> {
    let body = elaboration.module.machine(machine)?;
    let sources = elaboration.sources.get(machine)?;
    let names = elaboration.names.get(machine)?;
    let access = conflict.retained_access.as_ref()?;
    let describe = |location: &terminal_semantics::descriptor_lifetimes::DescriptorLocation| {
        let local = owned_local_name(body, sources, names, location.root)?;
        let value_type = body.structural_place_type(location.root)?;
        let path = terminal_psi::types::descriptor_locations::canonical_path(&location.path)?;
        Some(crate::reports::describe::named_path(
            &elaboration.module,
            value_type,
            local,
            path,
        ))
    };
    let holder = describe(&access.holder)?;
    let Construct::Operation(id) = conflict.at else {
        return None;
    };
    let operation = body.operation(id)?;
    if conflict.conflict == crate::LoanConflict::ChangeWhileBorrowed
        && matches!(
            operation.kind,
            terminal_psi::OperationKind::MoveStructuralField { .. }
                | terminal_psi::OperationKind::MoveStructuralValue { .. }
        )
    {
        return Some(format!(
            "the destination of this move receives an owned value while local borrow `{holder}` is still active"
        ));
    }
    let verb = match conflict.conflict {
        crate::LoanConflict::ObserveWhileExclusive => "reads",
        crate::LoanConflict::ChangeWhileBorrowed => "mutates",
        crate::LoanConflict::TwiceExclusive
        | crate::LoanConflict::ExclusiveAndShared
        | crate::LoanConflict::ExclusiveOfShared
        | crate::LoanConflict::ReleaseBeforeChildren
        | crate::LoanConflict::AccessExceedsParent => return None,
    };
    let target = describe(access.target.as_ref()?)?;
    Some(format!(
        "{verb} `{target}` while local borrow `{holder}` is still active"
    ))
}

/// Formats one borrow conflict (e.g. "state `two` receives `y` as mutable more
/// than once"), omitting callee or binding names when unavailable.
#[cold]
#[inline(never)]
pub(super) fn conflict_statement(
    elaboration: &Elaboration,
    machine: MachineId,
    tables: &terminal_check_tables::MachineTables,
    site: SourceOrigin,
    conflict: &crate::ConflictingLoan,
    conflicts: &[crate::ConflictingLoan],
) -> String {
    // The operation and its loan have separate source sites. At the operation
    // describe the conflicting argument, at its formation also name the holder.
    let paired =
        if let (crate::LoanConflict::ObserveWhileExclusive, Construct::Operation(operation)) =
            (conflict.conflict, conflict.at)
        {
            conflicts.iter().find(|other| {
                other.earlier_loan == Some(conflict.loan)
                    && other.conflict == crate::LoanConflict::TwiceExclusive
                    && other
                        .invocation
                        .and_then(|id| tables.invocations.get(id))
                        .is_some_and(|row| {
                            row.site == semantic_vocabulary::InvocationSite::Operation(operation)
                        })
            })
        } else {
            None
        };
    let conflict = paired.unwrap_or(conflict);
    let invocation = conflict
        .invocation
        .and_then(|id| tables.invocations.get(id));
    let call_span = invocation.and_then(|row| {
        let semantic_vocabulary::InvocationSite::Operation(operation) = row.site else {
            return None;
        };
        elaboration
            .sources
            .get(machine)?
            .operations
            .get(operation)?
            .span()
    });
    let callee = invocation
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
    let lender = call_span.or_else(|| site.span()).and_then(|span| {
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
            if let Construct::Operation(operation) = conflict.at
                && let Some(body) = elaboration.module.machine(machine)
                && body.operation(operation).is_some_and(|row| {
                    matches!(
                        row.kind,
                        terminal_psi::OperationKind::StorageAddress { .. }
                            | terminal_psi::OperationKind::StorageAlignment { .. }
                    )
                })
                && let Some(span) = elaboration
                    .sources
                    .get(machine)
                    .and_then(|sources| sources.obligations.get(conflict.loan))
                    .and_then(|origin| origin.span())
                && let Some(terminal_check_tables::names::Binder::Local(name)) = elaboration
                    .names
                    .get(machine)
                    .and_then(|names| names.binder(span))
            {
                return format!(
                    "storage is observed outside its live exclusive reference: a borrow uses one place as both mutable and read-only while local borrow `{name}` is still active"
                );
            }
            return retained_access_conflict(elaboration, machine, conflict).unwrap_or_else(|| {
                "storage is observed outside its live exclusive reference".into()
            });
        }
        crate::LoanConflict::ChangeWhileBorrowed => {
            let reason = "storage is changed while a conflicting reference remains live";
            return match retained_access_conflict(elaboration, machine, conflict) {
                Some(detail) => format!("{reason}. This operation {detail}"),
                None => reason.into(),
            };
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
    if paired.is_none()
        && let Some(earlier) = conflict.earlier_loan
        && let Some(span) = elaboration
            .sources
            .get(machine)
            .and_then(|source_map| source_map.obligations.get(earlier))
            .and_then(|obligation_source| obligation_source.span())
        && let Some(terminal_check_tables::names::Binder::Local(name)) = elaboration
            .names
            .get(machine)
            .and_then(|name_table| name_table.binder(span))
    {
        statement.push_str(&format!(" while local borrow `{name}` is still active"));
    }
    statement
}

/// Human-readable name for an obligation kind, with 1-based clause indices.
#[cold]
#[inline(never)]
pub(super) fn describe_kind(kind: ObligationKind) -> String {
    match kind {
        ObligationKind::ExecutableMembership { .. } => String::from("retained domain membership"),
        ObligationKind::IrrefutableCase { .. } => String::from("irrefutable case binding"),
        ObligationKind::IntegerWidthPositive { .. } => String::from("positive integer width"),
        ObligationKind::RecordIndexCompatibility { .. } => {
            String::from("same-family record index compatibility")
        }
        ObligationKind::OperationSafety { .. } => String::from("operation safety"),
        ObligationKind::AssemblyInstructionContract { check, .. } => match check {
            terminal_check_tables::obligations::AssemblyInstructionCheck::Cr3RootAddress => {
                String::from("CR3 page-table root address")
            }
            terminal_check_tables::obligations::AssemblyInstructionCheck::IretCanonicalRip => {
                String::from("iretq canonical RIP")
            }
            terminal_check_tables::obligations::AssemblyInstructionCheck::IretCanonicalRsp => {
                String::from("iretq canonical RSP")
            }
            terminal_check_tables::obligations::AssemblyInstructionCheck::IretSelectors => {
                String::from("iretq privilege segment selectors")
            }
            terminal_check_tables::obligations::AssemblyInstructionCheck::TrapSafeRflags => {
                String::from("trap-exit safe RFLAGS")
            }
            terminal_check_tables::obligations::AssemblyInstructionCheck::SysretCanonicalUserRip => {
                String::from("sysret canonical user RIP")
            }
            terminal_check_tables::obligations::AssemblyInstructionCheck::SysretCanonicalUserRsp => {
                String::from("sysret canonical user RSP")
            }
            terminal_check_tables::obligations::AssemblyInstructionCheck::SysretStarConfiguration => {
                String::from("sysret IA32_STAR configuration")
            }
            terminal_check_tables::obligations::AssemblyInstructionCheck::SysretLstarConfiguration => {
                String::from("sysret IA32_LSTAR configuration")
            }
            terminal_check_tables::obligations::AssemblyInstructionCheck::MsrSealedEntryIndex => {
                String::from("wrmsr sealed entry-stub target MSR")
            }
            terminal_check_tables::obligations::AssemblyInstructionCheck::FxStateBufferAlignment => {
                String::from("fxsave64/fxrstor64 16-byte buffer alignment")
            }
        },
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

/// Returns the source origin for `at` if recorded; never guesses a position.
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
}

/// Machine names and source map for one compilation unit, used to locate
/// refusals (including inside dependencies such as `system`). `locate` appends
/// the machine name and falls back to the construct or declaration span when
/// missing. Machine IDs are unit-local, so use a roster only for its own
/// elaboration.
#[derive(Clone, Copy)]
pub(crate) struct Roster<'a> {
    pub(super) names: &'a terminal_check_tables::CheckingRows<
        MachineId,
        terminal_check_tables::names::MachineNames,
    >, // Unit-local; valid only for the elaboration that owns these `MachineId`s.
    pub(super) sources: &'a terminal_check_tables::CheckingRows<
        MachineId,
        terminal_check_tables::program::MachineSources,
    >, // Unit-local; valid only for the same elaboration.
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
            .map(|names| names.machine.as_ref())
            .filter(|name| !name.is_empty())
        {
            refused.detail = format!("{} in machine `{name}`", refused.detail).into_boxed_str();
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
        (RefusalReason::Unsupported, _) => Ok(RouteVerdict::Unsupported(refused)),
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
                    statement: std::sync::Arc::from(refused.detail),
                }],
                exceeded: Vec::new(),
            })
        }
        // Elaboration or checking rejected unestablished storage outright,
        // without a source map to look up the construct.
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
                detail: std::sync::Arc::from(refused.detail),
                declared: None,
            }],
            conflicts: Vec::new(),
            exceeded: Vec::new(),
        }),
        // A language rule failed at the span recorded by the reader or checker.
        (
            RefusalReason::ExceededCeiling(axis),
            terminal_check_tables::RefusalSite::Machine(machine, at),
        ) => Ok(RouteVerdict::Rejected {
            formations: Vec::new(),
            violations: Vec::new(),
            unproved: Vec::new(),
            unestablished: Vec::new(),
            conflicts: Vec::new(),
            exceeded: vec![ExceededReach {
                axis,
                machine,
                at,
                site: refused.source_span.map(SourceOrigin::Authored),
                statement: std::sync::Arc::from(refused.detail),
            }],
        }),
        (RefusalReason::Violation, terminal_check_tables::RefusalSite::Machine(machine, _)) => {
            Ok(RouteVerdict::Rejected {
                formations: Vec::new(),
                violations: vec![RuleViolation {
                    machine,
                    site: refused.source_span,
                    statement: std::sync::Arc::from(refused.detail),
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

/// Drops a published `ensures` failure when a failing return edge already
/// reports it at its own site.
pub(super) fn without_restated_clauses(
    mut unproved: Vec<UnprovedObligation>,
) -> Vec<UnprovedObligation> {
    if unproved.len() <= 1
        || !unproved
            .iter()
            .any(|entry| matches!(entry.kind, ObligationKind::PublishedGuarantee { .. }))
    {
        return unproved;
    }
    let mut normal_targets: Vec<(MachineId, ObligationId)> = unproved
        .iter()
        .filter_map(|exit| match exit.kind {
            ObligationKind::NormalGuarantee { published, .. } => Some((exit.machine, published)),
            ObligationKind::Claim { .. }
            | ObligationKind::Loan { .. }
            | ObligationKind::RestorationWindow { .. }
            | ObligationKind::DomainDebt { .. }
            | ObligationKind::EstablishmentDebt { .. }
            | ObligationKind::ExecutableMembership { .. }
            | ObligationKind::IrrefutableCase { .. }
            | ObligationKind::IntegerWidthPositive { .. }
            | ObligationKind::RecordIndexCompatibility { .. }
            | ObligationKind::TheoremRequirement { .. }
            | ObligationKind::CallRequirement { .. }
            | ObligationKind::CollectionRequirement { .. }
            | ObligationKind::OperationSafety { .. }
            | ObligationKind::AssemblyInstructionContract { .. }
            | ObligationKind::DataDomain { .. }
            | ObligationKind::ArrivalInvariant { .. }
            | ObligationKind::PublishedGuarantee { .. }
            | ObligationKind::CrashCoverage { .. }
            | ObligationKind::WellFoundedness { .. }
            | ObligationKind::RankComparison { .. } => None,
        })
        .collect();
    if normal_targets.is_empty() {
        return unproved;
    }
    let use_binary_search = normal_targets.len() > 8;
    if use_binary_search && !normal_targets.is_sorted() {
        normal_targets.sort_unstable();
        normal_targets.dedup();
    }
    unproved.retain(|candidate| {
        if !matches!(candidate.kind, ObligationKind::PublishedGuarantee { .. }) {
            return true;
        }
        let ObligationSource::Lowered(source_obligation) = candidate.source else {
            return true;
        };
        let key = (candidate.machine, source_obligation);
        if use_binary_search {
            normal_targets.binary_search(&key).is_err()
        } else {
            !normal_targets.contains(&key)
        }
    });
    unproved
}
