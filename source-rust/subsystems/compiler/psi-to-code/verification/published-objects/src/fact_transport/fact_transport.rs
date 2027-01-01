// We independently audit semantic fact transport across Stage 00
// (`TerminalModule` + optional `PSIOEVD\0` evidence seals) -> Stage 02
// (`AbstractOperationPlan`) -> Stage 04 (`LegalizedOperationPlan`) -> Stage 06
// (`SelectedInstructionPlan`). Rather than trusting any compiler producer for
// expected facts, we re-extract entry parameter/return bounds and parameter
// orderings directly from `TerminalModule` contracts, check 1-to-1
// `SealedIndexOrder` provenance across every boundary, reconcile exact integer
// arithmetic proof tokens (including commuted operands, equivalent SSA
// definitions, backed non-exact facts, and verified inlined/hoisted/widened/
// register-field operands), and verify `SelectedInstructionProvenance.obligations`
// against known module obligations using flat sorted tables and honest-denominator
// accounting (`supported + unsupported + unresolved + inapplicable == facts_in`).

// Standalone snapshot entry points (`audit_fact_transport_snapshot*`) never
// accept an unverified side table for `origins`; only the bound object verifier
// in `verify_published_objects.rs` supplies independently checked
// `NativeFactTransportTable` origins. Invalidation and discharge counters carry
// no barrier or discharge witnesses in this summary, so they remain counted in
// `unresolved_count()` and fail strict mode.
// Follow audit_snapshot for the stage sequence. contracts reconstructs expected
// facts for ranges and index_seals. legalized_tokens and selected_tokens
// collect the records compared by exact_tokens, using operands, backed_facts
// and inlined_callees to check substitutions. provenance audits obligations.

#[path = "facts/backed_facts.rs"]
mod backed_facts;
#[path = "facts/contracts.rs"]
mod contracts;
#[path = "bounds/entry_lengths.rs"]
mod entry_lengths;
#[path = "tokens/exact_tokens.rs"]
mod exact_tokens;
#[path = "tokens/index_seals.rs"]
mod index_seals;
#[path = "tokens/legalized_tokens.rs"]
mod legalized_tokens;
#[path = "bounds/lengths.rs"]
mod lengths;
#[path = "facts/operands.rs"]
mod operands;
#[path = "facts/provenance.rs"]
mod provenance;
#[path = "bounds/ranges.rs"]
mod ranges;
#[path = "facts/register_fields.rs"]
mod register_fields;
#[path = "tokens/selected_tokens.rs"]
mod selected_tokens;
#[path = "bounds/widening.rs"]
mod widening;

use abstract_operations::AbstractOperationPlan;
use backed_facts::collect_backed_non_exact_facts;
use contracts::independent_extract_machine_facts;
use exact_tokens::{audit_tokens_with_provenance, reconcile_selected_tokens_with_provenance};
use index_seals::{
    check_sealed_index_orders_across_stages, extract_expected_stage00_index_seals,
    index_stage00_index_seals,
};
use legalized_operations::LegalizedOperationPlan;
use legalized_tokens::{
    collect_integer_constants, collect_legalized_exact_tokens, propagate_algebraic_identities,
};
use operands::{OperandDefinitions, record_parameter_lengths, whole_byte_length};
use operation_evidence::value_ranges::{ProvedValueRanges, SealedIndexOrder};
use optimization_core::AcceptedObligationFactIdentity;
use provenance::{
    audit_owned_provenance, collect_module_obligations, collect_selected_provenance_obligations,
};
use ranges::check_machine_ranges_across_stages;
use selected_instructions::SelectedInstructionPlan;
use selected_tokens::{
    build_vreg_source_value_table, collect_selected_exact_tokens,
    extract_selected_exact_instruction,
};
use semantic_vocabulary::{MachineId, ObligationId, OperationId, ValueId};
use terminal_codec::ObligationEvidenceSeal;
use terminal_psi::{TerminalMachine, TerminalModule};

#[cfg(test)]
use selected_tokens::SelectedExactTokenRecord;

pub(super) fn sort_if_needed<T: Ord>(items: &mut [T]) {
    if items.len() > 1 && !items.is_sorted() {
        items.sort_unstable();
    }
}

pub(super) fn sort_by_key_if_needed<T, K: Ord>(items: &mut [T], mut key: impl FnMut(&T) -> K) {
    if items.len() > 1 && !items.is_sorted_by_key(&mut key) {
        items.sort_unstable_by_key(key);
    }
}

// Probe dense 1-based machine slot first, then binary search sorted plans, then
// fall back to linear scan for unsorted synthetic test plans.

/// Exact arithmetic operator kind tracked across Stage 04 -> Stage 06 proof tokens.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ExactArithmeticKind {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    ShiftLeft,
    ShiftRight,
}

impl ExactArithmeticKind {
    const fn is_commutative(self) -> bool {
        matches!(self, Self::Add | Self::Multiply)
    }
}

/// Independent audit violation categories matching the project mutation taxonomy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FactTransportViolation {
    /// `MUT-1`: An established fact, order, seal, or required exact token vanished
    /// across a stage boundary without an authorized disposition.
    UnexplainedLoss {
        stage_boundary: &'static str,
        machine: MachineId,
        detail: std::sync::Arc<str>,
    },
    /// `MUT-2`: Evidence digest, obligation identity, operator, unproved narrowing
    /// or strengthening, fabricated fact, or operand identity was altered, forged,
    /// or transplanted across the boundary.
    SilentSubstitution {
        stage_boundary: &'static str,
        machine: MachineId,
        detail: std::sync::Arc<str>,
    },
    /// `MUT-4`: A downstream range or ordering fact is strictly wider than or
    /// incompatible with the upstream contract that established it.
    InvalidScopeWidening {
        stage_boundary: &'static str,
        machine: MachineId,
        detail: std::sync::Arc<str>,
    },
}

/// Deterministic, honest-denominator accounting report produced by independent
/// fact-transport auditing over one or more lowered bodies.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FactTransportAuditReport {
    pub machines_checked: usize,
    pub entry_ranges_in: usize,
    pub entry_ranges_preserved: usize,
    pub entry_ranges_lost: usize,
    pub entry_ranges_widened: usize,
    pub entry_ranges_substituted: usize,
    pub parameter_orders_in: usize,
    pub parameter_orders_preserved: usize,
    pub parameter_orders_lost: usize,
    pub parameter_orders_widened: usize,
    pub parameter_orders_substituted: usize,
    pub sealed_index_orders_in: usize,
    pub sealed_index_orders_preserved: usize,
    pub sealed_index_orders_lost: usize,
    pub sealed_index_orders_substituted: usize,
    pub exact_tokens_in: usize,
    pub exact_tokens_retained: usize,
    pub exact_tokens_commuted: usize,
    pub exact_tokens_equivalent_inputs: usize,
    /// The selected program still names the accepted source proof, but
    /// no exact opcode consumes it at this stage.
    pub exact_tokens_as_provenance: usize,
    pub exact_tokens_absent: usize,
    pub exact_tokens_substituted: usize,
    pub provenance_obligations_in: usize,
    pub provenance_obligations_retained: usize,
    pub provenance_obligations_absent: usize,
    pub provenance_obligations_substituted: usize,
    pub unsupported_facts: usize,
    pub inapplicable_facts: usize,
    pub invalidated_facts: usize,
    pub discharged_facts: usize,
    pub avoidable_rediscovery: usize,
    pub invalidated_reused: usize,
    pub violations: Vec<FactTransportViolation>,
}

impl FactTransportAuditReport {
    /// Merge another body's audit report into this report deterministically.
    pub fn merge(&mut self, other: &Self) {
        self.machines_checked += other.machines_checked;
        self.entry_ranges_in += other.entry_ranges_in;
        self.entry_ranges_preserved += other.entry_ranges_preserved;
        self.entry_ranges_lost += other.entry_ranges_lost;
        self.entry_ranges_widened += other.entry_ranges_widened;
        self.entry_ranges_substituted += other.entry_ranges_substituted;
        self.parameter_orders_in += other.parameter_orders_in;
        self.parameter_orders_preserved += other.parameter_orders_preserved;
        self.parameter_orders_lost += other.parameter_orders_lost;
        self.parameter_orders_widened += other.parameter_orders_widened;
        self.parameter_orders_substituted += other.parameter_orders_substituted;
        self.sealed_index_orders_in += other.sealed_index_orders_in;
        self.sealed_index_orders_preserved += other.sealed_index_orders_preserved;
        self.sealed_index_orders_lost += other.sealed_index_orders_lost;
        self.sealed_index_orders_substituted += other.sealed_index_orders_substituted;
        self.exact_tokens_in += other.exact_tokens_in;
        self.exact_tokens_retained += other.exact_tokens_retained;
        self.exact_tokens_commuted += other.exact_tokens_commuted;
        self.exact_tokens_equivalent_inputs += other.exact_tokens_equivalent_inputs;
        self.exact_tokens_as_provenance += other.exact_tokens_as_provenance;
        self.exact_tokens_absent += other.exact_tokens_absent;
        self.exact_tokens_substituted += other.exact_tokens_substituted;
        self.provenance_obligations_in += other.provenance_obligations_in;
        self.provenance_obligations_retained += other.provenance_obligations_retained;
        self.provenance_obligations_absent += other.provenance_obligations_absent;
        self.provenance_obligations_substituted += other.provenance_obligations_substituted;
        self.unsupported_facts += other.unsupported_facts;
        self.inapplicable_facts += other.inapplicable_facts;
        self.invalidated_facts += other.invalidated_facts;
        self.discharged_facts += other.discharged_facts;
        self.avoidable_rediscovery += other.avoidable_rediscovery;
        self.invalidated_reused += other.invalidated_reused;
        self.violations.extend(other.violations.iter().cloned());
    }

    pub fn unexplained_loss_count(&self) -> usize {
        self.violations
            .iter()
            .filter(|violation| matches!(violation, FactTransportViolation::UnexplainedLoss { .. }))
            .count()
    }

    pub fn silent_substitution_count(&self) -> usize {
        self.violations
            .iter()
            .filter(|violation| {
                matches!(violation, FactTransportViolation::SilentSubstitution { .. })
            })
            .count()
    }

    pub fn invalid_scope_widening_count(&self) -> usize {
        self.violations
            .iter()
            .filter(|violation| {
                matches!(
                    violation,
                    FactTransportViolation::InvalidScopeWidening { .. }
                )
            })
            .count()
    }

    /// Total facts independently checked across all tracked categories plus
    /// explicitly accounted unsupported and inapplicable items.
    pub fn total_facts_in(&self) -> usize {
        self.entry_ranges_in
            + self.parameter_orders_in
            + self.sealed_index_orders_in
            + self.exact_tokens_in
            + self.provenance_obligations_in
            + self.unsupported_facts
            + self.inapplicable_facts
    }

    /// Facts preserved identically without transformation or loss.
    pub fn preserved_count(&self) -> usize {
        self.entry_ranges_preserved
            + self.parameter_orders_preserved
            + self.sealed_index_orders_preserved
            + self
                .exact_tokens_retained
                .saturating_sub(self.translated_count())
    }

    /// Commuted operands and independently verified equivalent definitions.
    pub fn translated_count(&self) -> usize {
        self.exact_tokens_commuted
            .saturating_add(self.exact_tokens_equivalent_inputs)
    }

    /// Facts retained by instruction or selected program provenance.
    pub fn provenance_count(&self) -> usize {
        self.provenance_obligations_retained + self.exact_tokens_as_provenance
    }

    /// Reported invalidations. This summary carries no barrier witness.
    pub fn invalidated_count(&self) -> usize {
        self.invalidated_facts
    }

    /// Reported discharges. This summary carries no discharge witness.
    pub fn discharged_count(&self) -> usize {
        self.discharged_facts
    }

    /// Facts unsupported by the current audit slice (never hidden from denominators).
    pub fn unsupported_count(&self) -> usize {
        self.unsupported_facts
    }

    /// Facts inapplicable to the current stage or target (never hidden from denominators).
    pub fn inapplicable_count(&self) -> usize {
        self.inapplicable_facts
    }

    /// Facts that failed transport or remain unresolved (absent exact tokens or
    /// provenance obligations awaiting post-M5 disposition witnesses, plus any
    /// lost, widened, substituted, or unwitnessed facts).
    pub fn unresolved_count(&self) -> usize {
        self.entry_ranges_lost
            + self.entry_ranges_widened
            + self.entry_ranges_substituted
            + self.parameter_orders_lost
            + self.parameter_orders_widened
            + self.parameter_orders_substituted
            + self.sealed_index_orders_lost
            + self.sealed_index_orders_substituted
            + self.exact_tokens_absent
            + self.exact_tokens_substituted
            + self.provenance_obligations_absent
            + self.provenance_obligations_substituted
            + self.invalidated_count()
            + self.discharged_count()
    }

    /// Only named outcomes have independent evidence in this audit.
    pub fn supported_count(&self) -> usize {
        self.preserved_count() + self.translated_count() + self.provenance_count()
    }

    /// Returns `true` iff every tracked fact lands in exactly one reporting bucket:
    /// `supported + unsupported + unresolved + inapplicable == facts_in`.
    pub fn denominators_conserved(&self) -> bool {
        // Sum in a wider type so malformed counters cannot wrap or panic.
        // Only invalidation and discharge lack a per-family destination.
        let families: [(usize, &[usize]); 5] = [
            (
                self.entry_ranges_in,
                &[
                    self.entry_ranges_preserved,
                    self.entry_ranges_lost,
                    self.entry_ranges_widened,
                    self.entry_ranges_substituted,
                ],
            ),
            (
                self.parameter_orders_in,
                &[
                    self.parameter_orders_preserved,
                    self.parameter_orders_lost,
                    self.parameter_orders_widened,
                    self.parameter_orders_substituted,
                ],
            ),
            (
                self.sealed_index_orders_in,
                &[
                    self.sealed_index_orders_preserved,
                    self.sealed_index_orders_lost,
                    self.sealed_index_orders_substituted,
                ],
            ),
            (
                self.exact_tokens_in,
                &[
                    self.exact_tokens_retained,
                    self.exact_tokens_as_provenance,
                    self.exact_tokens_absent,
                    self.exact_tokens_substituted,
                ],
            ),
            (
                self.provenance_obligations_in,
                &[
                    self.provenance_obligations_retained,
                    self.provenance_obligations_absent,
                    self.provenance_obligations_substituted,
                ],
            ),
        ];
        let mut total = self.unsupported_facts as u128 + self.inapplicable_facts as u128;
        let mut remaining = 0u128;
        for (input, outcomes) in families {
            total += input as u128;
            let accounted: u128 = outcomes.iter().map(|&count| count as u128).sum();
            if accounted > input as u128 {
                return false;
            }
            remaining += input as u128 - accounted;
        }
        total < usize::MAX as u128
            && remaining == self.invalidated_facts as u128 + self.discharged_facts as u128
    }

    /// Avoidable semantic rediscoveries detected across audited boundaries.
    pub fn avoidable_rediscovery_count(&self) -> usize {
        self.avoidable_rediscovery
    }

    /// Invalidated facts reused past their barrier.
    pub fn invalidated_reused_count(&self) -> usize {
        self.invalidated_reused
    }

    /// Format a canonical `[fact-transport-report]` line containing every honest denominator.
    pub fn format_report_line(
        &self,
        implementation: &str,
        boundary: &str,
        workload: &str,
    ) -> String {
        format!(
            "[fact-transport-report] impl={implementation} boundary={boundary} workload={workload} supported={} unsupported={} unresolved={} inapplicable={} facts_in={} preserved={} translated={} invalidated={} discharged={} provenance={} unexplained_loss={} avoidable_rediscovery={} invalidated_reused={} silent_substitution={}",
            self.supported_count(),
            self.unsupported_count(),
            self.unresolved_count(),
            self.inapplicable_count(),
            self.total_facts_in(),
            self.preserved_count(),
            self.translated_count(),
            self.invalidated_count(),
            self.discharged_count(),
            self.provenance_count(),
            self.unexplained_loss_count(),
            self.avoidable_rediscovery_count(),
            self.invalidated_reused_count(),
            self.silent_substitution_count(),
        )
    }

    /// Whether the audit is clean under the requested strictness mode.
    pub fn is_clean(&self, strict: bool) -> bool {
        self.violations.is_empty()
            && self.invalidated_reused == 0
            && self.translated_count() <= self.exact_tokens_retained
            && self.denominators_conserved()
            && (!strict || (self.unsupported_count() == 0 && self.unresolved_count() == 0))
    }
}

/// Pure data-level snapshot of one upstream exact arithmetic operation before Stage 06.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExactOperationTokenRecord {
    pub machine: MachineId,
    pub operator: ExactArithmeticKind,
    pub obligation: ObligationId,
    pub accepted_fact: AcceptedObligationFactIdentity,
    pub left_value: Option<ValueId>,
    pub right_value: Option<ValueId>,
}

/// Expected Stage 00 strict u64 index seal independently extracted from `PSIOEVD\0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExpectedStage00IndexSeal {
    pub machine: MachineId,
    pub operation: OperationId,
    pub obligation: ObligationId,
    pub index: ValueId,
    pub length: ValueId,
}

/// Independently audit fact transport across Stage 00 -> Stage 02 -> Stage 04 -> Stage 06
/// using immutable representation snapshots extracted by the caller.
pub fn audit_fact_transport_snapshot(
    terminal_module: &TerminalModule,
    abstract_plan: &AbstractOperationPlan,
    legalized_plan: &LegalizedOperationPlan,
    selected_plan: &SelectedInstructionPlan,
    strict: bool,
) -> FactTransportAuditReport {
    audit_fact_transport_snapshot_with_evidence(
        terminal_module,
        abstract_plan,
        legalized_plan,
        selected_plan,
        None,
        strict,
    )
}

/// Independently audit fact transport across Stage 00 -> Stage 02 -> Stage 04 -> Stage 06,
/// optionally cross-checking Stage 00 `PSIOEVD\0` seals against Stage 02 `SealedIndexOrder`.
pub fn audit_fact_transport_snapshot_with_evidence(
    terminal_module: &TerminalModule,
    abstract_plan: &AbstractOperationPlan,
    legalized_plan: &LegalizedOperationPlan,
    selected_plan: &SelectedInstructionPlan,
    stage00_evidence_seals: Option<&[ObligationEvidenceSeal]>,
    strict: bool,
) -> FactTransportAuditReport {
    audit_snapshot(
        terminal_module,
        abstract_plan,
        legalized_plan,
        selected_plan,
        stage00_evidence_seals,
        strict,
        None,
    )
}

/// Only the bound object verifier can supply independently checked origins.
/// Standalone snapshots never get credit from an unverified side table.
pub(super) fn audit_snapshot(
    terminal_module: &TerminalModule,
    abstract_plan: &AbstractOperationPlan,
    legalized_plan: &LegalizedOperationPlan,
    selected_plan: &SelectedInstructionPlan,
    stage00_evidence_seals: Option<&[ObligationEvidenceSeal]>,
    strict: bool,
    origins: Option<&operation_evidence::fact_transport::NativeFactTransportTable>,
) -> FactTransportAuditReport {
    let mut report = FactTransportAuditReport::default();

    // Selection cannot shrink its own denominator by losing a function.
    // A missing legalized machine is accounted for only when closed-world
    // contracts prove it is internal, no surviving call targets it, and a
    // cycle-free chain of Stage 04-verified inlining sites embeds it into a
    // surviving caller.
    let mut lowered_machines: Vec<MachineId> = legalized_plan
        .scalar_slabs
        .iter()
        .map(|body| body.header().machine)
        .collect();
    sort_if_needed(&mut lowered_machines);
    for &machine in &lowered_machines {
        if selected_plan.function(machine).is_none() {
            report
                .violations
                .push(FactTransportViolation::UnexplainedLoss {
                    stage_boundary: "stage04_to_stage06",
                    machine,
                    detail: "missing selected function for legalized machine".into(),
                });
        }
    }
    for function in selected_plan.functions.iter() {
        let source_machine = selected_plan.contracts.original_machine(function.machine);
        if lowered_machines.binary_search(&source_machine).is_err() {
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage04_to_stage06",
                    machine: function.machine,
                    detail: "selected function has no legalized source".into(),
                });
        }
    }
    lowered_machines.dedup();

    if lowered_machines.is_empty() && !terminal_module.machines.is_empty() {
        report.entry_ranges_in += 1;
        report.entry_ranges_lost += 1;
        report
            .violations
            .push(FactTransportViolation::UnexplainedLoss {
                stage_boundary: "stage04_to_stage06",
                machine: terminal_module.machines[0].id,
                detail: format!(
                    "selected_plan contains zero functions for non-empty TerminalModule ({} machine(s))",
                    terminal_module.machines.len()
                )
                .into(),
            });
        return report;
    }

    let downstream_ranges = selected_plan.contracts.proved_value_ranges();

    // 1. Audit Stage 00 -> Stage 02 -> Stage 04 -> Stage 06 ProvedValueRanges & SealedIndexOrder.
    let range_report = audit_proved_value_ranges_snapshot_with_evidence(
        terminal_module,
        &lowered_machines,
        &abstract_plan.proved_value_ranges,
        &legalized_plan.proved_value_ranges,
        downstream_ranges,
        stage00_evidence_seals,
    );
    report.merge(&range_report);

    // 2. Audit Stage 04 (LegalizedOperationPlan) -> Stage 06 (SelectedInstructionPlan) exact tokens.
    let (upstream_tokens, retained_proofs, mut definitions, upstream_token_obligations) =
        collect_legalized_exact_tokens(
            terminal_module,
            legalized_plan,
            selected_plan,
            &lowered_machines,
            origins,
        );
    let (backed_non_exact_facts, backed_non_exact_obligations) =
        collect_backed_non_exact_facts(legalized_plan, &lowered_machines);
    let mut integer_constants =
        collect_integer_constants(terminal_module, legalized_plan, &lowered_machines);
    propagate_algebraic_identities(
        legalized_plan,
        &lowered_machines,
        &mut integer_constants,
        &mut definitions,
    );
    let all_downstream_tokens = collect_selected_exact_tokens(
        terminal_module,
        legalized_plan,
        selected_plan,
        &definitions,
        &integer_constants,
        &mut report,
    );

    let token_report = reconcile_selected_tokens_with_provenance(
        &upstream_tokens,
        &retained_proofs,
        &definitions,
        &backed_non_exact_facts,
        &integer_constants,
        all_downstream_tokens,
        strict,
    );
    report.merge(&token_report);

    // 3. Audit SelectedInstructionProvenance.obligations against known TerminalModule obligations.
    let known_obligations = collect_module_obligations(
        terminal_module,
        legalized_plan,
        &lowered_machines,
        &upstream_token_obligations,
        &backed_non_exact_obligations,
        &abstract_plan.proved_value_ranges,
        stage00_evidence_seals,
    );
    let mut downstream_provenance = collect_selected_provenance_obligations(selected_plan);
    if let Some(origins) = origins {
        for row in origins.all_sealed_site_facts() {
            downstream_provenance.push((row.machine, row.obligation));
        }
        for row in origins.obligation_origins() {
            downstream_provenance.push((row.machine, row.obligation));
        }
    }
    let provenance_report =
        audit_owned_provenance(known_obligations, downstream_provenance, strict);
    report.merge(&provenance_report);

    report
}

/// Pure data-level audit of `ProvedValueRanges` (entry parameter ranges, return ranges,
/// parameter orders, and `SealedIndexOrder` seals) for a selected set of machines.
pub fn audit_proved_value_ranges_snapshot(
    terminal_module: &TerminalModule,
    machines: &[MachineId],
    abstract_ranges: &ProvedValueRanges,
    legalized_ranges: &ProvedValueRanges,
    selected_ranges: &ProvedValueRanges,
) -> FactTransportAuditReport {
    audit_proved_value_ranges_snapshot_with_evidence(
        terminal_module,
        machines,
        abstract_ranges,
        legalized_ranges,
        selected_ranges,
        None,
    )
}

/// Pure data-level audit of `ProvedValueRanges` with optional Stage 00 `PSIOEVD\0`
/// evidence seals to verify Stage 00 -> Stage 02 `SealedIndexOrder` completeness.
pub fn audit_proved_value_ranges_snapshot_with_evidence(
    terminal_module: &TerminalModule,
    machines: &[MachineId],
    abstract_ranges: &ProvedValueRanges,
    legalized_ranges: &ProvedValueRanges,
    selected_ranges: &ProvedValueRanges,
    stage00_evidence_seals: Option<&[ObligationEvidenceSeal]>,
) -> FactTransportAuditReport {
    let mut report = FactTransportAuditReport::default();

    let indexed_machines = (!terminal_module
        .machines
        .is_sorted_by_key(|machine| machine.id))
    .then(|| {
        let mut rows: Vec<(MachineId, &TerminalMachine)> = terminal_module
            .machines
            .iter()
            .map(|machine| (machine.id, machine))
            .collect();
        rows.sort_unstable_by_key(|(machine_id, _)| *machine_id);
        rows
    });

    let indexed_stage00_seals = stage00_evidence_seals.map(index_stage00_index_seals);

    for &machine_id in machines {
        let terminal_machine = if let Some(rows) = indexed_machines.as_deref() {
            rows.binary_search_by_key(&machine_id, |(candidate_id, _)| *candidate_id)
                .ok()
                .map(|position| rows[position].1)
        } else {
            terminal_module.machine(machine_id)
        };
        let Some(terminal_machine) = terminal_machine else {
            report.entry_ranges_in += 1;
            report.entry_ranges_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage00_to_stage02",
                    machine: machine_id,
                    detail: format!("machine {machine_id:?} absent from TerminalModule").into(),
                });
            continue;
        };
        report.machines_checked += 1;

        let expected_facts = independent_extract_machine_facts(terminal_machine);

        check_machine_ranges_across_stages(
            &mut report,
            machine_id,
            terminal_machine,
            &expected_facts,
            abstract_ranges,
            legalized_ranges,
            selected_ranges,
        );

        let abstract_seals = abstract_ranges.sealed_index_orders(machine_id);
        let legalized_seals = legalized_ranges.sealed_index_orders(machine_id);
        let selected_seals = selected_ranges.sealed_index_orders(machine_id);

        let expected_stage00_seals = indexed_stage00_seals.as_deref().map(|seals| {
            let start = seals.partition_point(|candidate| candidate.machine < machine_id);
            let end = start
                + seals[start..]
                    .iter()
                    .take_while(|candidate| candidate.machine == machine_id)
                    .count();
            extract_expected_stage00_index_seals(terminal_machine, &seals[start..end])
        });

        check_sealed_index_orders_across_stages(
            &mut report,
            machine_id,
            expected_stage00_seals.as_deref(),
            abstract_seals,
            legalized_seals,
            selected_seals,
        );
    }

    report
}

/// Pure data-level audit comparing pre-Stage-06 exact arithmetic operation tokens
/// against post-Stage-06 selected exact arithmetic tokens.
pub fn audit_exact_token_records(
    upstream_tokens: &[ExactOperationTokenRecord],
    downstream_tokens: &[ExactOperationTokenRecord],
    strict: bool,
) -> FactTransportAuditReport {
    audit_tokens_with_provenance(
        upstream_tokens,
        downstream_tokens,
        &[],
        &OperandDefinitions::default(),
        &[],
        strict,
    )
}

/// Pure data-level audit verifying that `SelectedInstructionProvenance.obligations`
/// never fabricates obligations absent from upstream machines, while accounting for
/// all upstream and retained provenance obligations honestly in the denominators.
pub fn audit_selected_provenance_obligations(
    upstream_obligations: &[(MachineId, ObligationId)],
    downstream_provenance: &[(MachineId, ObligationId)],
    require_all_present: bool,
) -> FactTransportAuditReport {
    audit_owned_provenance(
        upstream_obligations.to_vec(),
        downstream_provenance.to_vec(),
        require_all_present,
    )
}

/// Construct a `SealedIndexOrder` for audit/test inputs without repeating boilerplate.
pub fn sealed_index_order_record(
    machine: MachineId,
    operation: OperationId,
    obligation: ObligationId,
    accepted_fact: [u8; 32],
    index: ValueId,
    length: ValueId,
) -> SealedIndexOrder {
    SealedIndexOrder {
        machine,
        operation,
        obligation,
        accepted_fact,
        index,
        length,
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
use legalized_operations as operations;
#[cfg(test)]
use target_operations::TerminalPsiProvenance;
#[cfg(test)]
#[path = "../../../../representations/target-operations/legalized-operations/tests/fixtures/slab.rs"]
pub(crate) mod fixtures;

#[cfg(test)]
pub(crate) fn fixture_slab(input: fixtures::FunctionFixture) -> operations::LegalizedSlab {
    let mut slab = operations::LegalizedSlab::default();
    let header = input.write(&mut slab);
    slab.finish(header)
}
#[cfg(test)]
fn fixture_instruction(
    row: &legalized_operations::LegalizedScalarInstruction,
) -> legalized_operations::LegalizedSlab {
    let mut slab = legalized_operations::LegalizedSlab::default();
    slab.push(row);
    slab.finish_block();
    slab
}
