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

// Submodules own the specialized operand-identity verifiers: `entry_lengths.rs`
// (hoisted descriptor length loads), `lengths.rs` (eliminated loop-parameter
// slice lengths), `register_fields.rs` (immutable register-backed by-value
// parameter fields), `widening.rs` (value-preserving widenings and sealed exact
// casts), and `inlined_operands.rs` (cross-inlining caller->callee bindings).
// Mutation-taxonomy unit tests (`MUT-1`, `MUT-2`, `MUT-4`) live at the bottom
// of this file.

mod entry_lengths;
mod inlined_operands;
mod lengths;
mod register_fields;
mod widening;

use abstract_operations::AbstractOperationPlan;
use legalized_operations::{
    LegalizedExactIntegerOperator, LegalizedOperationPlan, LegalizedScalarFunction,
    LegalizedScalarInstructionKind,
};
use operation_evidence::value_ranges::{
    MachineValueRanges, ProvedValueRanges, SealedIndexOrder, ValueOrder, ValueRange,
};
use optimization_core::AcceptedObligationFactIdentity;
use selected_instructions::{
    SelectedFunction, SelectedInstructionKind, SelectedInstructionPlan, VirtualRegisterOrigin,
};
use semantic_vocabulary::{
    IntegerMathLiteral, IntegerMathTerm, IntegerSign, IntegerValue, MachineId, ObligationId,
    OperationId, Proposition, ScalarTerm, ScalarType, ValueId,
};
use terminal_codec::ObligationEvidenceSeal;
use terminal_psi::{
    ElementViewRegion, OperationKind, ReferenceStorageView, StructuralPathSegment, TerminalMachine,
    TerminalMachineResult, TerminalModule,
};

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
pub(super) fn lookup_legalized_function(
    legalized_plan: &LegalizedOperationPlan,
    machine: MachineId,
) -> Option<&LegalizedScalarFunction> {
    let functions = legalized_plan.scalar_functions.as_slice();
    let probe = machine.get().saturating_sub(1) as usize;
    if let Some(function) = functions.get(probe)
        && function.machine == machine
    {
        return Some(function);
    }
    let position = functions.partition_point(|function| function.machine < machine);
    if let Some(function) = functions.get(position)
        && function.machine == machine
    {
        return Some(function);
    }
    functions
        .iter()
        .find(|function| function.machine == machine)
}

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
        detail: String,
    },
    /// `MUT-2`: Evidence digest, obligation identity, operator, unproved narrowing
    /// or strengthening, fabricated fact, or operand identity was altered, forged,
    /// or transplanted across the boundary.
    SilentSubstitution {
        stage_boundary: &'static str,
        machine: MachineId,
        detail: String,
    },
    /// `MUT-4`: A downstream range or ordering fact is strictly wider than or
    /// incompatible with the upstream contract that established it.
    InvalidScopeWidening {
        stage_boundary: &'static str,
        machine: MachineId,
        detail: String,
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
        .scalar_functions
        .iter()
        .map(|function| function.machine)
        .collect();
    sort_if_needed(&mut lowered_machines);
    let verified_inlining_edges =
        verify_inlined_callee_records(legalized_plan, selected_plan, &mut report);
    let surviving_direct_callees = std::cell::OnceCell::new();
    for &machine in &lowered_machines {
        if selected_plan.function(machine).is_none()
            && !is_accounted_inlined_callee_with_callees(
                selected_plan,
                &verified_inlining_edges,
                &surviving_direct_callees,
                machine,
            )
        {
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
        if lowered_machines.binary_search(&function.machine).is_err() {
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
                ),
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
    let (upstream_tokens, retained_proofs, definitions) = collect_legalized_exact_tokens(
        terminal_module,
        legalized_plan,
        selected_plan,
        &lowered_machines,
        origins,
    );
    let backed_non_exact_facts = collect_backed_non_exact_facts(legalized_plan, &lowered_machines);
    let integer_constants = collect_integer_constants(legalized_plan, &lowered_machines);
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
        &lowered_machines,
        &upstream_tokens,
        &backed_non_exact_facts,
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
                    detail: format!("machine {machine_id:?} absent from TerminalModule"),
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum OperandMatch {
    Exact,
    Commuted,
    Mismatch(&'static str),
}

fn check_exact_operands(
    operator: ExactArithmeticKind,
    upstream_left: Option<ValueId>,
    upstream_right: Option<ValueId>,
    downstream_left: Option<ValueId>,
    downstream_right: Option<ValueId>,
) -> OperandMatch {
    match (
        upstream_left,
        upstream_right,
        downstream_left,
        downstream_right,
    ) {
        (Some(expected_left), Some(expected_right), Some(actual_left), Some(actual_right)) => {
            if actual_left == expected_left && actual_right == expected_right {
                OperandMatch::Exact
            } else if expected_left != expected_right
                && actual_left == expected_right
                && actual_right == expected_left
            {
                if operator.is_commutative() {
                    OperandMatch::Commuted
                } else {
                    OperandMatch::Mismatch("non-commutative operands swapped")
                }
            } else {
                OperandMatch::Mismatch("binary operands substituted")
            }
        }
        (Some(expected_left), None, Some(actual_left), None) => {
            if actual_left == expected_left {
                OperandMatch::Exact
            } else {
                OperandMatch::Mismatch("immediate left operand substituted")
            }
        }
        (Some(expected_left), Some(expected_right), Some(actual_left), None) => {
            if actual_left == expected_left {
                OperandMatch::Exact
            } else if operator.is_commutative() && actual_left == expected_right {
                if expected_left != expected_right {
                    OperandMatch::Commuted
                } else {
                    OperandMatch::Exact
                }
            } else {
                OperandMatch::Mismatch("folded/immediate left operand substituted")
            }
        }
        (Some(expected_left), Some(expected_right), None, Some(actual_right)) => {
            if actual_right == expected_right {
                OperandMatch::Exact
            } else if operator.is_commutative() && actual_right == expected_left {
                if expected_left != expected_right {
                    OperandMatch::Commuted
                } else {
                    OperandMatch::Exact
                }
            } else {
                OperandMatch::Mismatch("right operand substituted")
            }
        }
        (Some(_), None, Some(_), Some(_)) | (None, Some(_), Some(_), Some(_)) => {
            OperandMatch::Mismatch("immediate operand shape altered to binary")
        }
        // Only when downstream vregs carry no VirtualRegisterOrigin source_value
        // (for example, Stage 06 synthesized InstructionScratch operands):
        (_, _, None, None) | (None, None, _, _) => OperandMatch::Exact,
        _ => OperandMatch::Mismatch("operand identity mismatch"),
    }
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
        strict,
    )
}

type ProofKey = (MachineId, ObligationId, [u8; 32]);

fn proof_key(record: &ExactOperationTokenRecord) -> ProofKey {
    (
        record.machine,
        record.obligation,
        record.accepted_fact.bytes(),
    )
}

/// Equal SSA expressions may share a register. Keep their independent proof
/// identities, and only compare definitions whose original site was verified.
#[derive(Clone, Copy)]
struct ExactDefinition {
    operation: OperationId,
    value: ValueId,
    scalar_type: semantic_vocabulary::ClosedScalarType,
    token: ExactOperationTokenRecord,
}

#[derive(Default)]
struct OperandDefinitions {
    arithmetic: Vec<ExactDefinition>, // Sorted by `(machine, value)` for O(log N) lookup.
    hoisted: Vec<(MachineId, selected_instructions::VirtualRegisterId, ValueId)>, // Verified entry-block scratch/fragment registers.
    /// Typed SSA identities from a single edge, an initial field snapshot,
    /// a borrowed extent or an exact integer conversion.
    forwarded: Vec<(MachineId, ValueId, ValueId)>, // Sorted `(machine, derived, canonical)` triples.
}

/// In a run of primitive reads, the same direct field retains its value.
/// Indexed reads cannot alter that field, but do not themselves establish
/// an identity. End the run at any other operation or ownership event.
fn collect_field_reads(
    machine: MachineId,
    instructions: &[legalized_operations::LegalizedScalarInstruction],
    forwarded: &mut Vec<(MachineId, ValueId, ValueId)>,
) {
    let mut reads = Vec::new();
    for run in instructions.split(|row| {
        !row.ownership.is_empty()
            || !matches!(
                row.kind,
                LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
            )
    }) {
        if run.len() < 2 {
            continue;
        }
        reads.clear();
        for (position, row) in run.iter().enumerate() {
            if let LegalizedScalarInstructionKind::PrimitiveScalarRead {
                source,
                path,
                indices,
                storage_scalar,
            } = &row.kind
                && indices.is_empty()
                && !path.is_empty()
                && path
                    .iter()
                    .all(|part| matches!(part, StructuralPathSegment::Field(_)))
                && let Some(result) = row.result
                && result.scalar_type.as_checking() == *storage_scalar
            {
                reads.push(((*source, path.as_slice()), position, result));
            }
        }
        reads.sort_unstable_by_key(|&(location, position, _)| (location, position));
        for same in reads.chunk_by(|left, right| left.0 == right.0) {
            let original = same[0].2;
            for &(_, _, read) in &same[1..] {
                if read.scalar_type == original.scalar_type {
                    forwarded.push((machine, read.value, original.value));
                }
            }
        }
    }
}

fn whole_byte_length(
    row: &legalized_operations::LegalizedScalarInstruction,
) -> Option<(semantic_vocabulary::PlaceId, ValueId)> {
    entry_lengths::observed_length(row, false)
}

/// A whole-view length in the entry block dominates later observations.
/// Check the original descriptor and any eliminated loop transfers before
/// treating a reused register as evidence for a later operand.
fn collect_parameter_lengths(
    module: &TerminalModule,
    function: &legalized_operations::LegalizedScalarFunction,
    forwarded: &mut Vec<(MachineId, ValueId, ValueId)>,
) {
    let Some(contract) = &function.structural else {
        return;
    };
    let parameters = contract
        .parameters
        .iter()
        .map(|row| &row.semantic)
        .filter(|parameter| {
            entry_lengths::fixed_shape(module, contract, parameter.place).is_some()
        });
    lengths::collect(module, function, parameters, forwarded);
}

fn record_parameter_lengths(
    machine: MachineId,
    lengths: &[(semantic_vocabulary::PlaceId, ValueId)],
    reads: impl Iterator<Item = (semantic_vocabulary::PlaceId, ValueId)>,
    forwarded: &mut Vec<(MachineId, ValueId, ValueId)>,
) {
    for (place, value) in reads {
        if let Ok(index) = lengths.binary_search_by_key(&place, |&(original, _)| original) {
            forwarded.push((machine, value, lengths[index].1));
        }
    }
}

/// A block parameter can share its incoming value only on a unique edge.
/// Entry arguments, case payloads and joins need separate correspondence.
/// Read all bindings in parallel. Never substitute transitively around a loop.
fn collect_single_edge_inputs<'body>(
    function: &'body legalized_operations::LegalizedScalarFunction,
    forwarded: &mut Vec<(MachineId, ValueId, ValueId)>,
) {
    use legalized_operations::{LegalizedScalarSuccessor, LegalizedScalarTerminator as Terminator};
    if !function
        .blocks
        .iter()
        .any(|block| !block.parameters.is_empty())
    {
        return;
    }
    let mut incoming = vec![(0usize, None); function.blocks.len()];
    let mut visit = |target, edge: Option<&'body LegalizedScalarSuccessor>| {
        if let Some(index) = function.block_index(target) {
            let slot = &mut incoming[index];
            slot.0 += 1;
            slot.1 = edge;
        }
    };
    for block in &function.blocks {
        match &block.terminator {
            Terminator::Jump { successor, .. } => visit(successor.target, Some(successor)),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                visit(when_true.target, Some(when_true));
                visit(when_false.target, Some(when_false));
            }
            Terminator::StructuralCase { cases, .. } => {
                for case in cases {
                    visit(case.target, None);
                }
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. }
            | Terminator::Return(_)
            | Terminator::ReturnCleanup { .. } => {}
        }
    }
    for (block, info) in function.blocks.iter().zip(incoming) {
        let (1, Some(edge)) = info else {
            continue;
        };
        if block.id == function.entry_block || edge.bindings.len() != block.parameters.len() {
            continue;
        }
        for (parameter, binding) in block.parameters.iter().zip(&edge.bindings) {
            if parameter.value == binding.parameter
                && parameter.scalar_type.as_checking() == binding.scalar_type
                && !block
                    .parameters
                    .iter()
                    .any(|row| row.value == binding.argument)
            {
                forwarded.push((function.machine, parameter.value, binding.argument));
            }
        }
    }
}

fn initial_field_snapshot(
    module: &TerminalModule,
    establish: &legalized_operations::LegalizedScalarInstruction,
    read: &legalized_operations::LegalizedScalarInstruction,
) -> Option<(ValueId, ValueId)> {
    let LegalizedScalarInstructionKind::EstablishRecord { result, fields, .. } = &establish.kind
    else {
        return None;
    };
    let LegalizedScalarInstructionKind::PrimitiveScalarRead {
        storage_scalar,
        source,
        path,
        indices,
    } = &read.kind
    else {
        return None;
    };
    let [StructuralPathSegment::Field(identity)] = path.as_slice() else {
        return None;
    };
    let output = read.result?;
    if result.place != *source
        || !indices.is_empty()
        || output.scalar_type.as_checking() != *storage_scalar
    {
        return None;
    }
    let declaration = module.structural_type(result.structural_type)?;
    let mut names = declaration
        .shape
        .direct_fields()?
        .iter()
        .filter(|field| field.identity == *identity);
    let field = names.next()?;
    if names.next().is_some()
        || field.relevance.is_erased()
        || field.field_type != terminal_psi::StructuralFieldType::Scalar(*storage_scalar)
    {
        return None;
    }
    let mut initializers = fields
        .iter()
        .filter(|initializer| initializer.field == field.id);
    let terminal_psi::RecordFieldValue::Scalar { value, .. } = initializers.next()?.value else {
        return None;
    };
    initializers
        .next()
        .is_none()
        .then_some((output.value, value))
}

fn equivalent_definitions(
    definitions: &OperandDefinitions,
    expected: &ExactOperationTokenRecord,
    actual: &ExactOperationTokenRecord,
) -> bool {
    let lookup = |value| {
        let definitions = &definitions.arithmetic;
        let key = (expected.machine, value);
        let start = definitions.partition_point(|row| (row.token.machine, row.value) < key);
        let entry = definitions.get(start)?;
        if (entry.token.machine, entry.value) != key
            || definitions
                .get(start + 1)
                .is_some_and(|row| (row.token.machine, row.value) == key)
        {
            return None;
        }
        Some(entry)
    };
    let same = |left, right| {
        if left == right
            || definitions
                .forwarded
                .binary_search(&(expected.machine, left, right))
                .is_ok()
        {
            return true;
        }
        let (Some(a), Some(b)) = (lookup(left), lookup(right)) else {
            return false;
        };
        a.scalar_type == b.scalar_type
            && a.token.operator == b.token.operator
            && a.token.accepted_fact != b.token.accepted_fact
            && a.token.left_value == b.token.left_value
            && a.token.right_value == b.token.right_value
    };
    match (
        expected.left_value,
        expected.right_value,
        actual.left_value,
        actual.right_value,
    ) {
        (Some(a), Some(b), Some(x), Some(y)) => {
            (same(a, x) && same(b, y))
                || (expected.operator.is_commutative() && same(a, y) && same(b, x))
        }
        _ => false,
    }
}

fn audit_tokens_with_provenance(
    upstream_tokens: &[ExactOperationTokenRecord],
    downstream_tokens: &[ExactOperationTokenRecord],
    retained_proofs: &[ProofKey],
    definitions: &OperandDefinitions,
    strict: bool,
) -> FactTransportAuditReport {
    let mut report = FactTransportAuditReport::default();
    if upstream_tokens.is_empty() && downstream_tokens.is_empty() {
        return report;
    }

    let mut sorted_upstream: Vec<ExactOperationTokenRecord> = upstream_tokens.to_vec();
    sort_by_key_if_needed(&mut sorted_upstream, |record| {
        (
            record.machine,
            record.obligation,
            record.accepted_fact.bytes(),
        )
    });
    let mut retained_flags = vec![false; sorted_upstream.len()];
    let mut upstream_invalid = vec![false; sorted_upstream.len()];
    let zero_identity = AcceptedObligationFactIdentity::from_bytes([0u8; 32]);

    for (index, upstream) in sorted_upstream.iter().enumerate() {
        if upstream.accepted_fact == zero_identity {
            upstream_invalid[index] = true;
            report.exact_tokens_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage04_to_stage06",
                    machine: upstream.machine,
                    detail: format!(
                        "upstream zero accepted_fact digest on {:?} obligation {:?}",
                        upstream.operator, upstream.obligation
                    ),
                });
        }
    }

    let mut downstream_substituted = 0usize;
    for downstream in downstream_tokens {
        if downstream.accepted_fact == zero_identity {
            downstream_substituted += 1;
            report.exact_tokens_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage04_to_stage06",
                    machine: downstream.machine,
                    detail: format!(
                        "zero accepted_fact digest on {:?} obligation {:?}",
                        downstream.operator, downstream.obligation
                    ),
                });
            continue;
        }

        let search_key = (
            downstream.machine,
            downstream.obligation,
            downstream.accepted_fact.bytes(),
        );
        let start = sorted_upstream.partition_point(|record| {
            (
                record.machine,
                record.obligation,
                record.accepted_fact.bytes(),
            ) < search_key
        });
        let mut matched_index: Option<usize> = None;
        let mut commuted_match = false;
        let mut equivalent_match = false;
        let mut substitution_reason: Option<String> = None;

        let mut cursor = start;
        while cursor < sorted_upstream.len() {
            let candidate = &sorted_upstream[cursor];
            if (
                candidate.machine,
                candidate.obligation,
                candidate.accepted_fact.bytes(),
            ) != search_key
            {
                break;
            }
            if upstream_invalid[cursor] {
                cursor += 1;
                continue;
            }
            if candidate.operator != downstream.operator {
                substitution_reason = Some(format!(
                    "exact operator substituted from {:?} to {:?} for obligation {:?}",
                    candidate.operator, downstream.operator, downstream.obligation
                ));
                cursor += 1;
                continue;
            }
            let operand_outcome = check_exact_operands(
                candidate.operator,
                candidate.left_value,
                candidate.right_value,
                downstream.left_value,
                downstream.right_value,
            );
            let (operands_commuted, equivalent) = match operand_outcome {
                OperandMatch::Exact => (false, false),
                OperandMatch::Commuted => (true, false),
                OperandMatch::Mismatch(_)
                    if equivalent_definitions(definitions, candidate, downstream) =>
                {
                    (false, true)
                }
                OperandMatch::Mismatch(reason) => {
                    substitution_reason = Some(format!(
                        "{reason} on {:?} for obligation {:?}: expected {:?} and {:?}, found {:?} and {:?}",
                        candidate.operator,
                        downstream.obligation,
                        candidate.left_value,
                        candidate.right_value,
                        downstream.left_value,
                        downstream.right_value
                    ));
                    cursor += 1;
                    continue;
                }
            };
            if !retained_flags[cursor] || matched_index.is_none() {
                matched_index = Some(cursor);
                commuted_match = operands_commuted;
                equivalent_match = equivalent;
                if !retained_flags[cursor] {
                    break;
                }
            }
            cursor += 1;
        }

        if let Some(index) = matched_index {
            if !retained_flags[index] {
                retained_flags[index] = true;
                if commuted_match {
                    report.exact_tokens_commuted += 1;
                } else if equivalent_match {
                    report.exact_tokens_equivalent_inputs += 1;
                }
            }
        } else {
            downstream_substituted += 1;
            report.exact_tokens_substituted += 1;
            let detail = substitution_reason.unwrap_or_else(|| {
                format!(
                    "downstream {:?} obligation {:?} carries an unbacked or forged accepted_fact digest",
                    downstream.operator, downstream.obligation
                )
            });
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage04_to_stage06",
                    machine: downstream.machine,
                    detail,
                });
        }
    }

    report.exact_tokens_retained = retained_flags.iter().filter(|retained| **retained).count();
    report.exact_tokens_in = sorted_upstream.len() + downstream_substituted;

    for (index, missing) in sorted_upstream.iter().enumerate() {
        if retained_flags[index] || upstream_invalid[index] {
            continue;
        }
        // One accepted site cannot account for two copies of the same proof.
        // Any malformed downstream token was already rejected above.
        let key = proof_key(missing);
        if retained_proofs.binary_search(&key).is_ok()
            && (index == 0 || proof_key(&sorted_upstream[index - 1]) != key)
            && sorted_upstream
                .get(index + 1)
                .is_none_or(|other| proof_key(other) != key)
        {
            report.exact_tokens_as_provenance += 1;
            continue;
        }
        report.exact_tokens_absent += 1;
        if strict {
            report
                    .violations
                    .push(FactTransportViolation::UnexplainedLoss {
                        stage_boundary: "stage04_to_stage06",
                        machine: missing.machine,
                        detail: format!(
                            "exact {:?} token for obligation {:?} absent after Stage 06 without recorded disposition",
                            missing.operator, missing.obligation
                        ),
                    });
        }
    }

    report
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

// The production audit owns both rosters. Normalize them in place and keep
// substitution diagnostics ahead of missing obligations, even in strict mode.
fn audit_owned_provenance(
    mut sorted_upstream: Vec<(MachineId, ObligationId)>,
    mut sorted_downstream: Vec<(MachineId, ObligationId)>,
    require_all_present: bool,
) -> FactTransportAuditReport {
    let mut report = FactTransportAuditReport::default();
    sort_if_needed(&mut sorted_upstream);
    sorted_upstream.dedup();
    sort_if_needed(&mut sorted_downstream);
    sorted_downstream.dedup();

    let mut remaining = sorted_upstream.as_slice();
    for &(machine, obligation) in &sorted_downstream {
        let key = (machine, obligation);
        while remaining.first().is_some_and(|candidate| *candidate < key) {
            remaining = &remaining[1..];
        }
        if remaining.first() == Some(&key) {
            report.provenance_obligations_retained += 1;
            remaining = &remaining[1..];
        } else {
            report.provenance_obligations_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage04_to_stage06_provenance",
                    machine,
                    detail: format!(
                        "SelectedInstructionProvenance carries unbacked obligation {obligation:?}"
                    ),
                });
        }
    }
    report.provenance_obligations_absent =
        sorted_upstream.len() - report.provenance_obligations_retained;
    report.provenance_obligations_in =
        sorted_upstream.len() + report.provenance_obligations_substituted;

    if require_all_present && report.provenance_obligations_absent != 0 {
        for (machine, obligation) in sorted_upstream {
            if sorted_downstream
                .binary_search(&(machine, obligation))
                .is_err()
            {
                report
                    .violations
                    .push(FactTransportViolation::UnexplainedLoss {
                        stage_boundary: "stage04_to_stage06_provenance",
                        machine,
                        detail: format!(
                            "required obligation {obligation:?} missing from SelectedInstructionProvenance"
                        ),
                    });
            }
        }
    }

    report
}

struct ExpectedMachineFacts {
    ranges: MachineValueRanges,
    orders: Vec<((ValueId, ValueId), ValueOrder)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RangeOutcome {
    Preserved,
    Lost,
    Widened(ValueRange),
    OverNarrowed(ValueRange),
}

fn classify_range(expected: ValueRange, actual: Option<ValueRange>) -> RangeOutcome {
    match actual {
        None => RangeOutcome::Lost,
        Some(found) if found == expected => RangeOutcome::Preserved,
        Some(found) if found.min < expected.min || found.max > expected.max => {
            RangeOutcome::Widened(found)
        }
        Some(found) => RangeOutcome::OverNarrowed(found),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OrderOutcome {
    Preserved,
    Lost,
    Widened(ValueOrder),
    Strengthened(ValueOrder),
}

fn classify_order(expected: ValueOrder, actual: Option<ValueOrder>) -> OrderOutcome {
    match actual {
        None => OrderOutcome::Lost,
        Some(found) if found == expected => OrderOutcome::Preserved,
        Some(found) if found.intersect(expected) != found => OrderOutcome::Widened(found),
        Some(found) => OrderOutcome::Strengthened(found),
    }
}

fn check_machine_ranges_across_stages(
    report: &mut FactTransportAuditReport,
    machine_id: MachineId,
    terminal_machine: &TerminalMachine,
    expected: &ExpectedMachineFacts,
    abstract_ranges: &ProvedValueRanges,
    legalized_ranges: &ProvedValueRanges,
    selected_ranges: &ProvedValueRanges,
) {
    let stages: [(&'static str, &ProvedValueRanges); 3] = [
        ("stage00_to_stage02", abstract_ranges),
        ("stage02_to_stage04", legalized_ranges),
        ("stage04_to_stage06", selected_ranges),
    ];

    // 1. Expected parameter ranges: attribute each failure once to its earliest failing boundary.
    for &(parameter_id, expected_range) in &expected.ranges.parameters {
        report.entry_ranges_in += 1;
        let mut preserved_across_all = true;
        for &(stage_boundary, stage_ranges) in &stages {
            let actual = stage_ranges
                .machine(machine_id)
                .and_then(|ranges| ranges.parameter(parameter_id));
            match classify_range(expected_range, actual) {
                RangeOutcome::Preserved => {}
                RangeOutcome::Lost => {
                    preserved_across_all = false;
                    report.entry_ranges_lost += 1;
                    report
                        .violations
                        .push(FactTransportViolation::UnexplainedLoss {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "parameter {:?} range [{}, {}] dropped",
                                parameter_id, expected_range.min, expected_range.max
                            ),
                        });
                    break;
                }
                RangeOutcome::Widened(actual_range) => {
                    preserved_across_all = false;
                    report.entry_ranges_widened += 1;
                    report
                        .violations
                        .push(FactTransportViolation::InvalidScopeWidening {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "parameter {:?} range widened from [{}, {}] to [{}, {}]",
                                parameter_id,
                                expected_range.min,
                                expected_range.max,
                                actual_range.min,
                                actual_range.max
                            ),
                        });
                    break;
                }
                RangeOutcome::OverNarrowed(actual_range) => {
                    preserved_across_all = false;
                    report.entry_ranges_substituted += 1;
                    report
                        .violations
                        .push(FactTransportViolation::SilentSubstitution {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "parameter {:?} range unproved over-narrowing from [{}, {}] to [{}, {}]",
                                parameter_id,
                                expected_range.min,
                                expected_range.max,
                                actual_range.min,
                                actual_range.max
                            ),
                        });
                    break;
                }
            }
        }
        if preserved_across_all {
            report.entry_ranges_preserved += 1;
        }
    }

    // 2. Fabricated extra parameter ranges absent from Stage 00 contract.
    let mut fabricated_parameters: Vec<ValueId> = Vec::new();
    for &(_, stage_ranges) in &stages {
        if let Some(actual_machine) = stage_ranges.machine(machine_id) {
            for &(actual_parameter, _) in &actual_machine.parameters {
                if expected.ranges.parameter(actual_parameter).is_none() {
                    fabricated_parameters.push(actual_parameter);
                }
            }
        }
    }
    fabricated_parameters.sort_unstable();
    fabricated_parameters.dedup();
    for fabricated_parameter in fabricated_parameters {
        for &(stage_boundary, stage_ranges) in &stages {
            if let Some(fabricated_range) = stage_ranges
                .machine(machine_id)
                .and_then(|ranges| ranges.parameter(fabricated_parameter))
            {
                report.entry_ranges_in += 1;
                report.entry_ranges_substituted += 1;
                report
                    .violations
                    .push(FactTransportViolation::SilentSubstitution {
                        stage_boundary,
                        machine: machine_id,
                        detail: format!(
                            "fabricated parameter {:?} range [{}, {}] absent from MachineContract",
                            fabricated_parameter, fabricated_range.min, fabricated_range.max
                        ),
                    });
                break;
            }
        }
    }

    // 3. Expected or fabricated return range.
    if let Some(expected_return) = expected.ranges.return_range {
        report.entry_ranges_in += 1;
        let mut preserved_across_all = true;
        for &(stage_boundary, stage_ranges) in &stages {
            let actual = stage_ranges
                .machine(machine_id)
                .and_then(|ranges| ranges.return_range);
            match classify_range(expected_return, actual) {
                RangeOutcome::Preserved => {}
                RangeOutcome::Lost => {
                    preserved_across_all = false;
                    report.entry_ranges_lost += 1;
                    report
                        .violations
                        .push(FactTransportViolation::UnexplainedLoss {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "return range [{}, {}] dropped",
                                expected_return.min, expected_return.max
                            ),
                        });
                    break;
                }
                RangeOutcome::Widened(actual_return) => {
                    preserved_across_all = false;
                    report.entry_ranges_widened += 1;
                    report
                        .violations
                        .push(FactTransportViolation::InvalidScopeWidening {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "return range widened from [{}, {}] to [{}, {}]",
                                expected_return.min,
                                expected_return.max,
                                actual_return.min,
                                actual_return.max
                            ),
                        });
                    break;
                }
                RangeOutcome::OverNarrowed(actual_return) => {
                    preserved_across_all = false;
                    report.entry_ranges_substituted += 1;
                    report
                        .violations
                        .push(FactTransportViolation::SilentSubstitution {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "return range unproved over-narrowing from [{}, {}] to [{}, {}]",
                                expected_return.min,
                                expected_return.max,
                                actual_return.min,
                                actual_return.max
                            ),
                        });
                    break;
                }
            }
        }
        if preserved_across_all {
            report.entry_ranges_preserved += 1;
        }
    } else {
        for &(stage_boundary, stage_ranges) in &stages {
            if let Some(fabricated_return) = stage_ranges
                .machine(machine_id)
                .and_then(|ranges| ranges.return_range)
            {
                report.entry_ranges_in += 1;
                report.entry_ranges_substituted += 1;
                report
                    .violations
                    .push(FactTransportViolation::SilentSubstitution {
                        stage_boundary,
                        machine: machine_id,
                        detail: format!(
                            "fabricated return range [{}, {}] absent from MachineContract::ensures",
                            fabricated_return.min, fabricated_return.max
                        ),
                    });
                break;
            }
        }
    }

    // 4. Expected parameter orders: attribute each failure once to its earliest failing boundary.
    for &((left_parameter, right_parameter), expected_order) in &expected.orders {
        report.parameter_orders_in += 1;
        let mut preserved_across_all = true;
        for &(stage_boundary, stage_ranges) in &stages {
            let actual = stage_ranges.parameter_order(machine_id, left_parameter, right_parameter);
            match classify_order(expected_order, actual) {
                OrderOutcome::Preserved => {}
                OrderOutcome::Lost => {
                    preserved_across_all = false;
                    report.parameter_orders_lost += 1;
                    report
                        .violations
                        .push(FactTransportViolation::UnexplainedLoss {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "parameter order ({:?}, {:?}) = {:?} dropped",
                                left_parameter, right_parameter, expected_order
                            ),
                        });
                    break;
                }
                OrderOutcome::Widened(actual_order) => {
                    preserved_across_all = false;
                    report.parameter_orders_widened += 1;
                    report
                        .violations
                        .push(FactTransportViolation::InvalidScopeWidening {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "parameter order ({:?}, {:?}) widened from {:?} to {:?}",
                                left_parameter, right_parameter, expected_order, actual_order
                            ),
                        });
                    break;
                }
                OrderOutcome::Strengthened(actual_order) => {
                    preserved_across_all = false;
                    report.parameter_orders_substituted += 1;
                    report
                        .violations
                        .push(FactTransportViolation::SilentSubstitution {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "parameter order ({:?}, {:?}) unproved strengthening from {:?} to {:?}",
                                left_parameter, right_parameter, expected_order, actual_order
                            ),
                        });
                    break;
                }
            }
        }
        if preserved_across_all {
            report.parameter_orders_preserved += 1;
        }
    }

    // 5. Fabricated extra parameter orders on unconstrained parameter pairs.
    let mut all_parameter_ids: Vec<ValueId> = terminal_machine
        .parameters
        .iter()
        .map(|parameter| parameter.id)
        .collect();
    for &(_, stage_ranges) in &stages {
        if let Some(actual_machine) = stage_ranges.machine(machine_id) {
            all_parameter_ids.extend(actual_machine.parameters.iter().map(|(id, _)| *id));
        }
    }
    all_parameter_ids.sort_unstable();
    all_parameter_ids.dedup();

    for left_index in 0..all_parameter_ids.len() {
        for right_index in (left_index + 1)..all_parameter_ids.len() {
            let left_parameter = all_parameter_ids[left_index];
            let right_parameter = all_parameter_ids[right_index];
            if expected
                .orders
                .binary_search_by_key(&(left_parameter, right_parameter), |(pair, _)| *pair)
                .is_ok()
            {
                continue;
            }
            for &(stage_boundary, stage_ranges) in &stages {
                if let Some(fabricated_order) =
                    stage_ranges.parameter_order(machine_id, left_parameter, right_parameter)
                {
                    report.parameter_orders_in += 1;
                    report.parameter_orders_substituted += 1;
                    report
                        .violations
                        .push(FactTransportViolation::SilentSubstitution {
                            stage_boundary,
                            machine: machine_id,
                            detail: format!(
                                "fabricated parameter order ({:?}, {:?}) = {:?} absent from MachineContract::requires",
                                left_parameter, right_parameter, fabricated_order
                            ),
                        });
                    break;
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
struct Stage00IndexSealCandidate {
    machine: MachineId,
    obligation: ObligationId,
    index: ValueId,
    length: ValueId,
}

fn index_stage00_index_seals(
    evidence_seals: &[ObligationEvidenceSeal],
) -> Vec<Stage00IndexSealCandidate> {
    let mut candidates = Vec::new();
    for seal in evidence_seals {
        if seal.fingerprint == [0u8; 32] {
            continue;
        }
        let Proposition::LessThan(
            ScalarTerm::Value {
                id: index,
                scalar_type: ScalarType::Integer(index_type),
            },
            ScalarTerm::Value {
                id: length,
                scalar_type: ScalarType::Integer(length_type),
            },
        ) = &seal.goal
        else {
            continue;
        };
        if index == length
            || index_type != length_type
            || index_type.sign() != IntegerSign::Unsigned
            || index_type.is_address()
            || index_type.bits() != Some(64)
        {
            continue;
        }
        candidates.push(Stage00IndexSealCandidate {
            machine: seal.machine,
            obligation: seal.obligation,
            index: *index,
            length: *length,
        });
    }
    if candidates.len() > 1 && !candidates.is_sorted_by_key(|candidate| candidate.machine) {
        candidates.sort_by_key(|candidate| candidate.machine);
    }
    candidates
}

fn extract_expected_stage00_index_seals(
    terminal_machine: &TerminalMachine,
    machine_seals: &[Stage00IndexSealCandidate],
) -> Vec<ExpectedStage00IndexSeal> {
    if machine_seals.is_empty() {
        return Vec::new();
    }
    let mut operation_obligations: Vec<(ObligationId, OperationId)> = Vec::new();
    let scalar_types: Vec<(ValueId, ScalarType)> = terminal_machine
        .scalar_values()
        .map(|declaration| (declaration.id, declaration.scalar_type))
        .collect();
    let value_types = terminal_semantics::SortedValueTypes::new(scalar_types);

    for operation in terminal_machine.operations() {
        if let Some(ref resolved_types) = value_types
            && let Ok(Some((obligation, _))) =
                terminal_semantics::operation_safety_goal(operation, resolved_types)
        {
            operation_obligations.push((obligation, operation.id));
        }
        for projection in operation.kind.structural_projections() {
            for (_, obligation) in projection
                .path
                .iter()
                .filter_map(StructuralPathSegment::runtime_index)
            {
                operation_obligations.push((obligation, operation.id));
            }
        }
        if let OperationKind::EstablishReference {
            storage:
                Some(ReferenceStorageView {
                    window_end: Some((_, obligation)),
                    ..
                }),
            ..
        } = &operation.kind
        {
            operation_obligations.push((*obligation, operation.id));
        }
        if let OperationKind::EstablishElementView {
            region:
                ElementViewRegion::WholeRepresentation { obligation, .. }
                | ElementViewRegion::RepresentationBytes { obligation, .. },
            ..
        } = &operation.kind
        {
            operation_obligations.push((*obligation, operation.id));
        }
        if let OperationKind::WriteOnlyPrimitiveStore {
            range_obligation: Some(obligation),
            ..
        } = &operation.kind
        {
            operation_obligations.push((*obligation, operation.id));
        }
    }
    sort_if_needed(&mut operation_obligations);
    operation_obligations.dedup();

    let mut expected = Vec::new();
    for seal in machine_seals {
        let start =
            operation_obligations.partition_point(|(obligation, _)| *obligation < seal.obligation);
        for &(obligation, operation) in &operation_obligations[start..] {
            if obligation != seal.obligation {
                break;
            }
            expected.push(ExpectedStage00IndexSeal {
                machine: terminal_machine.id,
                operation,
                obligation,
                index: seal.index,
                length: seal.length,
            });
        }
    }
    expected
}

fn check_sealed_index_orders_across_stages(
    report: &mut FactTransportAuditReport,
    machine_id: MachineId,
    expected_stage00: Option<&[ExpectedStage00IndexSeal]>,
    abstract_seals: &[SealedIndexOrder],
    legalized_seals: &[SealedIndexOrder],
    selected_seals: &[SealedIndexOrder],
) {
    let zero_digest = [0u8; 32];
    let mut abstract_flagged_stage00 = vec![false; abstract_seals.len()];
    let mut legalized_matched = vec![false; legalized_seals.len()];
    let mut selected_matched = vec![false; selected_seals.len()];

    // Stage 00 -> Stage 02 cross-check when PSIOEVD\0 seals are provided.
    if let Some(stage00_seals) = expected_stage00 {
        let mut abstract_matched_by_stage00 = vec![false; abstract_seals.len()];
        for expected_seal in stage00_seals {
            if let Some(position) = abstract_seals.iter().enumerate().find_map(|(index, seal)| {
                (!abstract_matched_by_stage00[index]
                    && seal.machine == expected_seal.machine
                    && seal.operation == expected_seal.operation
                    && seal.obligation == expected_seal.obligation
                    && seal.index == expected_seal.index
                    && seal.length == expected_seal.length
                    && seal.accepted_fact != zero_digest)
                    .then_some(index)
            }) {
                abstract_matched_by_stage00[position] = true;
            } else if let Some(position) =
                abstract_seals.iter().enumerate().find_map(|(index, seal)| {
                    (!abstract_matched_by_stage00[index]
                        && seal.machine == expected_seal.machine
                        && seal.operation == expected_seal.operation
                        && seal.obligation == expected_seal.obligation)
                        .then_some(index)
                })
            {
                abstract_matched_by_stage00[position] = true;
                abstract_flagged_stage00[position] = true;
                report.sealed_index_orders_in += 1;
                report.sealed_index_orders_substituted += 1;
                let altered = &abstract_seals[position];
                report
                    .violations
                    .push(FactTransportViolation::SilentSubstitution {
                        stage_boundary: "stage00_to_stage02",
                        machine: machine_id,
                        detail: format!(
                            "Stage 02 SealedIndexOrder altered from Stage 00 PSIOEVD at op {:?} obligation {:?}: expected ({:?} < {:?}), got ({:?} < {:?})",
                            expected_seal.operation,
                            expected_seal.obligation,
                            expected_seal.index,
                            expected_seal.length,
                            altered.index,
                            altered.length
                        ),
                    });
                consume_exact_copy(altered, legalized_seals, &mut legalized_matched);
                consume_exact_copy(altered, selected_seals, &mut selected_matched);
            } else {
                report.sealed_index_orders_in += 1;
                report.sealed_index_orders_lost += 1;
                report
                    .violations
                    .push(FactTransportViolation::UnexplainedLoss {
                        stage_boundary: "stage00_to_stage02",
                        machine: machine_id,
                        detail: format!(
                            "Stage 00 PSIOEVD index seal at op {:?} obligation {:?} ({:?} < {:?}) dropped before Stage 02",
                            expected_seal.operation,
                            expected_seal.obligation,
                            expected_seal.index,
                            expected_seal.length
                        ),
                    });
            }
        }

        // Any Stage 02 seal not backed by a Stage 00 expected seal is forged at Stage 00->02.
        for (index, seal) in abstract_seals.iter().enumerate() {
            if !abstract_matched_by_stage00[index] {
                abstract_flagged_stage00[index] = true;
                report.sealed_index_orders_in += 1;
                report.sealed_index_orders_substituted += 1;
                report
                    .violations
                    .push(FactTransportViolation::SilentSubstitution {
                        stage_boundary: "stage00_to_stage02",
                        machine: machine_id,
                        detail: format!(
                            "forged Stage 02 SealedIndexOrder at op {:?} obligation {:?} absent from Stage 00 PSIOEVD",
                            seal.operation, seal.obligation
                        ),
                    });
                consume_exact_copy(seal, legalized_seals, &mut legalized_matched);
                consume_exact_copy(seal, selected_seals, &mut selected_matched);
            }
        }
    }

    // Stage 02 -> Stage 04 -> Stage 06 1-to-1 tracking for each valid Stage 02 seal.
    for (upstream_index, upstream) in abstract_seals.iter().enumerate() {
        if abstract_flagged_stage00[upstream_index] {
            continue;
        }
        report.sealed_index_orders_in += 1;

        if upstream.accepted_fact == zero_digest {
            report.sealed_index_orders_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage02_to_stage04",
                    machine: machine_id,
                    detail: format!(
                        "upstream SealedIndexOrder at op {:?} obligation {:?} carries zero digest",
                        upstream.operation, upstream.obligation
                    ),
                });
            consume_exact_copy(upstream, legalized_seals, &mut legalized_matched);
            consume_exact_copy(upstream, selected_seals, &mut selected_matched);
            continue;
        }

        let duplicate_upstream_site = abstract_seals[..upstream_index].iter().any(|prior| {
            prior.machine == upstream.machine
                && prior.operation == upstream.operation
                && prior.obligation == upstream.obligation
        });
        if duplicate_upstream_site {
            report.sealed_index_orders_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage02_to_stage04",
                    machine: machine_id,
                    detail: format!(
                        "duplicate upstream SealedIndexOrder at op {:?} obligation {:?}",
                        upstream.operation, upstream.obligation
                    ),
                });
            consume_exact_copy(upstream, legalized_seals, &mut legalized_matched);
            consume_exact_copy(upstream, selected_seals, &mut selected_matched);
            continue;
        }

        // Check Stage 02 -> Stage 04
        if let Some(legalized_pos) =
            find_unmatched_exact(upstream, legalized_seals, &legalized_matched)
        {
            legalized_matched[legalized_pos] = true;
        } else if let Some(altered_pos) =
            find_unmatched_same_site(upstream, legalized_seals, &legalized_matched)
        {
            legalized_matched[altered_pos] = true;
            let altered = &legalized_seals[altered_pos];
            report.sealed_index_orders_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage02_to_stage04",
                    machine: machine_id,
                    detail: format!(
                        "SealedIndexOrder altered at op {:?} obligation {:?}: expected ({:?} < {:?}), got ({:?} < {:?})",
                        upstream.operation,
                        upstream.obligation,
                        upstream.index,
                        upstream.length,
                        altered.index,
                        altered.length
                    ),
                });
            consume_exact_copy(altered, selected_seals, &mut selected_matched);
            continue;
        } else {
            report.sealed_index_orders_lost += 1;
            report
                .violations
                .push(FactTransportViolation::UnexplainedLoss {
                    stage_boundary: "stage02_to_stage04",
                    machine: machine_id,
                    detail: format!(
                        "SealedIndexOrder at op {:?} obligation {:?} ({:?} < {:?}) dropped",
                        upstream.operation, upstream.obligation, upstream.index, upstream.length
                    ),
                });
            continue;
        }

        // Check Stage 04 -> Stage 06
        if let Some(selected_pos) =
            find_unmatched_exact(upstream, selected_seals, &selected_matched)
        {
            selected_matched[selected_pos] = true;
            report.sealed_index_orders_preserved += 1;
        } else if let Some(altered_pos) =
            find_unmatched_same_site(upstream, selected_seals, &selected_matched)
        {
            selected_matched[altered_pos] = true;
            let altered = &selected_seals[altered_pos];
            report.sealed_index_orders_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage04_to_stage06",
                    machine: machine_id,
                    detail: format!(
                        "SealedIndexOrder altered at op {:?} obligation {:?}: expected ({:?} < {:?}), got ({:?} < {:?})",
                        upstream.operation,
                        upstream.obligation,
                        upstream.index,
                        upstream.length,
                        altered.index,
                        altered.length
                    ),
                });
        } else {
            report.sealed_index_orders_lost += 1;
            report
                .violations
                .push(FactTransportViolation::UnexplainedLoss {
                    stage_boundary: "stage04_to_stage06",
                    machine: machine_id,
                    detail: format!(
                        "SealedIndexOrder at op {:?} obligation {:?} ({:?} < {:?}) dropped",
                        upstream.operation, upstream.obligation, upstream.index, upstream.length
                    ),
                });
        }
    }

    // Any unmatched legalized seal is zero-digest, duplicate, or forged at Stage 02 -> Stage 04.
    for (index, downstream) in legalized_seals.iter().enumerate() {
        if legalized_matched[index] {
            continue;
        }
        report.sealed_index_orders_in += 1;
        report.sealed_index_orders_substituted += 1;
        let detail = describe_unmatched_downstream_seal(downstream, abstract_seals, zero_digest);
        report
            .violations
            .push(FactTransportViolation::SilentSubstitution {
                stage_boundary: "stage02_to_stage04",
                machine: machine_id,
                detail,
            });
        consume_exact_copy(downstream, selected_seals, &mut selected_matched);
    }

    // Any unmatched selected seal is zero-digest, duplicate, or forged at Stage 04 -> Stage 06.
    for (index, downstream) in selected_seals.iter().enumerate() {
        if selected_matched[index] {
            continue;
        }
        report.sealed_index_orders_in += 1;
        report.sealed_index_orders_substituted += 1;
        let detail = describe_unmatched_downstream_seal(downstream, abstract_seals, zero_digest);
        report
            .violations
            .push(FactTransportViolation::SilentSubstitution {
                stage_boundary: "stage04_to_stage06",
                machine: machine_id,
                detail,
            });
    }
}

fn find_unmatched_exact(
    target: &SealedIndexOrder,
    seals: &[SealedIndexOrder],
    matched: &[bool],
) -> Option<usize> {
    seals
        .iter()
        .enumerate()
        .find_map(|(index, candidate)| (!matched[index] && candidate == target).then_some(index))
}

fn find_unmatched_same_site(
    target: &SealedIndexOrder,
    seals: &[SealedIndexOrder],
    matched: &[bool],
) -> Option<usize> {
    seals.iter().enumerate().find_map(|(index, candidate)| {
        (!matched[index]
            && candidate.machine == target.machine
            && candidate.operation == target.operation
            && candidate.obligation == target.obligation)
            .then_some(index)
    })
}

fn consume_exact_copy(target: &SealedIndexOrder, seals: &[SealedIndexOrder], matched: &mut [bool]) {
    if let Some(position) = find_unmatched_exact(target, seals, matched) {
        matched[position] = true;
    }
}

fn describe_unmatched_downstream_seal(
    downstream: &SealedIndexOrder,
    upstream_seals: &[SealedIndexOrder],
    zero_digest: [u8; 32],
) -> String {
    if downstream.accepted_fact == zero_digest {
        format!(
            "downstream SealedIndexOrder at op {:?} obligation {:?} carries zero digest",
            downstream.operation, downstream.obligation
        )
    } else if upstream_seals.contains(downstream) {
        format!(
            "duplicate downstream SealedIndexOrder at op {:?} obligation {:?}",
            downstream.operation, downstream.obligation
        )
    } else if upstream_seals.iter().any(|candidate| {
        candidate.machine == downstream.machine
            && candidate.operation == downstream.operation
            && candidate.obligation == downstream.obligation
    }) {
        format!(
            "coexisting forged downstream SealedIndexOrder at already-matched site op {:?} obligation {:?}",
            downstream.operation, downstream.obligation
        )
    } else {
        format!(
            "forged downstream SealedIndexOrder at op {:?} obligation {:?} with no upstream seal",
            downstream.operation, downstream.obligation
        )
    }
}

fn collect_legalized_exact_tokens(
    module: &TerminalModule,
    legalized_plan: &LegalizedOperationPlan,
    selected_plan: &SelectedInstructionPlan,
    lowered_machines: &[MachineId],
    origins: Option<&operation_evidence::fact_transport::NativeFactTransportTable>,
) -> (
    Vec<ExactOperationTokenRecord>,
    Vec<ProofKey>,
    OperandDefinitions,
) {
    use operation_evidence::fact_transport::{ObligationOrigin, SealedSiteOwner};
    let mut evidence = Vec::new();
    if let Some(table) = origins {
        for row in table.all_sealed_site_facts() {
            if let SealedSiteOwner::Operation(op) = row.owner {
                evidence.push((row.machine, op, row.obligation, row.accepted_fact));
            }
        }
        for row in table.obligation_origins() {
            if let ObligationOrigin::Reconstructed {
                owner: SealedSiteOwner::Operation(op),
                accepted_fact,
            } = row.origin
            {
                evidence.push((row.machine, op, row.obligation, accepted_fact));
            }
        }
        sort_if_needed(&mut evidence);
    }
    let mut retained_proofs = Vec::new();
    let mut definitions = OperandDefinitions::default();
    let mut tokens = Vec::new();
    for function in &legalized_plan.scalar_functions {
        if lowered_machines.binary_search(&function.machine).is_err() {
            continue;
        }
        let start = definitions.forwarded.len();
        collect_single_edge_inputs(function, &mut definitions.forwarded);
        sort_by_key_if_needed(&mut definitions.forwarded[start..], |row| row.1);
        let widened = widening::collect(
            function,
            selected_plan,
            &definitions.forwarded[start..],
            &evidence,
        );
        definitions.forwarded.extend(widened);
        collect_parameter_lengths(module, function, &mut definitions.forwarded);
        entry_lengths::collect_hoisted(module, function, selected_plan, &mut definitions);
        register_fields::collect_register_fields(module, function, selected_plan, &mut definitions);
        // Adjacency within one block excludes intervening writes, calls and
        // predecessor changes. A snapshot captured here can outlive the record.
        for block in &function.blocks {
            collect_field_reads(
                function.machine,
                &block.instructions,
                &mut definitions.forwarded,
            );
            for pair in block.instructions.windows(2) {
                if let Some((captured, original)) =
                    initial_field_snapshot(module, &pair[0], &pair[1])
                {
                    definitions
                        .forwarded
                        .push((function.machine, captured, original));
                }
            }
        }
        for instruction in function.instructions() {
            match instruction.kind {
                LegalizedScalarInstructionKind::ExactBinary {
                    operator,
                    left,
                    right,
                    obligation,
                    accepted_fact,
                } => {
                    let exact_operator = match operator {
                        LegalizedExactIntegerOperator::Add => ExactArithmeticKind::Add,
                        LegalizedExactIntegerOperator::Subtract => ExactArithmeticKind::Subtract,
                        LegalizedExactIntegerOperator::Multiply => ExactArithmeticKind::Multiply,
                        LegalizedExactIntegerOperator::Divide => ExactArithmeticKind::Divide,
                        LegalizedExactIntegerOperator::Remainder => ExactArithmeticKind::Remainder,
                    };
                    tokens.push(ExactOperationTokenRecord {
                        machine: function.machine,
                        operator: exact_operator,
                        obligation,
                        accepted_fact,
                        left_value: Some(left),
                        right_value: Some(right),
                    });
                }
                LegalizedScalarInstructionKind::ExactShiftLeft {
                    value,
                    count,
                    obligation,
                    accepted_fact,
                } => {
                    tokens.push(ExactOperationTokenRecord {
                        machine: function.machine,
                        operator: ExactArithmeticKind::ShiftLeft,
                        obligation,
                        accepted_fact,
                        left_value: Some(value),
                        right_value: Some(count),
                    });
                }
                LegalizedScalarInstructionKind::ExactShiftRight {
                    value,
                    count,
                    obligation,
                    accepted_fact,
                } => {
                    tokens.push(ExactOperationTokenRecord {
                        machine: function.machine,
                        operator: ExactArithmeticKind::ShiftRight,
                        obligation,
                        accepted_fact,
                        left_value: Some(value),
                        right_value: Some(count),
                    });
                }
                LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                | LegalizedScalarInstructionKind::StaticInterrupt { .. }
                | LegalizedScalarInstructionKind::AccessLifecycle { .. }
                | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
                | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
                | LegalizedScalarInstructionKind::SplitRun { .. }
                | LegalizedScalarInstructionKind::MergeRun { .. }
                | LegalizedScalarInstructionKind::InitializeByteRun { .. }
                | LegalizedScalarInstructionKind::EstablishRunSlice { .. }
                | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
                | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                | LegalizedScalarInstructionKind::MachineAddress { .. }
                | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
                | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
                | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
                | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
                | LegalizedScalarInstructionKind::FxState { .. }
                | LegalizedScalarInstructionKind::RegisterAccess { .. }
                | LegalizedScalarInstructionKind::PortWrite { .. }
                | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
                | LegalizedScalarInstructionKind::AtomicFence { .. }
                | LegalizedScalarInstructionKind::SelectMachine { .. }
                | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                | LegalizedScalarInstructionKind::AtomicAccess { .. }
                | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation { .. }
                | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
                | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
                | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
                | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
                | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
                | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
                | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
                | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                | LegalizedScalarInstructionKind::EstablishRecord { .. }
                | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                | LegalizedScalarInstructionKind::EstablishCase { .. }
                | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
                | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
                | LegalizedScalarInstructionKind::BorrowAt { .. }
                | LegalizedScalarInstructionKind::UpgradeMutability { .. }
                | LegalizedScalarInstructionKind::EstablishReference { .. }
                | LegalizedScalarInstructionKind::ReleaseReference { .. }
                | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
                | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { .. }
                | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
                | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore { .. }
                | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
                | LegalizedScalarInstructionKind::StoreStructuralField { .. }
                | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
                | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
                | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
                | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
                | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
                | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
                | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
                | LegalizedScalarInstructionKind::EstablishElementView { .. }
                | LegalizedScalarInstructionKind::ElementViewWrite { .. }
                | LegalizedScalarInstructionKind::ElementViewSubslice { .. }
                | LegalizedScalarInstructionKind::ElementViewRead { .. }
                | LegalizedScalarInstructionKind::ElementViewLength { .. }
                | LegalizedScalarInstructionKind::Constant(_)
                | LegalizedScalarInstructionKind::BooleanNot { .. }
                | LegalizedScalarInstructionKind::IntegerWiden { .. }
                | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                | LegalizedScalarInstructionKind::Call(_)
                | LegalizedScalarInstructionKind::BoundarySettlement(_)
                | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
                | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                | LegalizedScalarInstructionKind::TrappingBinary { .. }
                | LegalizedScalarInstructionKind::TrappingConvert { .. }
                | LegalizedScalarInstructionKind::WrappingRemainder { .. }
                | LegalizedScalarInstructionKind::WrappingDivide { .. }
                | LegalizedScalarInstructionKind::WrappingAdd { .. }
                | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                | LegalizedScalarInstructionKind::BitwiseOr { .. }
                | LegalizedScalarInstructionKind::BitwiseXor { .. }
                | LegalizedScalarInstructionKind::BitwiseNot { .. }
                | LegalizedScalarInstructionKind::BitOp { .. }
                | LegalizedScalarInstructionKind::Compare { .. } => continue,
            }
            let record = tokens.last().expect("exact instruction");
            let key = proof_key(record);
            if evidence
                .binary_search(&(key.0, instruction.operation, key.1, key.2))
                .is_ok()
            {
                retained_proofs.push(key);
                if let Some(result) = instruction.result {
                    definitions.arithmetic.push(ExactDefinition {
                        operation: instruction.operation,
                        value: result.value,
                        scalar_type: result.scalar_type,
                        token: *record,
                    });
                }
            }
        }
    }
    sort_if_needed(&mut retained_proofs);
    sort_by_key_if_needed(&mut definitions.arithmetic, |row| {
        (row.token.machine, row.value)
    });
    sort_if_needed(&mut definitions.hoisted);
    sort_if_needed(&mut definitions.forwarded);
    (tokens, retained_proofs, definitions)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum BackedNonExactKind {
    WrappingDivide {
        left_value: ValueId,
        right_value: ValueId,
    },
    WrappingRemainder {
        left_value: ValueId,
        right_value: ValueId,
    },
    StructuralAddOnly,
    StructuralAddOrSubtract,
    StructuralSubtractOrDivide,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct BackedNonExactFact {
    machine: MachineId,
    obligation: ObligationId,
    accepted_fact: [u8; 32],
    kind: BackedNonExactKind, // Bounds which selected exact opcodes may reuse this non-exact proof.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SelectedExactTokenRecord {
    record: ExactOperationTokenRecord,
    literals: [Option<i128>; 2], // Immediate or locally materialized constant values for `[left, right]`.
}

fn integer_value_to_i128(value: IntegerValue) -> Option<i128> {
    match value {
        IntegerValue::Unsigned(unsigned_value) => i128::try_from(unsigned_value).ok(),
        IntegerValue::Signed(signed_value) => Some(signed_value),
    }
}

fn verify_backed_non_exact_token(
    backed_entries: &[BackedNonExactFact],
    downstream: &ExactOperationTokenRecord,
) -> Result<(), String> {
    let mut failure_reason: Option<String> = None;
    for entry in backed_entries {
        match entry.kind {
            BackedNonExactKind::WrappingDivide {
                left_value,
                right_value,
            } => {
                if downstream.operator != ExactArithmeticKind::Divide {
                    failure_reason = Some(format!(
                        "backed WrappingDivide obligation {:?} substituted to {:?}",
                        downstream.obligation, downstream.operator
                    ));
                    continue;
                }
                match check_exact_operands(
                    ExactArithmeticKind::Divide,
                    Some(left_value),
                    Some(right_value),
                    downstream.left_value,
                    downstream.right_value,
                ) {
                    OperandMatch::Exact => return Ok(()),
                    OperandMatch::Commuted => {
                        failure_reason = Some(format!(
                            "non-commutative operands swapped on backed WrappingDivide for obligation {:?}",
                            downstream.obligation
                        ));
                    }
                    OperandMatch::Mismatch(reason) => {
                        failure_reason = Some(format!(
                            "{reason} on backed WrappingDivide for obligation {:?}",
                            downstream.obligation
                        ));
                    }
                }
            }
            BackedNonExactKind::WrappingRemainder {
                left_value,
                right_value,
            } => {
                if downstream.operator != ExactArithmeticKind::Remainder {
                    failure_reason = Some(format!(
                        "backed WrappingRemainder obligation {:?} substituted to {:?}",
                        downstream.obligation, downstream.operator
                    ));
                    continue;
                }
                match check_exact_operands(
                    ExactArithmeticKind::Remainder,
                    Some(left_value),
                    Some(right_value),
                    downstream.left_value,
                    downstream.right_value,
                ) {
                    OperandMatch::Exact => return Ok(()),
                    OperandMatch::Commuted => {
                        failure_reason = Some(format!(
                            "non-commutative operands swapped on backed WrappingRemainder for obligation {:?}",
                            downstream.obligation
                        ));
                    }
                    OperandMatch::Mismatch(reason) => {
                        failure_reason = Some(format!(
                            "{reason} on backed WrappingRemainder for obligation {:?}",
                            downstream.obligation
                        ));
                    }
                }
            }
            BackedNonExactKind::StructuralAddOnly => {
                if downstream.operator == ExactArithmeticKind::Add {
                    return Ok(());
                }
                failure_reason = Some(format!(
                    "structural add-only obligation {:?} substituted to {:?}",
                    downstream.obligation, downstream.operator
                ));
            }
            BackedNonExactKind::StructuralAddOrSubtract => {
                if matches!(
                    downstream.operator,
                    ExactArithmeticKind::Add | ExactArithmeticKind::Subtract
                ) {
                    return Ok(());
                }
                failure_reason = Some(format!(
                    "structural subslice obligation {:?} substituted to {:?}",
                    downstream.obligation, downstream.operator
                ));
            }
            BackedNonExactKind::StructuralSubtractOrDivide => {
                if matches!(
                    downstream.operator,
                    ExactArithmeticKind::Subtract | ExactArithmeticKind::Divide
                ) {
                    return Ok(());
                }
                failure_reason = Some(format!(
                    "structural element-view obligation {:?} substituted to {:?}",
                    downstream.obligation, downstream.operator
                ));
            }
        }
    }
    Err(failure_reason.unwrap_or_else(|| {
        format!(
            "backed non-exact obligation {:?} rejected for {:?}",
            downstream.obligation, downstream.operator
        )
    }))
}

#[cfg(test)]
fn reconcile_selected_exact_tokens(
    upstream_tokens: &[ExactOperationTokenRecord],
    backed_non_exact_facts: &[BackedNonExactFact],
    integer_constants: &[(MachineId, ValueId, i128)],
    selected_tokens: Vec<SelectedExactTokenRecord>,
    strict: bool,
) -> FactTransportAuditReport {
    reconcile_selected_tokens_with_provenance(
        upstream_tokens,
        &[],
        &OperandDefinitions::default(),
        backed_non_exact_facts,
        integer_constants,
        selected_tokens,
        strict,
    )
}

fn reconcile_selected_tokens_with_provenance(
    upstream_tokens: &[ExactOperationTokenRecord],
    retained_proofs: &[ProofKey],
    definitions: &OperandDefinitions,
    backed_non_exact_facts: &[BackedNonExactFact],
    integer_constants: &[(MachineId, ValueId, i128)],
    selected_tokens: Vec<SelectedExactTokenRecord>,
    strict: bool,
) -> FactTransportAuditReport {
    let mut report = FactTransportAuditReport::default();

    let mut indexed: Vec<_> = upstream_tokens.iter().collect();
    sort_by_key_if_needed(&mut indexed, |record| proof_key(record));

    let zero_identity = AcceptedObligationFactIdentity::from_bytes([0u8; 32]);
    let mut remaining_downstream = Vec::with_capacity(selected_tokens.len());
    for mut selected_token in selected_tokens {
        let key = (
            selected_token.record.machine,
            selected_token.record.obligation,
            selected_token.record.accepted_fact.bytes(),
        );
        let original = indexed
            .binary_search_by_key(&key, |record| proof_key(record))
            .ok()
            .map(|index| indexed[index]);
        if selected_token.record.accepted_fact != zero_identity && original.is_none() {
            let backed_start = backed_non_exact_facts.partition_point(|entry| {
                (entry.machine, entry.obligation, entry.accepted_fact) < key
            });
            let mut backed_end = backed_start;
            while backed_end < backed_non_exact_facts.len()
                && (
                    backed_non_exact_facts[backed_end].machine,
                    backed_non_exact_facts[backed_end].obligation,
                    backed_non_exact_facts[backed_end].accepted_fact,
                ) == key
            {
                backed_end += 1;
            }
            if backed_start < backed_end {
                report.exact_tokens_in += 1;
                match verify_backed_non_exact_token(
                    &backed_non_exact_facts[backed_start..backed_end],
                    &selected_token.record,
                ) {
                    Ok(()) => {
                        report.exact_tokens_retained += 1;
                    }
                    Err(detail) => {
                        report.exact_tokens_substituted += 1;
                        report
                            .violations
                            .push(FactTransportViolation::SilentSubstitution {
                                stage_boundary: "stage04_to_stage06",
                                machine: selected_token.record.machine,
                                detail,
                            });
                    }
                }
                continue;
            }
        }
        if let Some(source) = original
            && !restore_operands(source, &mut selected_token, integer_constants)
        {
            report.exact_tokens_in += 1;
            report.exact_tokens_substituted += 1;
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage04_to_stage06",
                    machine: source.machine,
                    detail: format!(
                        "unverified operands on {:?} for {:?}: expected {:?} and {:?}, found {:?} and {:?}, literals {:?}",
                        source.operator, source.obligation, source.left_value, source.right_value,
                        selected_token.record.left_value, selected_token.record.right_value, selected_token.literals
                    ),
                });
            continue;
        }
        remaining_downstream.push(selected_token.record);
    }

    let token_report = audit_tokens_with_provenance(
        upstream_tokens,
        &remaining_downstream,
        retained_proofs,
        definitions,
        strict,
    );
    report.merge(&token_report);
    report
}

fn collect_backed_non_exact_facts(
    legalized_plan: &LegalizedOperationPlan,
    lowered_machines: &[MachineId],
) -> Vec<BackedNonExactFact> {
    let mut backed = Vec::new();
    for function in &legalized_plan.scalar_functions {
        if lowered_machines.binary_search(&function.machine).is_err() {
            continue;
        }
        for instruction in function.instructions() {
            let backed_entry = match &instruction.kind {
                LegalizedScalarInstructionKind::WrappingDivide {
                    left,
                    right,
                    obligation,
                    accepted_fact,
                } => Some((
                    *obligation,
                    accepted_fact.bytes(),
                    BackedNonExactKind::WrappingDivide {
                        left_value: *left,
                        right_value: *right,
                    },
                )),
                LegalizedScalarInstructionKind::WrappingRemainder {
                    left,
                    right,
                    obligation,
                    accepted_fact,
                } => Some((
                    *obligation,
                    accepted_fact.bytes(),
                    BackedNonExactKind::WrappingRemainder {
                        left_value: *left,
                        right_value: *right,
                    },
                )),
                LegalizedScalarInstructionKind::ByteSequenceSubslice {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::ElementViewSubslice {
                    obligation,
                    accepted_fact,
                    ..
                } => Some((
                    *obligation,
                    accepted_fact.bytes(),
                    BackedNonExactKind::StructuralAddOrSubtract,
                )),
                LegalizedScalarInstructionKind::ByteSequenceRead {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::ByteSequenceWrite {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::ByteSequenceStore {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::ElementViewRead {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::ElementViewWrite {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::ElementViewFixedArray {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore {
                    obligation,
                    accepted_fact,
                    ..
                } => Some((
                    *obligation,
                    accepted_fact.bytes(),
                    BackedNonExactKind::StructuralAddOnly,
                )),
                LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
                    capacity_obligation,
                    accepted_fact,
                    ..
                } => Some((
                    *capacity_obligation,
                    accepted_fact.bytes(),
                    BackedNonExactKind::StructuralAddOnly,
                )),
                LegalizedScalarInstructionKind::EstablishElementView {
                    region,
                    accepted_fact: Some(accepted_fact),
                    ..
                } => match region {
                    ElementViewRegion::RepresentationBytes { obligation, .. }
                    | ElementViewRegion::WholeRepresentation { obligation, .. } => Some((
                        *obligation,
                        accepted_fact.bytes(),
                        BackedNonExactKind::StructuralSubtractOrDivide,
                    )),
                    ElementViewRegion::WholeCollection => None,
                },
                LegalizedScalarInstructionKind::EstablishElementView {
                    accepted_fact: None,
                    ..
                }
                | LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                | LegalizedScalarInstructionKind::StaticInterrupt { .. }
                | LegalizedScalarInstructionKind::AccessLifecycle { .. }
                | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
                | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
                | LegalizedScalarInstructionKind::SplitRun { .. }
                | LegalizedScalarInstructionKind::MergeRun { .. }
                | LegalizedScalarInstructionKind::InitializeByteRun { .. }
                | LegalizedScalarInstructionKind::EstablishRunSlice { .. }
                | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
                | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                | LegalizedScalarInstructionKind::MachineAddress { .. }
                | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
                | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
                | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
                | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
                | LegalizedScalarInstructionKind::FxState { .. }
                | LegalizedScalarInstructionKind::RegisterAccess { .. }
                | LegalizedScalarInstructionKind::PortWrite { .. }
                | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
                | LegalizedScalarInstructionKind::AtomicFence { .. }
                | LegalizedScalarInstructionKind::SelectMachine { .. }
                | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                | LegalizedScalarInstructionKind::AtomicAccess { .. }
                | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
                | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
                | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
                | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
                | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
                | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
                | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
                | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                | LegalizedScalarInstructionKind::EstablishRecord { .. }
                | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                | LegalizedScalarInstructionKind::EstablishCase { .. }
                | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
                | LegalizedScalarInstructionKind::BorrowAt { .. }
                | LegalizedScalarInstructionKind::UpgradeMutability { .. }
                | LegalizedScalarInstructionKind::EstablishReference { .. }
                | LegalizedScalarInstructionKind::ReleaseReference { .. }
                | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
                | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { .. }
                | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
                | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
                | LegalizedScalarInstructionKind::StoreStructuralField { .. }
                | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
                | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
                | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
                | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
                | LegalizedScalarInstructionKind::ElementViewLength { .. }
                | LegalizedScalarInstructionKind::Constant(_)
                | LegalizedScalarInstructionKind::BooleanNot { .. }
                | LegalizedScalarInstructionKind::IntegerWiden { .. }
                | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                | LegalizedScalarInstructionKind::Call(_)
                | LegalizedScalarInstructionKind::BoundarySettlement(_)
                | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
                | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                | LegalizedScalarInstructionKind::TrappingBinary { .. }
                | LegalizedScalarInstructionKind::TrappingConvert { .. }
                | LegalizedScalarInstructionKind::WrappingAdd { .. }
                | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                | LegalizedScalarInstructionKind::ExactShiftRight { .. }
                | LegalizedScalarInstructionKind::ExactBinary { .. }
                | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                | LegalizedScalarInstructionKind::BitwiseOr { .. }
                | LegalizedScalarInstructionKind::BitwiseXor { .. }
                | LegalizedScalarInstructionKind::BitwiseNot { .. }
                | LegalizedScalarInstructionKind::BitOp { .. }
                | LegalizedScalarInstructionKind::Compare { .. } => None,
            };
            if let Some((obligation, accepted_fact, kind)) = backed_entry {
                backed.push(BackedNonExactFact {
                    machine: function.machine,
                    obligation,
                    accepted_fact,
                    kind,
                });
            }
        }
    }
    sort_if_needed(&mut backed);
    backed.dedup();
    backed
}

fn collect_integer_constants(
    legalized_plan: &LegalizedOperationPlan,
    lowered_machines: &[MachineId],
) -> Vec<(MachineId, ValueId, i128)> {
    let mut constants = Vec::new();
    for function in &legalized_plan.scalar_functions {
        if lowered_machines.binary_search(&function.machine).is_err() {
            continue;
        }
        for instruction in function.instructions() {
            if let LegalizedScalarInstructionKind::Constant(literal) = instruction.kind
                && let Some(constant_value) = integer_value_to_i128(literal)
                && let Some(definition) = instruction.result
            {
                constants.push((function.machine, definition.value, constant_value));
            }
        }
    }
    sort_if_needed(&mut constants);
    constants.dedup();
    constants
}

fn lookup_integer_constant(
    integer_constants: &[(MachineId, ValueId, i128)],
    machine: MachineId,
    value_id: ValueId,
) -> Option<i128> {
    // Collection sorts and deduplicates complete triples. Two rows for the
    // same source value therefore disagree, so neither can justify a literal.
    let key = (machine, value_id);
    let first = integer_constants.partition_point(|row| (row.0, row.1) < key);
    let row = integer_constants.get(first)?;
    if (row.0, row.1) != key
        || integer_constants
            .get(first + 1)
            .is_some_and(|next| (next.0, next.1) == key)
    {
        return None;
    }
    Some(row.2)
}

/// Account for both operands of every selected exact operation. A register
/// without a source is never a wildcard. A literal can be an immediate or
/// the value of a materialization used by this instruction.
fn restore_operands(
    original: &ExactOperationTokenRecord,
    selected: &mut SelectedExactTokenRecord,
    integer_constants: &[(MachineId, ValueId, i128)],
) -> bool {
    use ExactArithmeticKind::{Add, Subtract};
    let record = &mut selected.record;
    let [left, mut right] = selected.literals;
    // Selection may emit x - c for x + (-c), or x + c for x - (-c).
    // Check the original negative literal before accepting the new opcode.
    if matches!(
        (original.operator, record.operator),
        (Add, Subtract) | (Subtract, Add)
    ) && let Some(positive) = right
        && positive > 0
    {
        right = Some(-positive);
        record.operator = original.operator;
    }
    let resolve = |actual: Option<ValueId>,
                   literal: Option<i128>,
                   expected: Option<ValueId>,
                   other: Option<ValueId>| {
        let Some(number) = literal else { return actual };
        let agrees = |value| {
            lookup_integer_constant(integer_constants, original.machine, value) == Some(number)
        };
        expected
            .filter(|&id| agrees(id))
            .or_else(|| other.filter(|&id| original.operator.is_commutative() && agrees(id)))
    };
    record.left_value = resolve(
        record.left_value,
        left,
        original.left_value,
        original.right_value,
    );
    record.right_value = resolve(
        record.right_value,
        right,
        original.right_value,
        original.left_value,
    );
    record.left_value.is_some() && record.right_value.is_some()
}

fn extract_selected_exact_instruction_details(
    kind: SelectedInstructionKind,
) -> Option<(
    ExactArithmeticKind,
    ObligationId,
    AcceptedObligationFactIdentity,
    bool,
    Option<i128>,
    Option<IntegerSign>,
)> {
    // Only the 13 Exact* variants out of the full target SelectedInstructionKind
    // catalog carry exact-arithmetic obligation tokens.
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        SelectedInstructionKind::ExactAddI64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Add,
            obligation,
            accepted_fact,
            false,
            None,
            None,
        )),
        SelectedInstructionKind::ExactSubtractI64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Subtract,
            obligation,
            accepted_fact,
            false,
            None,
            None,
        )),
        SelectedInstructionKind::ExactMultiplyI64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Multiply,
            obligation,
            accepted_fact,
            false,
            None,
            None,
        )),
        SelectedInstructionKind::ExactAddI64Immediate {
            immediate,
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Add,
            obligation,
            accepted_fact,
            true,
            integer_value_to_i128(immediate),
            None,
        )),
        SelectedInstructionKind::ExactSubtractI64Immediate {
            immediate,
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Subtract,
            obligation,
            accepted_fact,
            true,
            integer_value_to_i128(immediate),
            None,
        )),
        SelectedInstructionKind::ExactMultiplyI64Immediate {
            immediate,
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Multiply,
            obligation,
            accepted_fact,
            true,
            Some(i128::from(immediate)),
            None,
        )),
        SelectedInstructionKind::ExactDivideU64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Divide,
            obligation,
            accepted_fact,
            false,
            None,
            Some(IntegerSign::Unsigned),
        )),
        SelectedInstructionKind::ExactDivideI64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Divide,
            obligation,
            accepted_fact,
            false,
            None,
            Some(IntegerSign::Signed),
        )),
        SelectedInstructionKind::ExactRemainderU64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Remainder,
            obligation,
            accepted_fact,
            false,
            None,
            Some(IntegerSign::Unsigned),
        )),
        SelectedInstructionKind::ExactRemainderI64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Remainder,
            obligation,
            accepted_fact,
            false,
            None,
            Some(IntegerSign::Signed),
        )),
        SelectedInstructionKind::ExactShiftLeftI64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::ShiftLeft,
            obligation,
            accepted_fact,
            false,
            None,
            None,
        )),
        SelectedInstructionKind::ExactShiftRightI64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::ShiftRight,
            obligation,
            accepted_fact,
            false,
            None,
            Some(IntegerSign::Signed),
        )),
        SelectedInstructionKind::ExactShiftRightU64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::ShiftRight,
            obligation,
            accepted_fact,
            false,
            None,
            Some(IntegerSign::Unsigned),
        )),
        SelectedInstructionKind::Bmi2ExactShiftI64 {
            direction,
            obligation,
            accepted_fact,
        } => {
            let (kind, sign) = match direction {
                selected_instructions::instructions::Bmi2ShiftDirection::Left => {
                    (ExactArithmeticKind::ShiftLeft, None)
                }
                selected_instructions::instructions::Bmi2ShiftDirection::RightLogical => {
                    (ExactArithmeticKind::ShiftRight, Some(IntegerSign::Unsigned))
                }
                selected_instructions::instructions::Bmi2ShiftDirection::RightArithmetic => {
                    (ExactArithmeticKind::ShiftRight, Some(IntegerSign::Signed))
                }
            };
            Some((kind, obligation, accepted_fact, false, None, sign))
        }
        _ => None,
    }
}

fn extract_selected_exact_instruction(
    kind: SelectedInstructionKind,
) -> Option<(
    ExactArithmeticKind,
    ObligationId,
    AcceptedObligationFactIdentity,
    bool,
    Option<i128>,
)> {
    let (operator, obligation, accepted_fact, is_immediate, immediate, _) =
        extract_selected_exact_instruction_details(kind)?;
    Some((operator, obligation, accepted_fact, is_immediate, immediate))
}

/// Optimization can reuse a temporary for an exact result or materialize a
/// constant outside the arithmetic instruction. Recover the producer only
/// from a unique earlier definition in this block.
fn temporary_producer<'a>(
    function: &SelectedFunction,
    block: &'a selected_instructions::SelectedBlock,
    position: usize,
    id: selected_instructions::VirtualRegisterId,
) -> Option<(&'a selected_instructions::SelectedInstruction, ScalarType)> {
    let register = function.virtual_register(id)?;
    let VirtualRegisterOrigin::InstructionScratch { instruction, .. } = register.origin else {
        return None;
    };
    let at = block.instruction_index(instruction)?;
    if at >= position {
        return None;
    }
    let producer = &block.instructions[at];
    if !producer.vreg_defs().eq([id])
        || block.instructions[at + 1..position]
            .iter()
            .any(|later| later.vreg_defs().any(|def| def == id))
    {
        return None;
    }
    Some((producer, register.scalar_type))
}

/// A proof key identifies the source operation. Its arithmetic family alone
/// cannot distinguish signed division, remainder or right shift from unsigned.
fn checked_exact_definition<'source>(
    definitions: &[&'source ExactDefinition],
    key: ProofKey,
    kind: SelectedInstructionKind,
) -> Result<Option<&'source ExactDefinition>, &'static str> {
    let start = definitions.partition_point(|row| proof_key(&row.token) < key);
    let Some(&definition) = definitions
        .get(start)
        .filter(|row| proof_key(&row.token) == key)
    else {
        // Some selected operations are backed by non-exact source operations.
        // The caller must still reconcile these against their own evidence.
        return Ok(None);
    };
    if definitions
        .get(start + 1)
        .is_some_and(|row| proof_key(&row.token) == key)
    {
        return Err("ambiguous exact definition");
    }
    let Some(selected_sign) =
        extract_selected_exact_instruction_details(kind).and_then(|(_, _, _, _, _, sign)| sign)
    else {
        return Ok(Some(definition));
    };
    let Some(integer) = definition.scalar_type.as_integer() else {
        return Err("non-integer exact result");
    };
    if integer.carrier() != semantic_vocabulary::IntegerCarrier::Fixed || integer.bits() > 64 {
        return Err("exact result is not a fixed integer word");
    }
    // Zero extension keeps every narrow unsigned value nonnegative in a
    // signed word. Sign extension does not provide the converse guarantee.
    let fits_both = integer.sign() == IntegerSign::Unsigned && integer.bits() < 64;
    if !fits_both && integer.sign() != selected_sign {
        return Err("exact word signedness changed");
    }
    Ok(Some(definition))
}

fn temporary_exact_result(
    definitions: &[&ExactDefinition],
    machine: MachineId,
    kind: SelectedInstructionKind,
    scalar: ScalarType,
) -> Option<ValueId> {
    let (operator, obligation, accepted, _, _) = extract_selected_exact_instruction(kind)?;
    let key = (machine, obligation, accepted.bytes());
    let definition = checked_exact_definition(definitions, key, kind).ok()??;
    (definition.token.operator == operator && definition.scalar_type.as_checking() == scalar)
        .then_some(definition.value)
}

/// Strength reduction may leave x + (x << k) in a temporary. Recover an
/// exact product only when the original operation and result are among the
/// producer's origins and the two terms use the same typed word.
fn shifted_product(
    definitions: &[ExactDefinition],
    constants: &[(MachineId, ValueId, i128)],
    machine: MachineId,
    provenance: &selected_instructions::SelectedInstructionProvenance,
    scalar: ScalarType,
    input: ValueId,
    shift: u8,
) -> Option<ValueId> {
    let ScalarType::Integer(word) = scalar else {
        return None;
    };
    if word.bits() != Some(64) || shift >= 64 {
        return None;
    }
    let multiplier = 1 + (1_i128 << shift);
    let matches_operands = |variable, literal: Option<ValueId>| {
        variable == Some(input)
            && literal.and_then(|value| lookup_integer_constant(constants, machine, value))
                == Some(multiplier)
    };
    let start = definitions.partition_point(|row| row.token.machine < machine);
    let mut products = definitions[start..]
        .iter()
        .take_while(|row| row.token.machine == machine)
        .filter(|row| {
            let token = row.token;
            token.operator == ExactArithmeticKind::Multiply
                && row.scalar_type.as_checking() == scalar
                && provenance.values.contains(&row.value)
                && provenance.operations.contains(&row.operation)
                && (matches_operands(token.left_value, token.right_value)
                    || matches_operands(token.right_value, token.left_value))
        });
    let product = products.next()?.value;
    products.next().is_none().then_some(product)
}

fn audit_selected_word(
    definitions: &[&ExactDefinition],
    key: ProofKey,
    operator: ExactArithmeticKind,
    kind: SelectedInstructionKind,
    report: &mut FactTransportAuditReport,
) -> Result<(), ()> {
    if matches!(
        operator,
        ExactArithmeticKind::Divide
            | ExactArithmeticKind::Remainder
            | ExactArithmeticKind::ShiftRight
    ) && let Err(reason) = checked_exact_definition(definitions, key, kind)
    {
        report.exact_tokens_in += 1;
        report.exact_tokens_substituted += 1;
        report
            .violations
            .push(FactTransportViolation::SilentSubstitution {
                stage_boundary: "stage04_to_stage06",
                machine: key.0,
                detail: format!("{reason} on {operator:?} for {:?}", key.1),
            });
        return Err(());
    }
    Ok(())
}

fn verify_inlined_callee_records(
    legalized_plan: &LegalizedOperationPlan,
    selected_plan: &SelectedInstructionPlan,
    report: &mut FactTransportAuditReport,
) -> Vec<(MachineId, MachineId)> {
    let records = selected_plan.contracts.inlined_callees();
    if records.is_empty() {
        return Vec::new();
    }
    let mut verified_edges = Vec::with_capacity(records.len());
    for record in records {
        let backed_by_legalized_call = lookup_legalized_function(legalized_plan, record.caller)
            .is_some_and(|caller_function| {
                caller_function.instructions().any(|instruction| {
                    instruction.operation == record.call_operation
                        && matches!(
                            &instruction.kind,
                            LegalizedScalarInstructionKind::Call(call)
                                if call.target.machine() == Some(record.callee)
                                    && matches!(
                                        call.source,
                                        legalized_operations::NativeCallOrigin::Authored
                                    )
                                    && call.suspension_crossing.is_none()
                        )
                })
            });
        if backed_by_legalized_call {
            verified_edges.push((record.callee, record.caller));
        } else {
            report
                .violations
                .push(FactTransportViolation::SilentSubstitution {
                    stage_boundary: "stage04_to_stage06",
                    machine: record.callee,
                    detail: format!(
                        "inlined callee record from caller {:?} at {:?} has no matching legalized call site",
                        record.caller, record.call_operation
                    ),
                });
        }
    }
    sort_if_needed(&mut verified_edges);
    verified_edges.dedup();
    verified_edges
}

fn is_closed_world_internal_body(
    selected_plan: &SelectedInstructionPlan,
    machine: MachineId,
) -> bool {
    let contracts = &selected_plan.contracts;
    machine != selected_plan.entry
        && !contracts.requires_entry_integer_normalization(machine)
        && contracts.function_abi(machine).is_some_and(|abi| {
            abi.assembly_return.is_none() && abi.assembly_hardware_entry.is_none()
        })
        && !contracts
            .publication()
            .code_catalogs()
            .callables()
            .descriptors
            .iter()
            .any(|descriptor| descriptor.machine == machine)
}

fn collect_surviving_direct_callees(selected_plan: &SelectedInstructionPlan) -> Vec<MachineId> {
    let mut callees = Vec::new();
    for function in selected_plan.functions.iter() {
        for instruction in function.instructions_and_terminators() {
            if let Some(callee) = instruction.kind.machine_callee() {
                callees.push(callee);
            }
        }
    }
    sort_if_needed(&mut callees);
    callees.dedup();
    callees
}

fn is_accounted_inlined_callee_with_callees(
    selected_plan: &SelectedInstructionPlan,
    verified_edges: &[(MachineId, MachineId)],
    surviving_direct_callees: &std::cell::OnceCell<Vec<MachineId>>,
    machine: MachineId,
) -> bool {
    if verified_edges.is_empty() || !is_closed_world_internal_body(selected_plan, machine) {
        return false;
    }
    // Any surviving direct call to `machine` means its body cannot be omitted.
    let callees =
        surviving_direct_callees.get_or_init(|| collect_surviving_direct_callees(selected_plan));
    if callees.binary_search(&machine).is_ok() {
        return false;
    }
    // Verify cycle-free reachability along verified (callee -> caller) edges to a
    // surviving function present in `selected_plan`.
    let mut visited = vec![machine];
    let mut stack = vec![machine];
    while let Some(current) = stack.pop() {
        let start = verified_edges.partition_point(|&(callee, _)| callee < current);
        for &(_, caller) in verified_edges[start..]
            .iter()
            .take_while(|&&(callee, _)| callee == current)
        {
            if selected_plan.function(caller).is_some() {
                return true;
            }
            if let Err(position) = visited.binary_search(&caller) {
                visited.insert(position, caller);
                stack.push(caller);
            }
        }
    }
    false
}

#[cfg(test)]
fn is_accounted_inlined_callee(
    selected_plan: &SelectedInstructionPlan,
    verified_edges: &[(MachineId, MachineId)],
    machine: MachineId,
) -> bool {
    let surviving_direct_callees = std::cell::OnceCell::new();
    is_accounted_inlined_callee_with_callees(
        selected_plan,
        verified_edges,
        &surviving_direct_callees,
        machine,
    )
}

fn collect_selected_exact_tokens(
    terminal_module: &TerminalModule,
    legalized_plan: &LegalizedOperationPlan,
    selected_plan: &SelectedInstructionPlan,
    definitions: &OperandDefinitions,
    constants: &[(MachineId, ValueId, i128)],
    report: &mut FactTransportAuditReport,
) -> Vec<SelectedExactTokenRecord> {
    let mut exact: Vec<_> = definitions.arithmetic.iter().collect();
    sort_by_key_if_needed(&mut exact, |row| proof_key(&row.token));
    let mut tokens = Vec::new();
    for function in selected_plan.functions.iter() {
        let mut source_values = build_vreg_source_value_table(function);
        let start = definitions
            .hoisted
            .partition_point(|row| row.0 < function.machine);
        for &(_, register, value) in definitions.hoisted[start..]
            .iter()
            .take_while(|row| row.0 == function.machine)
        {
            if let Some(slot @ None) = source_values.get_mut(register.0 as usize) {
                *slot = Some(value);
            }
        }
        for block in &function.blocks {
            for (position, instruction) in block.instructions.iter().enumerate() {
                if let Some((operator, obligation, accepted_fact, is_immediate, immediate)) =
                    extract_selected_exact_instruction(instruction.kind)
                {
                    let owner_machine = instruction
                        .provenance
                        .inlined_machine()
                        .unwrap_or(function.machine);
                    if audit_selected_word(
                        &exact,
                        (owner_machine, obligation, accepted_fact.bytes()),
                        operator,
                        instruction.kind,
                        report,
                    )
                    .is_err()
                    {
                        continue;
                    }
                    let mut read_values = [None, None];
                    let mut literals = [None, None];
                    for (slot, id) in instruction.vreg_uses().take(2).enumerate() {
                        read_values[slot] = if owner_machine != function.machine {
                            inlined_operands::resolve_inlined_operand(
                                terminal_module,
                                legalized_plan,
                                selected_plan,
                                function,
                                instruction,
                                owner_machine,
                                id,
                                &source_values,
                                definitions,
                            )
                        } else {
                            source_values.get(id.0 as usize).copied().flatten()
                        };
                        if read_values[slot].is_none()
                            && let Some((producer, scalar)) =
                                temporary_producer(function, block, position, id)
                        {
                            if let SelectedInstructionKind::MaterializeI64 { value } = producer.kind
                            {
                                literals[slot] = integer_value_to_i128(value);
                            } else if let SelectedInstructionKind::AddShiftedLeftI64 { shift } =
                                producer.kind
                            {
                                let mut terms = producer.vreg_uses();
                                if let Some(input) = terms.next()
                                    && terms.eq([input])
                                    && let Some(reg) = function.virtual_register(input)
                                    && reg.scalar_type == scalar
                                    && let Some(&Some(value)) = source_values.get(input.0 as usize)
                                {
                                    read_values[slot] = shifted_product(
                                        &definitions.arithmetic,
                                        constants,
                                        owner_machine,
                                        &producer.provenance,
                                        scalar,
                                        value,
                                        shift,
                                    );
                                }
                            } else {
                                read_values[slot] = temporary_exact_result(
                                    &exact,
                                    owner_machine,
                                    producer.kind,
                                    scalar,
                                );
                            }
                        }
                    }
                    if is_immediate {
                        literals[1] = immediate;
                    }
                    let (left_value, right_value) = if is_immediate {
                        (read_values[0], None)
                    } else {
                        (read_values[0], read_values[1])
                    };
                    tokens.push(SelectedExactTokenRecord {
                        record: ExactOperationTokenRecord {
                            machine: owner_machine,
                            operator,
                            obligation,
                            accepted_fact,
                            left_value,
                            right_value,
                        },
                        literals,
                    });
                }
            }
        }
    }
    tokens
}

fn collect_selected_provenance_obligations(
    selected_plan: &SelectedInstructionPlan,
) -> Vec<(MachineId, ObligationId)> {
    let mut provenance = Vec::new();
    for function in selected_plan.functions.iter() {
        for block in &function.blocks {
            for instruction in &block.instructions {
                for &obligation in &instruction.provenance.obligations {
                    provenance.push((function.machine, obligation));
                }
                for &(inlined_machine, obligation) in instruction.provenance.inlined_obligations() {
                    provenance.push((inlined_machine, obligation));
                }
            }
            for &(inlined_machine, obligation) in
                selected_instructions::terminator_instruction(&block.terminator)
                    .provenance
                    .inlined_obligations()
            {
                provenance.push((inlined_machine, obligation));
            }
        }
    }
    provenance
}

fn collect_module_obligations(
    terminal_module: &TerminalModule,
    lowered_machines: &[MachineId],
    upstream_tokens: &[ExactOperationTokenRecord],
    backed_non_exact_facts: &[BackedNonExactFact],
    abstract_ranges: &ProvedValueRanges,
    stage00_evidence_seals: Option<&[ObligationEvidenceSeal]>,
) -> Vec<(MachineId, ObligationId)> {
    let mut obligations = Vec::new();
    for token in upstream_tokens {
        obligations.push((token.machine, token.obligation));
    }
    for entry in backed_non_exact_facts {
        obligations.push((entry.machine, entry.obligation));
    }
    if let Some(seals) = stage00_evidence_seals {
        for seal in seals {
            if lowered_machines.binary_search(&seal.machine).is_ok() {
                obligations.push((seal.machine, seal.obligation));
            }
        }
    }
    for machine in &terminal_module.machines {
        if lowered_machines.binary_search(&machine.id).is_err() {
            continue;
        }
        for sealed in abstract_ranges.sealed_index_orders(machine.id) {
            obligations.push((machine.id, sealed.obligation));
        }
        for ensures_clause in &machine.contract.ensures {
            obligations.push((machine.id, ensures_clause.obligation));
        }
        for invocation in machine.module_invocations() {
            for &obligation_id in invocation.inputs.requirement_obligations {
                obligations.push((machine.id, obligation_id));
            }
        }
        for invocation in machine.boundary_invocations() {
            for &obligation_id in invocation.requirement_obligations {
                obligations.push((machine.id, obligation_id));
            }
        }
        for invocation in machine.callable_invocations() {
            for &obligation_id in invocation.inputs.requirement_obligations {
                obligations.push((machine.id, obligation_id));
            }
        }
        let scalar_types: Vec<(ValueId, ScalarType)> = machine
            .scalar_values()
            .map(|declaration| (declaration.id, declaration.scalar_type))
            .collect();
        let value_types = terminal_semantics::SortedValueTypes::new(scalar_types);
        for block in &machine.blocks {
            for projection in block.terminator.storage_uses() {
                for (_, obligation_id) in projection
                    .path
                    .iter()
                    .filter_map(StructuralPathSegment::runtime_index)
                {
                    obligations.push((machine.id, obligation_id));
                }
            }
        }
        for operation in machine.operations() {
            if let Some(ref resolved_types) = value_types
                && let Ok(Some((obligation_id, _))) =
                    terminal_semantics::operation_safety_goal(operation, resolved_types)
            {
                obligations.push((machine.id, obligation_id));
            }
            for projection in operation.kind.structural_projections() {
                for (_, obligation_id) in projection
                    .path
                    .iter()
                    .filter_map(StructuralPathSegment::runtime_index)
                {
                    obligations.push((machine.id, obligation_id));
                }
            }
            match &operation.kind {
                OperationKind::EstablishReference {
                    storage:
                        Some(ReferenceStorageView {
                            window_end: Some((_, obligation_id)),
                            ..
                        }),
                    ..
                }
                | OperationKind::EstablishElementView {
                    region:
                        ElementViewRegion::WholeRepresentation {
                            obligation: obligation_id,
                            ..
                        }
                        | ElementViewRegion::RepresentationBytes {
                            obligation: obligation_id,
                            ..
                        },
                    ..
                }
                | OperationKind::WriteOnlyPrimitiveStore {
                    range_obligation: Some(obligation_id),
                    ..
                }
                | OperationKind::EstablishPrimitiveLocal {
                    range_obligation: Some(obligation_id),
                    ..
                }
                | OperationKind::AtomicAccess {
                    resident_obligation: Some(obligation_id),
                    ..
                } => {
                    obligations.push((machine.id, *obligation_id));
                }
                OperationKind::EstablishRecord { fields, .. }
                | OperationKind::EstablishStructuralCase { fields, .. } => {
                    for field in fields {
                        if let Some(obligation_id) = field.value.range_obligation() {
                            obligations.push((machine.id, obligation_id));
                        }
                    }
                }
                OperationKind::EstablishScalarCase { fields, .. } => {
                    for field in fields {
                        if let Some(obligation_id) = field.range_obligation {
                            obligations.push((machine.id, obligation_id));
                        }
                    }
                }
                OperationKind::EstablishReference {
                    storage:
                        None
                        | Some(ReferenceStorageView {
                            window_end: None, ..
                        }),
                    ..
                }
                | OperationKind::EstablishElementView {
                    region: ElementViewRegion::WholeCollection,
                    ..
                }
                | OperationKind::WriteOnlyPrimitiveStore {
                    range_obligation: None,
                    ..
                }
                | OperationKind::EstablishPrimitiveLocal {
                    range_obligation: None,
                    ..
                }
                | OperationKind::AtomicAccess {
                    resident_obligation: None,
                    ..
                }
                | OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::BooleanStructuralField { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicFence { .. } => {}
            }
        }
    }
    obligations
}

fn build_vreg_source_value_table(function: &SelectedFunction) -> Vec<Option<ValueId>> {
    let max_register_slot = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize)
        .max()
        .map_or(0, |highest| highest + 1);
    let mut table = vec![None; max_register_slot];
    for register in &function.virtual_registers {
        let source_value = match register.origin {
            VirtualRegisterOrigin::EntryParameter { source_value, .. }
            | VirtualRegisterOrigin::BlockParameter { source_value, .. }
            | VirtualRegisterOrigin::InstructionResult { source_value, .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { source_value, .. } => Some(source_value),
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::AbiTransport { .. } => None,
        };
        table[register.id.0 as usize] = source_value;
    }
    // Propagate source values across CopyI64 instructions so copies preserve operand identity.
    for block in &function.blocks {
        for instruction in &block.instructions {
            if matches!(instruction.kind, SelectedInstructionKind::CopyI64)
                && let (Some(source_register), Some(destination_register)) = (
                    instruction.vreg_uses().next(),
                    instruction.vreg_defs().next(),
                )
                && let Some(source_value) = table.get(source_register.0 as usize).copied().flatten()
                && let Some(destination_slot) = table.get_mut(destination_register.0 as usize)
                && destination_slot.is_none()
            {
                *destination_slot = Some(source_value);
            }
        }
    }
    table
}

/// Independently derive entry parameter bounds, return bounds, and parameter orderings
/// directly from a `TerminalMachine`'s checked contract without calling any compiler producer.
fn independent_extract_machine_facts(machine: &TerminalMachine) -> ExpectedMachineFacts {
    let mut parameter_bounds: Vec<(ValueId, Option<ValueRange>)> = Vec::new();
    for parameter in &machine.parameters {
        if let Some(carrier_range) = ValueRange::from_scalar_type(parameter.scalar_type) {
            parameter_bounds.push((parameter.id, Some(carrier_range)));
        }
    }
    sort_by_key_if_needed(&mut parameter_bounds, |(value_id, _)| *value_id);

    let mut parameter_orders: Vec<((ValueId, ValueId), ValueOrder)> = Vec::new();
    if !parameter_bounds.is_empty() {
        for proposition in machine
            .contract
            .requires
            .iter()
            .chain(&machine.contract.source_checked_requires)
        {
            ingest_proposition(proposition, &mut parameter_bounds, &mut parameter_orders);
        }
    }

    sort_by_key_if_needed(&mut parameter_orders, |(pair, _)| *pair);
    parameter_orders.dedup_by(|later, earlier| {
        if later.0 != earlier.0 {
            return false;
        }
        earlier.1 = earlier.1.intersect(later.1);
        true
    });

    let parameters: Vec<(ValueId, ValueRange)> = parameter_bounds
        .into_iter()
        .filter_map(|(value_id, range)| range.map(|resolved| (value_id, resolved)))
        .collect();

    let return_range = match &machine.result {
        TerminalMachineResult::Scalar(result_value) => {
            if let Some(carrier_range) = ValueRange::from_scalar_type(result_value.scalar_type) {
                let mut result_bounds = [(result_value.id, Some(carrier_range))];
                let mut ignored_orders = Vec::new();
                for ensures_clause in &machine.contract.ensures {
                    ingest_proposition(
                        &ensures_clause.proposition,
                        &mut result_bounds,
                        &mut ignored_orders,
                    );
                }
                result_bounds[0].1
            } else {
                None
            }
        }
        TerminalMachineResult::Unit | TerminalMachineResult::Structural(_) => None,
    };

    ExpectedMachineFacts {
        ranges: MachineValueRanges {
            parameters,
            return_range,
        },
        orders: parameter_orders,
    }
}

#[derive(Clone, Copy)]
enum ContractOperand {
    Value(ValueId),
    Constant(i128),
}

fn scalar_operand(term: &ScalarTerm) -> Option<ContractOperand> {
    match term {
        ScalarTerm::Value { id, .. } => Some(ContractOperand::Value(*id)),
        ScalarTerm::Integer { value, .. } => integer_to_i128(*value).map(ContractOperand::Constant),
        ScalarTerm::Boolean(flag) => Some(ContractOperand::Constant(i128::from(*flag))),
        ScalarTerm::IntegerWiden { operand, .. } => scalar_operand(operand),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => None,
    }
}

fn math_operand(term: &IntegerMathTerm) -> Option<ContractOperand> {
    match term {
        IntegerMathTerm::MathValue { value, .. } => Some(ContractOperand::Value(*value)),
        IntegerMathTerm::IntegerLiteral(literal) => {
            math_literal_to_i128(*literal).map(ContractOperand::Constant)
        }
        IntegerMathTerm::Embed(inner) => scalar_operand(inner),
        IntegerMathTerm::Add(_, _)
        | IntegerMathTerm::Subtract(_, _)
        | IntegerMathTerm::Multiply(_, _)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(_, _)
        | IntegerMathTerm::Remainder(_, _) => None,
    }
}

fn integer_to_i128(value: IntegerValue) -> Option<i128> {
    match value {
        IntegerValue::Signed(signed) => Some(signed),
        IntegerValue::Unsigned(unsigned) => i128::try_from(unsigned).ok(),
    }
}

fn math_literal_to_i128(literal: IntegerMathLiteral) -> Option<i128> {
    if literal.negative() {
        if literal.magnitude() == (i128::MAX as u128) + 1 {
            Some(i128::MIN)
        } else {
            i128::try_from(literal.magnitude())
                .ok()
                .map(|magnitude| -magnitude)
        }
    } else {
        i128::try_from(literal.magnitude()).ok()
    }
}

fn ingest_proposition(
    proposition: &Proposition,
    bounds: &mut [(ValueId, Option<ValueRange>)],
    orders: &mut Vec<((ValueId, ValueId), ValueOrder)>,
) {
    match proposition {
        Proposition::Conjunction(parts) => {
            for part in parts {
                ingest_proposition(part, bounds, orders);
            }
        }
        Proposition::Equal(left, right) => {
            match (left, right) {
                (ScalarTerm::Boolean(expected_flag), other)
                | (other, ScalarTerm::Boolean(expected_flag)) => {
                    ingest_boolean_scalar(other, *expected_flag, bounds, orders);
                }
                _ => {}
            }
            ingest_comparison(
                scalar_operand(left),
                scalar_operand(right),
                ValueOrder::EQUAL,
                bounds,
                orders,
            );
        }
        Proposition::LessThan(left, right) => {
            ingest_comparison(
                scalar_operand(left),
                scalar_operand(right),
                ValueOrder::LESS,
                bounds,
                orders,
            );
        }
        Proposition::LessOrEqual(left, right) => {
            ingest_comparison(
                scalar_operand(left),
                scalar_operand(right),
                ValueOrder::LESS_OR_EQUAL,
                bounds,
                orders,
            );
        }
        Proposition::IntegerMathEqual(left, right) => {
            ingest_comparison(
                math_operand(left),
                math_operand(right),
                ValueOrder::EQUAL,
                bounds,
                orders,
            );
        }
        Proposition::IntegerMathLessThan(left, right) => {
            ingest_comparison(
                math_operand(left),
                math_operand(right),
                ValueOrder::LESS,
                bounds,
                orders,
            );
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            ingest_comparison(
                math_operand(left),
                math_operand(right),
                ValueOrder::LESS_OR_EQUAL,
                bounds,
                orders,
            );
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => {}
    }
}

fn ingest_boolean_scalar(
    term: &ScalarTerm,
    expected_flag: bool,
    bounds: &mut [(ValueId, Option<ValueRange>)],
    orders: &mut Vec<((ValueId, ValueId), ValueOrder)>,
) {
    let (left, right, base_order) = match term {
        ScalarTerm::BooleanNot { operand } => {
            ingest_boolean_scalar(operand, !expected_flag, bounds, orders);
            return;
        }
        ScalarTerm::IntegerLessThan { left, right, .. } => (left, right, ValueOrder::LESS),
        ScalarTerm::IntegerLessOrEqual { left, right, .. } => {
            (left, right, ValueOrder::LESS_OR_EQUAL)
        }
        ScalarTerm::IntegerEqual { left, right, .. } => (left, right, ValueOrder::EQUAL),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => return,
    };
    let effective_order = if expected_flag {
        base_order
    } else {
        base_order.negated()
    };
    ingest_comparison(
        scalar_operand(left),
        scalar_operand(right),
        effective_order,
        bounds,
        orders,
    );
}

fn ingest_comparison(
    left: Option<ContractOperand>,
    right: Option<ContractOperand>,
    order: ValueOrder,
    bounds: &mut [(ValueId, Option<ValueRange>)],
    orders: &mut Vec<((ValueId, ValueId), ValueOrder)>,
) {
    let (target_value, constant_value, resolved_order) = match (left, right) {
        (Some(ContractOperand::Value(left_id)), Some(ContractOperand::Value(right_id))) => {
            if left_id != right_id
                && bounds
                    .binary_search_by_key(&left_id, |(candidate_id, _)| *candidate_id)
                    .is_ok()
                && bounds
                    .binary_search_by_key(&right_id, |(candidate_id, _)| *candidate_id)
                    .is_ok()
            {
                let canonical = if left_id <= right_id {
                    ((left_id, right_id), order)
                } else {
                    ((right_id, left_id), order.reversed())
                };
                orders.push(canonical);
            }
            return;
        }
        (Some(ContractOperand::Value(value_id)), Some(ContractOperand::Constant(constant))) => {
            (value_id, constant, order)
        }
        (Some(ContractOperand::Constant(constant)), Some(ContractOperand::Value(value_id))) => {
            (value_id, constant, order.reversed())
        }
        _ => return,
    };

    let narrowed_bound = if resolved_order == ValueOrder::LESS {
        constant_value
            .checked_sub(1)
            .and_then(|upper| ValueRange::new(i128::MIN, upper))
    } else if resolved_order == ValueOrder::LESS_OR_EQUAL {
        ValueRange::new(i128::MIN, constant_value)
    } else if resolved_order == ValueOrder::LESS.reversed() {
        constant_value
            .checked_add(1)
            .and_then(|lower| ValueRange::new(lower, i128::MAX))
    } else if resolved_order == ValueOrder::LESS_OR_EQUAL.reversed() {
        ValueRange::new(constant_value, i128::MAX)
    } else if resolved_order == ValueOrder::EQUAL {
        ValueRange::new(constant_value, constant_value)
    } else {
        None
    };

    if let Some(bound) = narrowed_bound
        && let Ok(position) =
            bounds.binary_search_by_key(&target_value, |(candidate_id, _)| *candidate_id)
    {
        bounds[position].1 = bounds[position]
            .1
            .and_then(|current| current.intersect(bound));
    }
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
mod tests {
    use super::*;
    use semantic_vocabulary::{BlockId, ContractId, EdgeId, IntegerSign, IntegerType, ScalarType};
    use terminal_codec::ObligationEvidenceSeal;
    use terminal_psi::{
        Block, BoundaryParameterKind, ContractClause, MachineContract, Operation,
        ProofEvidenceEnvelope, RegisterTargetApplicability, TerminalMachine, TerminalMachineResult,
        TerminalModule, Terminator, ValueDeclaration,
    };

    fn unsigned_u64() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
    }

    fn u64_scalar() -> ScalarType {
        ScalarType::Integer(unsigned_u64())
    }

    pub(super) fn sample_terminal_module_with_contract()
    -> (TerminalModule, MachineId, ValueId, ValueId, ValueId) {
        let machine_id = MachineId::new(1).unwrap();
        let index_parameter = ValueId::new(1).unwrap();
        let length_parameter = ValueId::new(2).unwrap();
        let result_value = ValueId::new(3).unwrap();
        let entry_block = BlockId::new(1).unwrap();

        let index_term = ScalarTerm::Value {
            id: index_parameter,
            scalar_type: u64_scalar(),
        };
        let length_term = ScalarTerm::Value {
            id: length_parameter,
            scalar_type: u64_scalar(),
        };
        let bound_100 = ScalarTerm::Integer {
            value: IntegerValue::Unsigned(100),
            scalar_type: unsigned_u64(),
        };
        let result_term = ScalarTerm::Value {
            id: result_value,
            scalar_type: u64_scalar(),
        };

        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.parameters = vec![
            ValueDeclaration {
                id: index_parameter,
                scalar_type: u64_scalar(),
                qualifications: Default::default(),
            },
            ValueDeclaration {
                id: length_parameter,
                scalar_type: u64_scalar(),
                qualifications: Default::default(),
            },
        ];
        contract.parameter_order =
            vec![BoundaryParameterKind::Scalar, BoundaryParameterKind::Scalar];
        contract.result = TerminalMachineResult::Scalar(ValueDeclaration {
            id: result_value,
            scalar_type: u64_scalar(),
            qualifications: Default::default(),
        });
        contract.requires.push(Proposition::LessOrEqual(
            index_term.clone(),
            bound_100.clone(),
        ));
        contract
            .requires
            .push(Proposition::LessThan(index_term, length_term));
        contract.ensures.push(ContractClause {
            obligation: ObligationId::new(1).unwrap(),
            proposition: Proposition::LessOrEqual(result_term, bound_100),
        });

        let machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: machine_id,
            attachment: None,
            ranked_scc: None,
            structural_places: Vec::new(),
            call_formations: Vec::new(),
            block_entry_claims: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: entry_block,
            blocks: vec![Block::plain(
                entry_block,
                Vec::new(),
                Terminator::Return {
                    edge: EdgeId::new(1).unwrap(),
                    value: index_parameter,
                    cleanup_actions: Vec::new(),
                },
            )],
            contract,
        };

        let mut module = TerminalModule::for_entry(machine_id);
        module.machines.push(machine);
        (
            module,
            machine_id,
            index_parameter,
            length_parameter,
            result_value,
        )
    }

    #[test]
    fn fact_transport_positive_ranges_orders_and_seals_pass() {
        let (module, machine_id, index_parameter, length_parameter, _) =
            sample_terminal_module_with_contract();
        let mut ranges = ProvedValueRanges::from_machines(module.machines.iter());
        let seal = sealed_index_order_record(
            machine_id,
            OperationId::new(10).unwrap(),
            ObligationId::new(4).unwrap(),
            [0xAB; 32],
            index_parameter,
            length_parameter,
        );
        ranges.set_sealed_index_orders(vec![seal]);

        let report =
            audit_proved_value_ranges_snapshot(&module, &[machine_id], &ranges, &ranges, &ranges);

        assert!(
            report.is_clean(true),
            "unexpected violations: {:?}",
            report.violations
        );
        assert!(report.denominators_conserved());
        assert_eq!(report.machines_checked, 1);
        assert_eq!(report.entry_ranges_in, 3);
        assert_eq!(report.entry_ranges_preserved, 3);
        assert_eq!(report.parameter_orders_in, 1);
        assert_eq!(report.parameter_orders_preserved, 1);
        assert_eq!(report.sealed_index_orders_in, 1);
        assert_eq!(report.sealed_index_orders_preserved, 1);
    }

    #[test]
    fn fact_transport_mut1_dropped_ranges_and_seals_are_rejected() {
        let (module, machine_id, index_parameter, length_parameter, _) =
            sample_terminal_module_with_contract();
        let mut upstream = ProvedValueRanges::from_machines(module.machines.iter());
        upstream.set_sealed_index_orders(vec![sealed_index_order_record(
            machine_id,
            OperationId::new(10).unwrap(),
            ObligationId::new(4).unwrap(),
            [0x11; 32],
            index_parameter,
            length_parameter,
        )]);

        let dropped = ProvedValueRanges::empty();
        let report = audit_proved_value_ranges_snapshot(
            &module,
            &[machine_id],
            &upstream,
            &upstream,
            &dropped,
        );

        assert!(!report.is_clean(false));
        assert!(report.denominators_conserved());
        assert_eq!(report.entry_ranges_lost, 3);
        assert_eq!(report.parameter_orders_lost, 1);
        assert_eq!(report.sealed_index_orders_lost, 1);
        assert_eq!(report.unexplained_loss_count(), 5);
    }

    #[test]
    fn fact_transport_mut2_tampered_seal_digest_or_operands_are_rejected() {
        let (module, machine_id, index_parameter, length_parameter, _) =
            sample_terminal_module_with_contract();
        let mut upstream = ProvedValueRanges::from_machines(module.machines.iter());
        upstream.set_sealed_index_orders(vec![sealed_index_order_record(
            machine_id,
            OperationId::new(10).unwrap(),
            ObligationId::new(4).unwrap(),
            [0x22; 32],
            index_parameter,
            length_parameter,
        )]);

        let mut tampered = ProvedValueRanges::from_machines(module.machines.iter());
        tampered.set_sealed_index_orders(vec![sealed_index_order_record(
            machine_id,
            OperationId::new(10).unwrap(),
            ObligationId::new(4).unwrap(),
            [0x99; 32],
            length_parameter,
            index_parameter,
        )]);

        let report = audit_proved_value_ranges_snapshot(
            &module,
            &[machine_id],
            &upstream,
            &upstream,
            &tampered,
        );

        assert!(!report.is_clean(false));
        assert!(report.denominators_conserved());
        assert_eq!(report.sealed_index_orders_substituted, 1);
        assert_eq!(report.silent_substitution_count(), 1);
    }

    #[test]
    fn fact_transport_mut4_widened_entry_range_is_rejected() {
        let (module, machine_id, index_parameter, length_parameter, _) =
            sample_terminal_module_with_contract();
        let upstream = ProvedValueRanges::from_machines(module.machines.iter());

        let widened_machine = MachineValueRanges {
            parameters: vec![
                // Widened upper bound from 100 -> 200 (invalid scope widening!).
                (index_parameter, ValueRange::new(0, 200).unwrap()),
                (
                    length_parameter,
                    ValueRange::new(0, i128::from(u64::MAX)).unwrap(),
                ),
            ],
            // Widened return range from [0, 100] -> [0, 500].
            return_range: Some(ValueRange::new(0, 500).unwrap()),
        };
        let widened = ProvedValueRanges::from_entries(vec![(machine_id, widened_machine)]);

        let report = audit_proved_value_ranges_snapshot(
            &module,
            &[machine_id],
            &upstream,
            &upstream,
            &widened,
        );

        assert!(!report.is_clean(false));
        assert!(report.denominators_conserved());
        assert_eq!(report.entry_ranges_widened, 2);
        assert_eq!(report.invalid_scope_widening_count(), 2);
        assert_eq!(report.parameter_orders_lost, 1);
    }

    #[test]
    fn fact_transport_mut4_over_narrowed_entry_and_return_ranges_are_rejected() {
        let (module, machine_id, index_parameter, length_parameter, _) =
            sample_terminal_module_with_contract();
        let upstream = ProvedValueRanges::from_machines(module.machines.iter());

        let over_narrowed_machine = MachineValueRanges {
            parameters: vec![
                // Unproved over-narrowing from [0, 100] -> [42, 42].
                (index_parameter, ValueRange::new(42, 42).unwrap()),
                (
                    length_parameter,
                    ValueRange::new(0, i128::from(u64::MAX)).unwrap(),
                ),
            ],
            // Unproved over-narrowing from [0, 100] -> [0, 0].
            return_range: Some(ValueRange::new(0, 0).unwrap()),
        };
        let over_narrowed =
            ProvedValueRanges::from_entries(vec![(machine_id, over_narrowed_machine)]);

        let report = audit_proved_value_ranges_snapshot(
            &module,
            &[machine_id],
            &upstream,
            &upstream,
            &over_narrowed,
        );

        assert!(!report.is_clean(false));
        assert!(report.denominators_conserved());
        assert_eq!(report.entry_ranges_substituted, 2);
        assert_eq!(report.silent_substitution_count(), 2);
        assert_eq!(report.parameter_orders_lost, 1);
    }

    #[test]
    fn fact_transport_mut4_order_strengthening_empty_and_fabricated_orders_are_rejected() {
        // 1. Strengthening LESS_OR_EQUAL -> EQUAL and LESS_OR_EQUAL -> EMPTY(0).
        let (mut module, machine_id, index_parameter, length_parameter, _) =
            sample_terminal_module_with_contract();
        let index_term = ScalarTerm::Value {
            id: index_parameter,
            scalar_type: u64_scalar(),
        };
        let length_term = ScalarTerm::Value {
            id: length_parameter,
            scalar_type: u64_scalar(),
        };
        // Replace `index < length` with weaker `index <= length`.
        module.machines[0].contract.requires[1] =
            Proposition::LessOrEqual(index_term.clone(), length_term.clone());
        let upstream = ProvedValueRanges::from_machines(module.machines.iter());

        // Build downstream with strengthened `index == length`.
        let mut strengthened_module = module.clone();
        strengthened_module.machines[0].contract.requires[1] =
            Proposition::Equal(index_term.clone(), length_term.clone());
        let strengthened = ProvedValueRanges::from_machines(strengthened_module.machines.iter());
        let strengthened_report = audit_proved_value_ranges_snapshot(
            &module,
            &[machine_id],
            &upstream,
            &upstream,
            &strengthened,
        );
        assert!(!strengthened_report.is_clean(false));
        assert!(strengthened_report.denominators_conserved());
        assert_eq!(strengthened_report.parameter_orders_substituted, 1);
        assert_eq!(strengthened_report.silent_substitution_count(), 1);

        // Build downstream with contradictory empty bitmask ValueOrder(0) via `index < length && index == length`.
        let mut contradictory_module = module.clone();
        contradictory_module.machines[0]
            .contract
            .requires
            .push(Proposition::LessThan(
                index_term.clone(),
                length_term.clone(),
            ));
        contradictory_module.machines[0]
            .contract
            .requires
            .push(Proposition::Equal(index_term.clone(), length_term.clone()));
        let contradictory = ProvedValueRanges::from_machines(contradictory_module.machines.iter());
        assert_eq!(
            contradictory.parameter_order(machine_id, index_parameter, length_parameter),
            Some(ValueOrder::LESS.intersect(ValueOrder::EQUAL))
        );
        let empty_order_report = audit_proved_value_ranges_snapshot(
            &module,
            &[machine_id],
            &upstream,
            &upstream,
            &contradictory,
        );
        assert!(!empty_order_report.is_clean(false));
        assert!(empty_order_report.denominators_conserved());
        assert_eq!(empty_order_report.parameter_orders_substituted, 1);
        assert_eq!(empty_order_report.silent_substitution_count(), 1);

        // 2. Unconstrained parameter pair with fabricated downstream parameter_order.
        let mut unconstrained_module = module.clone();
        unconstrained_module.machines[0]
            .contract
            .requires
            .truncate(1);
        let clean_unconstrained =
            ProvedValueRanges::from_machines(unconstrained_module.machines.iter());
        let fabricated_order_report = audit_proved_value_ranges_snapshot(
            &unconstrained_module,
            &[machine_id],
            &clean_unconstrained,
            &clean_unconstrained,
            &upstream,
        );
        assert!(!fabricated_order_report.is_clean(false));
        assert!(fabricated_order_report.denominators_conserved());
        assert_eq!(fabricated_order_report.parameter_orders_in, 1);
        assert_eq!(fabricated_order_report.parameter_orders_substituted, 1);
        assert_eq!(fabricated_order_report.silent_substitution_count(), 1);
    }

    fn read_word(
        value: u64,
        kind: LegalizedScalarInstructionKind,
    ) -> legalized_operations::LegalizedScalarInstruction {
        use legalized_operations::{LegalizedScalarInstruction, LegalizedValueDefinition};
        use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
        use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType};
        LegalizedScalarInstruction {
            operation: OperationId::new(value).unwrap(),
            result: Some(LegalizedValueDefinition {
                value: ValueId::new(value).unwrap(),
                scalar_type: ClosedScalarType::Integer(
                    ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                ),
                definition_site: ValueDefinitionSite::Node {
                    block: BlockId::new(1).unwrap(),
                    node: (value - 1) as u32,
                },
            }),
            kind,
            work: vec![],
            effect: EffectLink {
                input: value,
                output: value + 1,
            },
            ownership: vec![],
        }
    }

    #[test]
    fn repeated_field_reads_stop_at_writes_and_do_not_cross_fields() {
        use semantic_vocabulary::PlaceId;
        let machine = MachineId::new(1).unwrap();
        let field = |value, identity| {
            read_word(
                value,
                LegalizedScalarInstructionKind::PrimitiveScalarRead {
                    source: PlaceId::new(1).unwrap(),
                    path: vec![StructuralPathSegment::Field(
                        terminal_psi::TerminalIdentityIndex(identity),
                    )],
                    storage_scalar: u64_scalar(),
                    indices: vec![],
                },
            )
        };
        let collect = |rows: &[_]| {
            let mut forwarded = Vec::new();
            collect_field_reads(machine, rows, &mut forwarded);
            forwarded
        };
        assert_eq!(
            collect(&[field(1, 0), field(2, 1), field(3, 0)]),
            vec![(machine, ValueId::new(3).unwrap(), ValueId::new(1).unwrap())]
        );
        assert!(collect(&[field(1, 0), field(2, 1)]).is_empty());
        let mut barrier = field(2, 1);
        barrier
            .ownership
            .push(operation_evidence::provenance::OwnershipEvent::Cleanup(
                vec![],
            ));
        assert!(collect(&[field(1, 0), barrier, field(3, 0)]).is_empty());
        let write = read_word(
            2,
            LegalizedScalarInstructionKind::ByteSequenceWrite {
                destination: terminal_psi::StructuralArgument::whole(
                    PlaceId::new(2).unwrap(),
                    terminal_psi::StructuralAccess::MutableBorrow,
                ),
                indices: vec![],
                index: ValueId::new(4).unwrap(),
                value: ValueId::new(5).unwrap(),
                length: ValueId::new(6).unwrap(),
                obligation: ObligationId::new(1).unwrap(),
                accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
            },
        );
        assert!(collect(&[field(1, 0), write, field(3, 0)]).is_empty());
        let mut different = field(2, 0);
        if let LegalizedScalarInstructionKind::PrimitiveScalarRead { source, .. } =
            &mut different.kind
        {
            *source = PlaceId::new(2).unwrap();
        }
        assert!(collect(&[field(1, 0), different]).is_empty());
    }

    #[test]
    fn byte_length_reuse_requires_the_whole_descriptor_and_exact_width() {
        use operation_evidence::provenance::OwnershipEvent;
        use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType, PlaceId};
        let length = |place, value| {
            read_word(
                value,
                LegalizedScalarInstructionKind::ByteSequenceLength {
                    source: terminal_psi::StructuralArgument::whole(
                        PlaceId::new(place).unwrap(),
                        terminal_psi::StructuralAccess::SharedBorrow,
                    ),
                    indices: vec![],
                    length_byte_offset: 8,
                },
            )
        };
        let machine = MachineId::new(1).unwrap();
        let original = whole_byte_length(&length(1, 1)).unwrap();
        let position = ValueId::new(5).unwrap();
        let token = ExactOperationTokenRecord {
            machine,
            operator: ExactArithmeticKind::Subtract,
            obligation: ObligationId::new(2).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([7; 32]),
            left_value: ValueId::new(2),
            right_value: Some(position),
        };
        let check = |read, cursor| {
            let mut inputs = OperandDefinitions::default();
            record_parameter_lengths(
                machine,
                &[original],
                whole_byte_length(&read).into_iter(),
                &mut inputs.forwarded,
            );
            let selected = ExactOperationTokenRecord {
                left_value: Some(original.1),
                right_value: Some(cursor),
                ..token
            };
            audit_tokens_with_provenance(&[token], &[selected], &[], &inputs, true)
        };
        let valid = check(length(1, 2), position);
        assert!(valid.is_clean(true));
        assert_eq!(valid.exact_tokens_equivalent_inputs, 1);
        for invalid in [
            check(length(2, 2), position),
            check(length(1, 2), ValueId::new(6).unwrap()),
        ] {
            assert!(!invalid.is_clean(true));
            assert_eq!(invalid.silent_substitution_count(), 1);
        }
        let mut projected = length(1, 2);
        if let LegalizedScalarInstructionKind::ByteSequenceLength { source, .. } =
            &mut projected.kind
        {
            source.path.push(StructuralPathSegment::FixedIndex(0));
        }
        assert_eq!(whole_byte_length(&projected), None);
        let mut changed = length(1, 3);
        changed.ownership.push(OwnershipEvent::Cleanup(vec![]));
        assert_eq!(whole_byte_length(&changed), None);
        let mut narrow = length(1, 4);
        narrow.result.as_mut().unwrap().scalar_type =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        assert_eq!(whole_byte_length(&narrow), None);
    }

    #[test]
    fn a_forwarded_cursor_must_use_the_same_argument_and_increment() {
        let machine = MachineId::new(1).unwrap();
        let value = |index| ValueId::new(index).unwrap();
        let incoming = value(1);
        let cursor = value(2);
        let increment = value(3);
        let original = ExactOperationTokenRecord {
            machine,
            operator: ExactArithmeticKind::Add,
            obligation: ObligationId::new(1).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([11; 32]),
            left_value: Some(cursor),
            right_value: Some(increment),
        };
        let check = |argument, literal, forwarded| {
            let selected = SelectedExactTokenRecord {
                record: ExactOperationTokenRecord {
                    left_value: Some(argument),
                    right_value: None,
                    ..original
                },
                literals: [None, Some(literal)],
            };
            reconcile_selected_tokens_with_provenance(
                &[original],
                &[proof_key(&original)],
                &OperandDefinitions {
                    forwarded,
                    ..Default::default()
                },
                &[],
                &[(machine, increment, 1)],
                vec![selected],
                true,
            )
        };
        let edge = (machine, cursor, incoming);
        let accepted = check(incoming, 1, vec![edge]);
        assert!(accepted.is_clean(true));
        assert_eq!(accepted.translated_count(), 1);
        for invalid in [
            check(incoming, 2, vec![edge]),
            check(cursor, 2, Vec::new()),
            check(value(4), 1, vec![edge]),
            check(incoming, 1, Vec::new()),
            check(incoming, 1, vec![(machine, incoming, cursor)]),
        ] {
            assert!(!invalid.is_clean(true));
            assert_eq!(invalid.silent_substitution_count(), 1);
            assert!(invalid.denominators_conserved());
        }
    }

    #[test]
    fn initial_field_snapshot_cannot_justify_a_later_load_or_a_different_field() {
        let machine = MachineId::new(1).unwrap();
        let value = |index| ValueId::new(index).unwrap();
        let initializer = value(1);
        let snapshot = value(2);
        let after_write = value(3);
        let sibling = value(4);
        let inputs = OperandDefinitions {
            forwarded: vec![(machine, snapshot, initializer)],
            ..Default::default()
        };
        let token = |left| ExactOperationTokenRecord {
            machine,
            operator: ExactArithmeticKind::Add,
            obligation: ObligationId::new(1).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([7; 32]),
            left_value: Some(left),
            right_value: Some(value(5)),
        };
        let compare = |expected, selected| {
            audit_tokens_with_provenance(&[token(expected)], &[token(selected)], &[], &inputs, true)
        };
        let captured = compare(snapshot, initializer);
        assert!(captured.is_clean(true));
        assert_eq!(captured.translated_count(), 1);
        for (read, replacement) in [
            (after_write, initializer),
            (after_write, snapshot),
            (snapshot, sibling),
            (initializer, snapshot),
        ] {
            assert_eq!(compare(read, replacement).silent_substitution_count(), 1);
        }
    }

    #[test]
    fn a_shifted_sum_requires_the_original_factor_and_multiplicand() {
        use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType};
        let value = |n| ValueId::new(n).unwrap();
        let machine = MachineId::new(1).unwrap();
        let op = OperationId::new(2).unwrap();
        let product = ExactDefinition {
            operation: op,
            value: value(5),
            scalar_type: ClosedScalarType::Integer(
                ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            ),
            token: ExactOperationTokenRecord {
                machine,
                operator: ExactArithmeticKind::Multiply,
                obligation: ObligationId::new(2).unwrap(),
                accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
                left_value: Some(value(1)),
                right_value: Some(value(4)),
            },
        };
        let check = |factor, input, shift, operation| {
            let provenance = selected_instructions::SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![operation],
                    values: vec![product.value],
                    ..Default::default()
                },
            );
            shifted_product(
                &[product],
                &[(machine, value(4), factor)],
                machine,
                &provenance,
                u64_scalar(),
                input,
                shift,
            )
        };
        assert_eq!(check(3, value(1), 1, op), Some(value(5)));
        assert_eq!(check(5, value(1), 2, op), Some(value(5)));
        assert_eq!(check(3, value(1), 2, op), None);
        assert_eq!(check(3, value(1), 64, op), None);
        assert_eq!(check(3, value(2), 1, op), None);
        assert_eq!(check(3, value(1), 1, OperationId::new(3).unwrap()), None);
    }

    #[test]
    fn an_exact_temporary_needs_one_matching_typed_producer_and_two_known_inputs() {
        use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType};
        let machine = MachineId::new(1).unwrap();
        let obligation = ObligationId::new(1).unwrap();
        let accepted_fact = AcceptedObligationFactIdentity::from_bytes([3; 32]);
        let token = ExactOperationTokenRecord {
            machine,
            operator: ExactArithmeticKind::Add,
            obligation,
            accepted_fact,
            left_value: ValueId::new(1),
            right_value: ValueId::new(2),
        };
        let definition = ExactDefinition {
            operation: OperationId::new(1).unwrap(),
            value: ValueId::new(3).unwrap(),
            scalar_type: ClosedScalarType::Integer(
                ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            ),
            token,
        };
        let add = SelectedInstructionKind::ExactAddI64 {
            obligation,
            accepted_fact,
        };
        let recover =
            |rows: &[&ExactDefinition], kind, ty| temporary_exact_result(rows, machine, kind, ty);
        assert_eq!(
            recover(&[&definition], add, u64_scalar()),
            Some(definition.value)
        );
        assert_eq!(recover(&[], add, u64_scalar()), None);
        assert_eq!(
            recover(&[&definition, &definition], add, u64_scalar()),
            None
        );
        assert_eq!(recover(&[&definition], add, ScalarType::Boolean), None);
        for kind in [
            SelectedInstructionKind::ExactSubtractI64 {
                obligation,
                accepted_fact,
            },
            SelectedInstructionKind::ExactAddI64 {
                obligation: ObligationId::new(2).unwrap(),
                accepted_fact,
            },
            SelectedInstructionKind::ExactAddI64 {
                obligation,
                accepted_fact: AcceptedObligationFactIdentity::from_bytes([4; 32]),
            },
        ] {
            assert_eq!(recover(&[&definition], kind, u64_scalar()), None);
        }
        // A matching opcode and proof with no producer for a scratch
        // register cannot establish what value was read.
        for (left_value, right_value) in [
            (token.left_value, None),
            (None, token.right_value),
            (None, None),
        ] {
            let selected = SelectedExactTokenRecord {
                record: ExactOperationTokenRecord {
                    left_value,
                    right_value,
                    ..token
                },
                literals: [None, None],
            };
            let report = reconcile_selected_exact_tokens(&[token], &[], &[], vec![selected], true);
            assert_eq!(report.silent_substitution_count(), 1, "{report:?}");
            assert!(report.denominators_conserved());
        }
    }

    #[test]
    fn sharing_a_result_requires_the_same_typed_expression_and_two_proof_identities() {
        use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType};
        let ty = |bits| {
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, bits).unwrap())
        };
        let value = |raw| ValueId::new(raw).unwrap();
        let token = |raw, marker| ExactOperationTokenRecord {
            machine: MachineId::new(1).unwrap(),
            operator: ExactArithmeticKind::Add,
            obligation: ObligationId::new(raw).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([marker; 32]),
            left_value: Some(value(1)),
            right_value: Some(value(2)),
        };
        let first = ExactDefinition {
            operation: OperationId::new(1).unwrap(),
            value: value(3),
            scalar_type: ty(64),
            token: token(1, 1),
        };
        let second = ExactDefinition {
            operation: OperationId::new(2).unwrap(),
            value: value(4),
            scalar_type: ty(64),
            token: token(2, 2),
        };
        let original = ExactOperationTokenRecord {
            right_value: Some(second.value),
            ..token(3, 3)
        };
        let selected = ExactOperationTokenRecord {
            right_value: Some(first.value),
            ..original
        };
        let verify = |other| {
            audit_tokens_with_provenance(
                &[original],
                &[selected],
                &[],
                &OperandDefinitions {
                    arithmetic: vec![first, other],
                    ..Default::default()
                },
                true,
            )
        };
        let translated = verify(second);
        assert!(translated.is_clean(true));
        assert_eq!(translated.translated_count(), 1);
        assert_eq!(translated.preserved_count(), 0);
        for forged in [
            ExactDefinition {
                scalar_type: ty(32),
                ..second
            },
            ExactDefinition {
                token: first.token,
                ..second
            },
            ExactDefinition {
                token: ExactOperationTokenRecord {
                    operator: ExactArithmeticKind::Subtract,
                    ..second.token
                },
                ..second
            },
            ExactDefinition {
                token: ExactOperationTokenRecord {
                    right_value: Some(value(6)),
                    ..second.token
                },
                ..second
            },
        ] {
            assert_eq!(verify(forged).silent_substitution_count(), 1);
        }
    }

    #[test]
    fn division_and_remainder_require_unambiguous_constant_operands() {
        let machine = MachineId::new(1).unwrap();
        let other_machine = MachineId::new(2).unwrap();
        let dividend = ValueId::new(1).unwrap();
        let divisor = ValueId::new(2).unwrap();
        for operator in [ExactArithmeticKind::Divide, ExactArithmeticKind::Remainder] {
            let original = ExactOperationTokenRecord {
                machine,
                operator,
                obligation: ObligationId::new(7).unwrap(),
                accepted_fact: AcceptedObligationFactIdentity::from_bytes([37; 32]),
                left_value: Some(dividend),
                right_value: Some(divisor),
            };
            let audit = |constants: &[(MachineId, ValueId, i128)], literal| {
                let selected = SelectedExactTokenRecord {
                    record: ExactOperationTokenRecord {
                        right_value: None,
                        ..original
                    },
                    literals: [None, Some(literal)],
                };
                let report = reconcile_selected_exact_tokens(
                    &[original],
                    &[],
                    constants,
                    vec![selected],
                    true,
                );
                assert!(report.denominators_conserved());
                report
            };
            let valid = [
                (machine, dividend, 0),
                (machine, divisor, 1),
                (other_machine, divisor, 0),
            ];
            assert!(audit(&valid, 1).is_clean(true));
            // Neither another operand nor another machine can justify a zero divisor.
            assert!(!audit(&valid, 0).is_clean(true));
            assert!(!audit(&valid[2..], 0).is_clean(true));
            // Identical triples are deduplicated during collection. A remaining
            // collision means two distinct constants name the same source value.
            let conflicting = [(machine, divisor, 0), (machine, divisor, 1)];
            for literal in [0, 1] {
                let report = audit(&conflicting, literal);
                assert!(
                    !report.is_clean(true),
                    "{operator:?} accepted ambiguous {literal}"
                );
                assert_eq!(report.exact_tokens_substituted, 1);
            }
        }
    }

    #[test]
    fn division_rejects_every_single_bit_change_to_selected_or_retained_facts() {
        let original = ExactOperationTokenRecord {
            machine: MachineId::new(7).unwrap(),
            operator: ExactArithmeticKind::Divide,
            obligation: ObligationId::new(3).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([0xA5; 32]),
            left_value: Some(ValueId::new(1).unwrap()),
            right_value: Some(ValueId::new(2).unwrap()),
        };
        let audit = |selected: Option<AcceptedObligationFactIdentity>, retained| {
            let selected = selected.map(|accepted_fact| {
                let instruction = SelectedInstructionKind::ExactDivideU64 {
                    obligation: original.obligation,
                    accepted_fact,
                };
                let (operator, obligation, accepted_fact, _, _) =
                    extract_selected_exact_instruction(instruction).unwrap();
                SelectedExactTokenRecord {
                    record: ExactOperationTokenRecord {
                        operator,
                        obligation,
                        accepted_fact,
                        ..original
                    },
                    literals: [None; 2],
                }
            });
            let report = reconcile_selected_tokens_with_provenance(
                &[original],
                &[(original.machine, original.obligation, retained)],
                &OperandDefinitions::default(),
                &[],
                &[],
                selected.into_iter().collect(),
                true,
            );
            assert!(report.denominators_conserved());
            report
        };

        let digest = original.accepted_fact.bytes();
        let selected = audit(Some(original.accepted_fact), digest);
        assert!(selected.is_clean(true));
        assert_eq!(selected.exact_tokens_retained, 1);
        let removed = audit(None, digest);
        assert!(removed.is_clean(true));
        assert_eq!(removed.exact_tokens_as_provenance, 1);

        for bit in 0..256 {
            let mut changed = digest;
            changed[bit / 8] ^= 1 << (bit % 8);
            // A valid retained site must not excuse a corrupted selected token.
            let forged = audit(
                Some(AcceptedObligationFactIdentity::from_bytes(changed)),
                digest,
            );
            assert!(!forged.is_clean(true), "selected bit {bit}");
            assert_eq!(forged.exact_tokens_substituted, 1);
            // When the operation disappears the site is the only evidence left.
            let missing = audit(None, changed);
            assert!(!missing.is_clean(true), "retained bit {bit}");
            assert_eq!(missing.exact_tokens_absent, 1);
            assert_eq!(missing.exact_tokens_as_provenance, 0);
        }
    }

    #[test]
    fn exact_word_operations_preserve_signedness_when_recovering_results() {
        use SelectedInstructionKind::*;
        use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType};
        let machine = MachineId::new(1).unwrap();
        let obligation = ObligationId::new(2).unwrap();
        let accepted_fact = AcceptedObligationFactIdentity::from_bytes([17; 32]);
        for (operator, signed, unsigned) in [
            (
                ExactArithmeticKind::Divide,
                ExactDivideI64 {
                    obligation,
                    accepted_fact,
                },
                ExactDivideU64 {
                    obligation,
                    accepted_fact,
                },
            ),
            (
                ExactArithmeticKind::Remainder,
                ExactRemainderI64 {
                    obligation,
                    accepted_fact,
                },
                ExactRemainderU64 {
                    obligation,
                    accepted_fact,
                },
            ),
            (
                ExactArithmeticKind::ShiftRight,
                ExactShiftRightI64 {
                    obligation,
                    accepted_fact,
                },
                ExactShiftRightU64 {
                    obligation,
                    accepted_fact,
                },
            ),
        ] {
            let check = |integer, kind, expected: bool| {
                let definition = ExactDefinition {
                    operation: OperationId::new(1).unwrap(),
                    value: ValueId::new(3).unwrap(),
                    scalar_type: ClosedScalarType::Integer(integer),
                    token: ExactOperationTokenRecord {
                        machine,
                        operator,
                        obligation,
                        accepted_fact,
                        left_value: ValueId::new(1),
                        right_value: ValueId::new(2),
                    },
                };
                let recovered = temporary_exact_result(
                    &[&definition],
                    machine,
                    kind,
                    definition.scalar_type.as_checking(),
                );
                assert_eq!(
                    recovered,
                    expected.then_some(definition.value),
                    "{integer:?} {kind:?}"
                );
                let mut report = FactTransportAuditReport::default();
                let key = proof_key(&definition.token);
                let verdict = audit_selected_word(&[&definition], key, operator, kind, &mut report);
                assert_eq!(verdict.is_ok(), expected);
                assert_eq!(report.is_clean(false), expected);
                assert_eq!(report.is_clean(true), expected);
                assert_eq!(report.exact_tokens_substituted, usize::from(!expected));
                assert!(report.denominators_conserved());
            };
            for width in 1..=64 {
                let signed_type = ClosedIntegerType::new(IntegerSign::Signed, width).unwrap();
                let unsigned_type = ClosedIntegerType::new(IntegerSign::Unsigned, width).unwrap();
                check(signed_type, signed, true);
                check(signed_type, unsigned, false);
                check(unsigned_type, unsigned, true);
                // Every zero-extended input must have the same interpretation
                // in the signed word, including the largest possible value.
                let maximum = (1_u128 << width) - 1;
                check(unsigned_type, signed, i64::try_from(maximum).is_ok());
            }
            for invalid in [
                ClosedIntegerType::address(64).unwrap(),
                ClosedIntegerType::new(IntegerSign::Signed, 65).unwrap(),
                ClosedIntegerType::new(IntegerSign::Unsigned, 128).unwrap(),
            ] {
                check(invalid, signed, false);
                check(invalid, unsigned, false);
            }
        }
    }

    #[test]
    fn exact_provenance_never_justifies_a_wrong_consumer_or_two_occurrences() {
        let original = ExactOperationTokenRecord {
            machine: MachineId::new(7).unwrap(),
            operator: ExactArithmeticKind::Subtract,
            obligation: ObligationId::new(3).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([9; 32]),
            left_value: Some(ValueId::new(1).unwrap()),
            right_value: Some(ValueId::new(2).unwrap()),
        };
        let proof = proof_key(&original);
        let report = audit_tokens_with_provenance(
            &[original],
            &[],
            &[proof],
            &OperandDefinitions::default(),
            true,
        );
        assert!(report.is_clean(true));
        assert_eq!(report.exact_tokens_as_provenance, 1);
        assert_eq!(report.preserved_count(), 0);
        assert_eq!(report.discharged_count(), 0);
        assert_eq!(report.provenance_count(), 1);

        let forged = (proof.0, proof.1, [8; 32]);
        assert!(
            !audit_tokens_with_provenance(
                &[original],
                &[],
                &[forged],
                &OperandDefinitions::default(),
                true
            )
            .is_clean(true)
        );
        assert!(
            !audit_tokens_with_provenance(
                &[original, original],
                &[original],
                &[proof],
                &OperandDefinitions::default(),
                true
            )
            .is_clean(true)
        );
        let swapped = ExactOperationTokenRecord {
            left_value: original.right_value,
            right_value: original.left_value,
            ..original
        };
        let report = audit_tokens_with_provenance(
            &[original],
            &[swapped],
            &[proof],
            &OperandDefinitions::default(),
            true,
        );
        assert!(!report.is_clean(true));
        assert_eq!(report.silent_substitution_count(), 1);
    }

    #[test]
    fn fact_transport_exact_tokens_detect_substitution_commutation_and_strict_loss() {
        let machine_id = MachineId::new(1).unwrap();
        let left_value = ValueId::new(1).unwrap();
        let right_value = ValueId::new(2).unwrap();
        let add_token = ExactOperationTokenRecord {
            machine: machine_id,
            operator: ExactArithmeticKind::Add,
            obligation: ObligationId::new(1).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([0xAA; 32]),
            left_value: Some(left_value),
            right_value: Some(right_value),
        };
        let subtract_token = ExactOperationTokenRecord {
            machine: machine_id,
            operator: ExactArithmeticKind::Subtract,
            obligation: ObligationId::new(2).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([0xBB; 32]),
            left_value: Some(left_value),
            right_value: Some(right_value),
        };

        // 1. Commuted Add is valid translation; missing Subtract is unresolved in default mode,
        //    and fails with UnexplainedLoss in strict mode.
        let commuted_add = ExactOperationTokenRecord {
            left_value: Some(right_value),
            right_value: Some(left_value),
            ..add_token
        };
        let default_report =
            audit_exact_token_records(&[add_token, subtract_token], &[commuted_add], false);
        assert!(default_report.is_clean(false));
        assert!(default_report.denominators_conserved());
        assert_eq!(default_report.exact_tokens_in, 2);
        assert_eq!(default_report.exact_tokens_retained, 1);
        assert_eq!(default_report.exact_tokens_commuted, 1);
        assert_eq!(default_report.exact_tokens_absent, 1);
        assert_eq!(default_report.unresolved_count(), 1);

        let strict_report =
            audit_exact_token_records(&[add_token, subtract_token], &[commuted_add], true);
        assert!(!strict_report.is_clean(true));
        assert!(strict_report.denominators_conserved());
        assert_eq!(strict_report.unexplained_loss_count(), 1);

        // 2. Swapped non-commutative Subtract operands MUST be rejected as SilentSubstitution.
        let swapped_subtract = ExactOperationTokenRecord {
            left_value: Some(right_value),
            right_value: Some(left_value),
            ..subtract_token
        };
        let swapped_report =
            audit_exact_token_records(&[subtract_token], &[swapped_subtract], false);
        assert!(!swapped_report.is_clean(false));
        assert!(swapped_report.denominators_conserved());
        assert_eq!(swapped_report.silent_substitution_count(), 1);

        // 3. Operator substitution (Subtract -> Add reusing same digest) MUST be rejected.
        let wrong_operator = ExactOperationTokenRecord {
            operator: ExactArithmeticKind::Add,
            ..subtract_token
        };
        let wrong_operator_report =
            audit_exact_token_records(&[subtract_token], &[wrong_operator], false);
        assert!(!wrong_operator_report.is_clean(false));
        assert!(wrong_operator_report.denominators_conserved());
        assert_eq!(wrong_operator_report.silent_substitution_count(), 1);

        // 4. Forged digest MUST be rejected.
        let forged = ExactOperationTokenRecord {
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([0xFF; 32]),
            ..subtract_token
        };
        let forged_report = audit_exact_token_records(&[subtract_token], &[forged], false);
        assert!(!forged_report.is_clean(false));
        assert!(forged_report.denominators_conserved());
        assert_eq!(forged_report.silent_substitution_count(), 1);
    }

    #[test]
    fn fact_transport_mut2_exact_token_operand_substitutions_and_upstream_zero_rejected() {
        let machine_id = MachineId::new(1).unwrap();
        let left_value = ValueId::new(1).unwrap();
        let right_value = ValueId::new(2).unwrap();
        let foreign_left = ValueId::new(99).unwrap();
        let foreign_right = ValueId::new(100).unwrap();

        let make_token = |operator, left, right, byte| ExactOperationTokenRecord {
            machine: machine_id,
            operator,
            obligation: ObligationId::new(7).unwrap(),
            accepted_fact: AcceptedObligationFactIdentity::from_bytes([byte; 32]),
            left_value: left,
            right_value: right,
        };

        // 1. Arbitrary operand substitutions on Subtract: (v1, v2) -> (v99, v100), (v1, v1), (v1, v99).
        let subtract_base = make_token(
            ExactArithmeticKind::Subtract,
            Some(left_value),
            Some(right_value),
            0x31,
        );
        for (bad_left, bad_right) in [
            (Some(foreign_left), Some(foreign_right)),
            (Some(left_value), Some(left_value)),
            (Some(left_value), Some(foreign_left)),
        ] {
            let mutated = ExactOperationTokenRecord {
                left_value: bad_left,
                right_value: bad_right,
                ..subtract_base
            };
            let report = audit_exact_token_records(&[subtract_base], &[mutated], false);
            assert!(!report.is_clean(false));
            assert!(report.denominators_conserved());
            assert_eq!(report.silent_substitution_count(), 1);
        }

        // 2. Arbitrary operand substitution on Add rejected, while commutation passes.
        let add_base = make_token(
            ExactArithmeticKind::Add,
            Some(left_value),
            Some(right_value),
            0x32,
        );
        let add_forged_operands = ExactOperationTokenRecord {
            left_value: Some(foreign_left),
            right_value: Some(foreign_right),
            ..add_base
        };
        let add_bad_report = audit_exact_token_records(&[add_base], &[add_forged_operands], false);
        assert!(!add_bad_report.is_clean(false));
        assert!(add_bad_report.denominators_conserved());
        assert_eq!(add_bad_report.silent_substitution_count(), 1);

        // 3. Immediate operand substitution (Some(v1), None) -> (Some(v99), None) rejected.
        let immediate_base = make_token(ExactArithmeticKind::Add, Some(left_value), None, 0x33);
        let immediate_bad = ExactOperationTokenRecord {
            left_value: Some(foreign_left),
            right_value: None,
            ..immediate_base
        };
        let immediate_report =
            audit_exact_token_records(&[immediate_base], &[immediate_bad], false);
        assert!(!immediate_report.is_clean(false));
        assert!(immediate_report.denominators_conserved());
        assert_eq!(immediate_report.silent_substitution_count(), 1);

        // 4. Folded immediate Subtract (v1, v2) -> (v2, None) rejected; folded Add (v1, v2) -> (v2, None) commuted.
        let folded_subtract_bad = ExactOperationTokenRecord {
            left_value: Some(right_value),
            right_value: None,
            ..subtract_base
        };
        let folded_sub_report =
            audit_exact_token_records(&[subtract_base], &[folded_subtract_bad], false);
        assert!(!folded_sub_report.is_clean(false));
        assert!(folded_sub_report.denominators_conserved());
        assert_eq!(folded_sub_report.silent_substitution_count(), 1);

        let folded_add_commuted = ExactOperationTokenRecord {
            left_value: Some(right_value),
            right_value: None,
            ..add_base
        };
        let folded_add_report =
            audit_exact_token_records(&[add_base], &[folded_add_commuted], true);
        assert!(folded_add_report.is_clean(true));
        assert!(folded_add_report.denominators_conserved());
        assert_eq!(folded_add_report.exact_tokens_commuted, 1);

        // 5. All non-commutative operators (Divide, Remainder, ShiftLeft, ShiftRight) reject swaps.
        for operator in [
            ExactArithmeticKind::Divide,
            ExactArithmeticKind::Remainder,
            ExactArithmeticKind::ShiftLeft,
            ExactArithmeticKind::ShiftRight,
        ] {
            let base = make_token(operator, Some(left_value), Some(right_value), 0x34);
            let swapped = ExactOperationTokenRecord {
                left_value: Some(right_value),
                right_value: Some(left_value),
                ..base
            };
            let report = audit_exact_token_records(&[base], &[swapped], false);
            assert!(!report.is_clean(false), "{operator:?} swap must fail");
            assert!(report.denominators_conserved());
            assert_eq!(report.silent_substitution_count(), 1);
        }

        // 6. Upstream zero_identity digest MUST be rejected as SilentSubstitution.
        let upstream_zero = make_token(
            ExactArithmeticKind::Add,
            Some(left_value),
            Some(right_value),
            0x00,
        );
        let upstream_zero_report = audit_exact_token_records(&[upstream_zero], &[], false);
        assert!(!upstream_zero_report.is_clean(false));
        assert!(upstream_zero_report.denominators_conserved());
        assert_eq!(upstream_zero_report.silent_substitution_count(), 1);
        assert_eq!(upstream_zero_report.exact_tokens_substituted, 1);
    }

    #[test]
    fn fact_transport_mut2_coexisting_forged_and_duplicate_sealed_index_orders_rejected() {
        let (module, machine_id, index_parameter, length_parameter, _) =
            sample_terminal_module_with_contract();
        let valid_seal = sealed_index_order_record(
            machine_id,
            OperationId::new(10).unwrap(),
            ObligationId::new(4).unwrap(),
            [0x44; 32],
            index_parameter,
            length_parameter,
        );
        let forged_same_site = sealed_index_order_record(
            machine_id,
            OperationId::new(10).unwrap(),
            ObligationId::new(4).unwrap(),
            [0x99; 32],
            length_parameter,
            index_parameter,
        );

        let mut upstream = ProvedValueRanges::from_machines(module.machines.iter());
        upstream.set_sealed_index_orders(vec![valid_seal]);

        // 1. Coexisting forged seal at the exact same (machine, op, obligation) site: [S1] vs [S1, S_forged].
        let mut coexisting = ProvedValueRanges::from_machines(module.machines.iter());
        coexisting.set_sealed_index_orders(vec![valid_seal, forged_same_site]);
        let coexisting_report = audit_proved_value_ranges_snapshot(
            &module,
            &[machine_id],
            &upstream,
            &upstream,
            &coexisting,
        );
        assert!(!coexisting_report.is_clean(false));
        assert!(coexisting_report.denominators_conserved());
        assert_eq!(coexisting_report.sealed_index_orders_in, 2);
        assert_eq!(coexisting_report.sealed_index_orders_preserved, 1);
        assert_eq!(coexisting_report.sealed_index_orders_substituted, 1);
        assert_eq!(coexisting_report.silent_substitution_count(), 1);

        // 2. Duplicate seal: [S1] vs [S1, S1].
        let mut duplicated = ProvedValueRanges::from_machines(module.machines.iter());
        duplicated.set_sealed_index_orders(vec![valid_seal, valid_seal]);
        let duplicate_report = audit_proved_value_ranges_snapshot(
            &module,
            &[machine_id],
            &upstream,
            &upstream,
            &duplicated,
        );
        assert!(!duplicate_report.is_clean(false));
        assert!(duplicate_report.denominators_conserved());
        assert_eq!(duplicate_report.sealed_index_orders_in, 2);
        assert_eq!(duplicate_report.sealed_index_orders_preserved, 1);
        assert_eq!(duplicate_report.sealed_index_orders_substituted, 1);
        assert_eq!(duplicate_report.silent_substitution_count(), 1);
    }

    #[test]
    fn fact_transport_stage00_to_stage02_dropped_psioevd_seal_is_rejected() {
        let (mut module, machine_id, index_parameter, length_parameter, _) =
            sample_terminal_module_with_contract();
        let operation_id = OperationId::new(10).unwrap();
        let obligation_id = ObligationId::new(4).unwrap();
        // Attach a ByteSequenceRead operation owning `obligation_id` so Stage 00 extraction finds it.
        module.machines[0].blocks[0].operations.push(Operation {
            static_reach_binding: None,
            required_contract: None,
            suspension_crossing: None,
            id: operation_id,
            result: terminal_psi::OperationResult::Scalar(ValueDeclaration {
                id: ValueId::new(4).unwrap(),
                scalar_type: u64_scalar(),
                qualifications: Default::default(),
            }),
            kind: OperationKind::ExactIntegerSubtract {
                left: length_parameter,
                right: index_parameter,
                obligation: obligation_id,
            },
        });
        let goal = Proposition::LessThan(
            ScalarTerm::Value {
                id: index_parameter,
                scalar_type: u64_scalar(),
            },
            ScalarTerm::Value {
                id: length_parameter,
                scalar_type: u64_scalar(),
            },
        );
        let stage00_seal = ObligationEvidenceSeal {
            machine: machine_id,
            obligation: obligation_id,
            goal: goal.clone(),
            assumptions: vec![goal.clone()],
            axioms: Vec::new(),
            proof_evidence: ProofEvidenceEnvelope {
                identity: semantic_vocabulary::EvidenceIdentity::new(obligation_id.get()).unwrap(),
                proof_system_marker: terminal_psi::ProofSystemMarker::CURRENT,
                proof: terminal_psi::ProofNode {
                    conclusion: goal,
                    rule: terminal_psi::ProofRule::Assumption { index: 0 },
                },
            },
            fingerprint: [0x77; 32],
        };
        // Stage 02..06 have empty sealed_index_orders -> Stage 00 -> Stage 02 drop MUST be caught!
        let empty_seals_ranges = ProvedValueRanges::from_machines(module.machines.iter());
        let report = audit_proved_value_ranges_snapshot_with_evidence(
            &module,
            &[machine_id],
            &empty_seals_ranges,
            &empty_seals_ranges,
            &empty_seals_ranges,
            Some(&[stage00_seal]),
        );
        assert!(!report.is_clean(false));
        assert!(report.denominators_conserved());
        assert_eq!(report.sealed_index_orders_in, 1);
        assert_eq!(report.sealed_index_orders_lost, 1);
        assert_eq!(report.unexplained_loss_count(), 1);
        assert!(matches!(
            report.violations.first(),
            Some(FactTransportViolation::UnexplainedLoss {
                stage_boundary: "stage00_to_stage02",
                ..
            })
        ));
    }

    #[test]
    fn fact_transport_denominators_conserved_across_all_violation_modes() {
        let (module, machine_id, _, _, _) = sample_terminal_module_with_contract();
        let upstream = ProvedValueRanges::from_machines(module.machines.iter());
        let empty = ProvedValueRanges::empty();

        // Dropping at Stage 02 (abstract_ranges = empty) MUST emit 1 violation per fact
        // attributed to stage00_to_stage02 (never 3x duplicated across Stage 02/04/06!).
        let stage02_drop =
            audit_proved_value_ranges_snapshot(&module, &[machine_id], &empty, &empty, &empty);
        assert!(!stage02_drop.is_clean(false));
        assert!(stage02_drop.denominators_conserved());
        assert_eq!(stage02_drop.entry_ranges_in, 3);
        assert_eq!(stage02_drop.entry_ranges_lost, 3);
        assert_eq!(stage02_drop.parameter_orders_in, 1);
        assert_eq!(stage02_drop.parameter_orders_lost, 1);
        assert_eq!(stage02_drop.violations.len(), 4);
        assert!(stage02_drop.violations.iter().all(|violation| matches!(
            violation,
            FactTransportViolation::UnexplainedLoss {
                stage_boundary: "stage00_to_stage02",
                ..
            }
        )));

        // Unknown MachineId must fail closed (not silently skipped) and conserve denominators.
        let unknown_machine = MachineId::new(999).unwrap();
        let unknown_report = audit_proved_value_ranges_snapshot(
            &module,
            &[unknown_machine],
            &upstream,
            &upstream,
            &upstream,
        );
        assert!(!unknown_report.is_clean(false));
        assert!(unknown_report.denominators_conserved());
        assert_eq!(unknown_report.silent_substitution_count(), 1);
    }

    #[test]
    fn fact_transport_checks_the_accounting_even_without_a_violation_record() {
        let mut report = FactTransportAuditReport {
            entry_ranges_in: 1,
            ..Default::default()
        };
        assert!(!report.is_clean(false), "missing outcome");
        report.entry_ranges_preserved = 1;
        assert!(report.is_clean(true));
        report.unsupported_facts = 1;
        assert!(report.is_clean(false));
        assert!(!report.is_clean(true));
        report.unsupported_facts = 0;
        report.invalidated_reused = 1;
        assert!(!report.is_clean(false));
        report.invalidated_reused = 0;
        report.exact_tokens_in = 1;
        report.exact_tokens_commuted = 1;
        assert!(
            !report.is_clean(false),
            "commuted without any retained token"
        );
        report.exact_tokens_commuted = 0;
        report.provenance_obligations_retained = 1;
        assert!(
            !report.is_clean(true),
            "unrelated provenance hid a missing token"
        );
        report.provenance_obligations_retained = 0;
        report.parameter_orders_preserved = 1;
        assert!(!report.is_clean(true));
        report.parameter_orders_preserved = 0;
        report.sealed_index_orders_preserved = 1;
        assert!(!report.is_clean(true));
        report.sealed_index_orders_preserved = 0;
        report.entry_ranges_preserved = 2;
        assert!(!report.is_clean(true));
        report.entry_ranges_preserved = 1;
        report.exact_tokens_in = 0;
        report.entry_ranges_in = 2;
        report.exact_tokens_retained = 1;
        assert!(!report.is_clean(true));
        report.exact_tokens_retained = 0;
        report.entry_ranges_in = 1;
        report.exact_tokens_in = 1;
        report.exact_tokens_as_provenance = 1;
        assert!(report.is_clean(true));
        report.exact_tokens_as_provenance = 0;
        // A balanced total alone identifies neither the proof nor its barrier.
        for (discharged, invalidated) in [(1, 0), (0, 1)] {
            report.discharged_facts = discharged;
            report.invalidated_facts = invalidated;
            assert!(report.denominators_conserved());
            assert!(!report.is_clean(true), "unwitnessed disposition");
            assert!(report.is_clean(false));
            assert_eq!(report.supported_count(), 1);
            assert_eq!(report.unresolved_count(), 1);
        }
        report.inapplicable_facts = usize::MAX;
        assert!(!report.is_clean(false));
    }

    #[test]
    fn fact_transport_provenance_default_mode_preserves_absent_in_unresolved_denominator() {
        let machine_id = MachineId::new(1).unwrap();
        let known_first = ObligationId::new(10).unwrap();
        let known_second = ObligationId::new(11).unwrap();

        let default_report = audit_selected_provenance_obligations(
            &[(machine_id, known_first), (machine_id, known_second)],
            &[(machine_id, known_first)],
            false,
        );
        assert!(default_report.is_clean(false));
        assert!(!default_report.is_clean(true));
        assert!(default_report.denominators_conserved());
        assert_eq!(default_report.provenance_obligations_in, 2);
        assert_eq!(default_report.provenance_obligations_retained, 1);
        assert_eq!(default_report.provenance_obligations_absent, 1);
        assert_eq!(default_report.unresolved_count(), 1);
        assert_eq!(default_report.total_facts_in(), 2);
    }

    #[test]
    fn fact_transport_provenance_obligations_reject_forged_and_report_all_denominators() {
        let machine_id = MachineId::new(1).unwrap();
        let known_first = ObligationId::new(10).unwrap();
        let known_second = ObligationId::new(11).unwrap();
        let forged_obligation = ObligationId::new(99).unwrap();

        let retained_report = audit_selected_provenance_obligations(
            &[(machine_id, known_first), (machine_id, known_second)],
            &[(machine_id, known_first), (machine_id, known_second)],
            true,
        );
        assert!(retained_report.is_clean(true));
        assert!(retained_report.denominators_conserved());
        assert_eq!(retained_report.provenance_count(), 2);
        let line = retained_report.format_report_line("rust", "stage04_to_stage06", "unit_test");
        for required_key in [
            "supported=",
            "unsupported=",
            "unresolved=",
            "inapplicable=",
            "facts_in=",
            "preserved=",
            "translated=",
            "invalidated=",
            "discharged=",
            "provenance=",
            "unexplained_loss=",
            "avoidable_rediscovery=",
            "invalidated_reused=",
            "silent_substitution=",
        ] {
            assert!(
                line.contains(required_key),
                "report line missing key `{required_key}`: {line}"
            );
        }

        let forged_report = audit_selected_provenance_obligations(
            &[(machine_id, known_first)],
            &[(machine_id, forged_obligation)],
            false,
        );
        assert!(!forged_report.is_clean(false));
        assert!(forged_report.denominators_conserved());
        assert_eq!(forged_report.silent_substitution_count(), 1);

        let dropped_report = audit_selected_provenance_obligations(
            &[(machine_id, known_first), (machine_id, known_second)],
            &[(machine_id, known_first)],
            true,
        );
        assert!(!dropped_report.is_clean(true));
        assert!(dropped_report.denominators_conserved());
        assert_eq!(dropped_report.unexplained_loss_count(), 1);
        assert_eq!(dropped_report.unresolved_count(), 1);

        let first = (machine_id, known_first);
        let second = (machine_id, known_second);
        let forged = (machine_id, forged_obligation);
        let mixed = audit_selected_provenance_obligations(
            &[second, first, second],
            &[forged, second, forged],
            true,
        );
        assert!(mixed.denominators_conserved());
        assert_eq!(mixed.provenance_obligations_retained, 1);
        assert_eq!(mixed.provenance_obligations_absent, 1);
        assert_eq!(mixed.silent_substitution_count(), 1);
        assert_eq!(mixed.unexplained_loss_count(), 1);
    }

    #[test]
    fn fact_transport_mut2_backed_non_exact_facts_enforce_operator_and_operands() {
        let machine_id = MachineId::new(1).unwrap();
        let dividend_value = ValueId::new(1).unwrap();
        let divisor_value = ValueId::new(2).unwrap();
        let divide_obligation = ObligationId::new(10).unwrap();
        let remainder_obligation = ObligationId::new(11).unwrap();
        let byte_read_obligation = ObligationId::new(12).unwrap();
        let subslice_obligation = ObligationId::new(13).unwrap();
        let element_view_obligation = ObligationId::new(14).unwrap();
        let divide_digest = [0xA1; 32];
        let remainder_digest = [0xA2; 32];
        let byte_read_digest = [0xA3; 32];
        let subslice_digest = [0xA4; 32];
        let element_view_digest = [0xA5; 32];

        let mut backed_facts = vec![
            BackedNonExactFact {
                machine: machine_id,
                obligation: divide_obligation,
                accepted_fact: divide_digest,
                kind: BackedNonExactKind::WrappingDivide {
                    left_value: dividend_value,
                    right_value: divisor_value,
                },
            },
            BackedNonExactFact {
                machine: machine_id,
                obligation: remainder_obligation,
                accepted_fact: remainder_digest,
                kind: BackedNonExactKind::WrappingRemainder {
                    left_value: dividend_value,
                    right_value: divisor_value,
                },
            },
            BackedNonExactFact {
                machine: machine_id,
                obligation: byte_read_obligation,
                accepted_fact: byte_read_digest,
                kind: BackedNonExactKind::StructuralAddOnly,
            },
            BackedNonExactFact {
                machine: machine_id,
                obligation: subslice_obligation,
                accepted_fact: subslice_digest,
                kind: BackedNonExactKind::StructuralAddOrSubtract,
            },
            BackedNonExactFact {
                machine: machine_id,
                obligation: element_view_obligation,
                accepted_fact: element_view_digest,
                kind: BackedNonExactKind::StructuralSubtractOrDivide,
            },
        ];
        backed_facts.sort_unstable();

        let make_selected = |operator, obligation, digest, left, right| SelectedExactTokenRecord {
            record: ExactOperationTokenRecord {
                machine: machine_id,
                operator,
                obligation,
                accepted_fact: AcceptedObligationFactIdentity::from_bytes(digest),
                left_value: left,
                right_value: right,
            },
            literals: [None, None],
        };

        // 1. Valid WrappingDivide(v1, v2) -> ExactDivideU64(v1, v2) passes cleanly.
        let valid_divide = make_selected(
            ExactArithmeticKind::Divide,
            divide_obligation,
            divide_digest,
            Some(dividend_value),
            Some(divisor_value),
        );
        let valid_divide_report =
            reconcile_selected_exact_tokens(&[], &backed_facts, &[], vec![valid_divide], true);
        assert!(valid_divide_report.is_clean(true));
        assert!(valid_divide_report.denominators_conserved());
        assert_eq!(valid_divide_report.exact_tokens_in, 1);
        assert_eq!(valid_divide_report.exact_tokens_retained, 1);

        // 2. Valid WrappingRemainder(v1, v2) -> ExactRemainderU64(v1, v2) passes cleanly.
        let valid_remainder = make_selected(
            ExactArithmeticKind::Remainder,
            remainder_obligation,
            remainder_digest,
            Some(dividend_value),
            Some(divisor_value),
        );
        let valid_remainder_report =
            reconcile_selected_exact_tokens(&[], &backed_facts, &[], vec![valid_remainder], true);
        assert!(valid_remainder_report.is_clean(true));
        assert!(valid_remainder_report.denominators_conserved());
        assert_eq!(valid_remainder_report.exact_tokens_retained, 1);

        // 3. Swapped non-commutative WrappingDivide(v1, v2) -> ExactDivideU64(v2, v1) MUST fail.
        let swapped_divide = make_selected(
            ExactArithmeticKind::Divide,
            divide_obligation,
            divide_digest,
            Some(divisor_value),
            Some(dividend_value),
        );
        let swapped_divide_report =
            reconcile_selected_exact_tokens(&[], &backed_facts, &[], vec![swapped_divide], false);
        assert!(!swapped_divide_report.is_clean(false));
        assert!(swapped_divide_report.denominators_conserved());
        assert_eq!(swapped_divide_report.exact_tokens_in, 1);
        assert_eq!(swapped_divide_report.exact_tokens_substituted, 1);
        assert_eq!(swapped_divide_report.silent_substitution_count(), 1);

        // 4. Swapped non-commutative WrappingRemainder(v1, v2) -> ExactRemainderU64(v2, v1) MUST fail.
        let swapped_remainder = make_selected(
            ExactArithmeticKind::Remainder,
            remainder_obligation,
            remainder_digest,
            Some(divisor_value),
            Some(dividend_value),
        );
        let swapped_remainder_report = reconcile_selected_exact_tokens(
            &[],
            &backed_facts,
            &[],
            vec![swapped_remainder],
            false,
        );
        assert!(!swapped_remainder_report.is_clean(false));
        assert!(swapped_remainder_report.denominators_conserved());
        assert_eq!(swapped_remainder_report.silent_substitution_count(), 1);

        // 5. Operator substitution WrappingDivide -> ExactRemainderU64 / ExactSubtractI64 MUST fail.
        for bad_operator in [
            ExactArithmeticKind::Remainder,
            ExactArithmeticKind::Subtract,
        ] {
            let substituted_divide = make_selected(
                bad_operator,
                divide_obligation,
                divide_digest,
                Some(dividend_value),
                Some(divisor_value),
            );
            let bad_report = reconcile_selected_exact_tokens(
                &[],
                &backed_facts,
                &[],
                vec![substituted_divide],
                false,
            );
            assert!(
                !bad_report.is_clean(false),
                "WrappingDivide -> {bad_operator:?} must be rejected"
            );
            assert!(bad_report.denominators_conserved());
            assert_eq!(bad_report.silent_substitution_count(), 1);
        }

        // 6. Structural ByteSequenceRead allows Add, rejects Multiply/Divide/Subtract.
        let valid_byte_read = make_selected(
            ExactArithmeticKind::Add,
            byte_read_obligation,
            byte_read_digest,
            None,
            None,
        );
        let valid_byte_read_report =
            reconcile_selected_exact_tokens(&[], &backed_facts, &[], vec![valid_byte_read], true);
        assert!(valid_byte_read_report.is_clean(true));
        assert!(valid_byte_read_report.denominators_conserved());

        for disallowed_operator in [
            ExactArithmeticKind::Multiply,
            ExactArithmeticKind::Divide,
            ExactArithmeticKind::Subtract,
            ExactArithmeticKind::Remainder,
            ExactArithmeticKind::ShiftLeft,
            ExactArithmeticKind::ShiftRight,
        ] {
            let bad_byte_read = make_selected(
                disallowed_operator,
                byte_read_obligation,
                byte_read_digest,
                None,
                None,
            );
            let bad_report = reconcile_selected_exact_tokens(
                &[],
                &backed_facts,
                &[],
                vec![bad_byte_read],
                false,
            );
            assert!(
                !bad_report.is_clean(false),
                "ByteSequenceRead -> {disallowed_operator:?} must be rejected"
            );
            assert!(bad_report.denominators_conserved());
            assert_eq!(bad_report.silent_substitution_count(), 1);
        }

        // 7. Structural subslice allows Add|Subtract and rejects Multiply/Divide;
        //    EstablishElementView allows Subtract|Divide and rejects Multiply/Add.
        let valid_subslice = vec![
            make_selected(
                ExactArithmeticKind::Add,
                subslice_obligation,
                subslice_digest,
                None,
                None,
            ),
            make_selected(
                ExactArithmeticKind::Subtract,
                subslice_obligation,
                subslice_digest,
                None,
                None,
            ),
            make_selected(
                ExactArithmeticKind::Subtract,
                element_view_obligation,
                element_view_digest,
                None,
                None,
            ),
            make_selected(
                ExactArithmeticKind::Divide,
                element_view_obligation,
                element_view_digest,
                None,
                None,
            ),
        ];
        let valid_structural_report =
            reconcile_selected_exact_tokens(&[], &backed_facts, &[], valid_subslice, true);
        assert!(valid_structural_report.is_clean(true));
        assert!(valid_structural_report.denominators_conserved());
        assert_eq!(valid_structural_report.exact_tokens_retained, 4);

        for (bad_operator, obligation, digest) in [
            (
                ExactArithmeticKind::Multiply,
                subslice_obligation,
                subslice_digest,
            ),
            (
                ExactArithmeticKind::Divide,
                subslice_obligation,
                subslice_digest,
            ),
            (
                ExactArithmeticKind::Multiply,
                element_view_obligation,
                element_view_digest,
            ),
            (
                ExactArithmeticKind::Add,
                element_view_obligation,
                element_view_digest,
            ),
        ] {
            let bad_token = make_selected(bad_operator, obligation, digest, None, None);
            let bad_report =
                reconcile_selected_exact_tokens(&[], &backed_facts, &[], vec![bad_token], false);
            assert!(!bad_report.is_clean(false));
            assert!(bad_report.denominators_conserved());
            assert_eq!(bad_report.silent_substitution_count(), 1);
        }
    }

    #[test]
    fn fact_transport_mut2_negative_constant_immediate_flip_verifies_immediate_and_negation() {
        let machine_id = MachineId::new(1).unwrap();
        let operand_value = ValueId::new(1).unwrap();
        let negative_five_value = ValueId::new(2).unwrap();
        let add_obligation = ObligationId::new(20).unwrap();
        let subtract_obligation = ObligationId::new(21).unwrap();
        let add_digest = AcceptedObligationFactIdentity::from_bytes([0xB1; 32]);
        let subtract_digest = AcceptedObligationFactIdentity::from_bytes([0xB2; 32]);

        let upstream_add = ExactOperationTokenRecord {
            machine: machine_id,
            operator: ExactArithmeticKind::Add,
            obligation: add_obligation,
            accepted_fact: add_digest,
            left_value: Some(operand_value),
            right_value: Some(negative_five_value),
        };
        let upstream_subtract = ExactOperationTokenRecord {
            machine: machine_id,
            operator: ExactArithmeticKind::Subtract,
            obligation: subtract_obligation,
            accepted_fact: subtract_digest,
            left_value: Some(operand_value),
            right_value: Some(negative_five_value),
        };
        let negative_constants = vec![(machine_id, negative_five_value, -5i128)];

        // Verify SelectedInstructionKind extraction distinguishes immediate values from binary instructions.
        let extracted_positive_immediate = extract_selected_exact_instruction(
            SelectedInstructionKind::ExactSubtractI64Immediate {
                immediate: IntegerValue::Unsigned(5),
                obligation: add_obligation,
                accepted_fact: add_digest,
            },
        )
        .expect("ExactSubtractI64Immediate must extract");
        assert_eq!(
            extracted_positive_immediate.0,
            ExactArithmeticKind::Subtract
        );
        assert!(extracted_positive_immediate.3);
        assert_eq!(extracted_positive_immediate.4, Some(5));

        let extracted_unnegated_immediate = extract_selected_exact_instruction(
            SelectedInstructionKind::ExactSubtractI64Immediate {
                immediate: IntegerValue::Signed(-5),
                obligation: add_obligation,
                accepted_fact: add_digest,
            },
        )
        .expect("ExactSubtractI64Immediate signed must extract");
        assert_eq!(extracted_unnegated_immediate.4, Some(-5));

        let extracted_binary =
            extract_selected_exact_instruction(SelectedInstructionKind::ExactSubtractI64 {
                obligation: add_obligation,
                accepted_fact: add_digest,
            })
            .expect("ExactSubtractI64 must extract");
        assert!(!extracted_binary.3);
        assert_eq!(extracted_binary.4, None);

        // 1. Valid ExactAdd(v_x, -5) -> ExactSubtractI64Immediate(v_x, 5) passes cleanly.
        let valid_flip_sub = SelectedExactTokenRecord {
            record: ExactOperationTokenRecord {
                machine: machine_id,
                operator: ExactArithmeticKind::Subtract,
                obligation: add_obligation,
                accepted_fact: add_digest,
                left_value: Some(operand_value),
                right_value: None,
            },
            literals: [None, Some(5)],
        };
        let valid_sub_report = reconcile_selected_exact_tokens(
            &[upstream_add],
            &[],
            &negative_constants,
            vec![valid_flip_sub],
            true,
        );
        assert!(valid_sub_report.is_clean(true));
        assert!(valid_sub_report.denominators_conserved());
        assert_eq!(valid_sub_report.exact_tokens_retained, 1);

        // 2. Valid ExactSubtract(v_x, -5) -> ExactAddI64Immediate(v_x, 5) passes cleanly.
        let valid_flip_add = SelectedExactTokenRecord {
            record: ExactOperationTokenRecord {
                machine: machine_id,
                operator: ExactArithmeticKind::Add,
                obligation: subtract_obligation,
                accepted_fact: subtract_digest,
                left_value: Some(operand_value),
                right_value: None,
            },
            literals: [None, Some(5)],
        };
        let valid_add_report = reconcile_selected_exact_tokens(
            &[upstream_subtract],
            &[],
            &negative_constants,
            vec![valid_flip_add],
            true,
        );
        assert!(valid_add_report.is_clean(true));
        assert!(valid_add_report.denominators_conserved());
        assert_eq!(valid_add_report.exact_tokens_retained, 1);

        // 3. Unnegated ExactSubtractI64Immediate(v_x, -5) MUST be rejected as SilentSubstitution.
        let unnegated_flip = SelectedExactTokenRecord {
            literals: [None, Some(-5)],
            ..valid_flip_sub
        };
        let unnegated_report = reconcile_selected_exact_tokens(
            &[upstream_add],
            &[],
            &negative_constants,
            vec![unnegated_flip],
            false,
        );
        assert!(!unnegated_report.is_clean(false));
        assert!(unnegated_report.denominators_conserved());
        assert_eq!(unnegated_report.silent_substitution_count(), 1);

        // 4. Wrong immediate ExactSubtractI64Immediate(v_x, 999) MUST be rejected as SilentSubstitution.
        let wrong_immediate_flip = SelectedExactTokenRecord {
            literals: [None, Some(999)],
            ..valid_flip_sub
        };
        let wrong_immediate_report = reconcile_selected_exact_tokens(
            &[upstream_add],
            &[],
            &negative_constants,
            vec![wrong_immediate_flip],
            false,
        );
        assert!(!wrong_immediate_report.is_clean(false));
        assert!(wrong_immediate_report.denominators_conserved());
        assert_eq!(wrong_immediate_report.silent_substitution_count(), 1);

        // 5. Binary scratch ExactSubtractI64(v_x, scratch) with no recorded literal
        //    MUST be rejected as SilentSubstitution.
        let binary_scratch = SelectedExactTokenRecord {
            literals: [None, None],
            ..valid_flip_sub
        };
        let binary_scratch_report = reconcile_selected_exact_tokens(
            &[upstream_add],
            &[],
            &negative_constants,
            vec![binary_scratch],
            false,
        );
        assert!(!binary_scratch_report.is_clean(false));
        assert!(binary_scratch_report.denominators_conserved());
        assert_eq!(binary_scratch_report.silent_substitution_count(), 1);
    }

    #[test]
    fn inlined_callee_inventory_and_provenance_require_verified_stage04_evidence() {
        use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
        use legalized_operations::{
            LegalizedFunctionAbi, LegalizedScalarBlock, LegalizedScalarFunction,
            LegalizedScalarInstruction, LegalizedScalarReturn, LegalizedScalarReturnValue,
            LegalizedScalarTerminator, LegalizedValueDefinition, NativeCallOrigin,
        };
        use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
        use selected_instructions::{
            InlinedCalleeRecord, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
            SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionProvenance, SelectedInstructionProvenanceData, SelectedOperand,
            SelectedProgramContracts, SelectedTerminator, VirtualRegister, VirtualRegisterId,
        };
        use semantic_vocabulary::{BlockId, ClosedIntegerType, ClosedScalarType};
        use target_operations::execution_facts::ReachableCallableInvocations;
        use target_operations::{
            LegalizedScalarCall, NativeCallTarget, NativeExecutionFacts, NativeExecutionRoots,
            NativeFunctionPublication, NativePublicationFacts, TerminalPsiProvenance,
        };

        let root_machine = MachineId::new(1).unwrap();
        let middle_machine = MachineId::new(2).unwrap();
        let leaf_machine = MachineId::new(3).unwrap();
        let block_id = BlockId::new(1).unwrap();
        let call_middle_op = OperationId::new(10).unwrap();
        let call_leaf_op = OperationId::new(20).unwrap();
        let leaf_add_op = OperationId::new(30).unwrap();
        let leaf_obligation = ObligationId::new(41).unwrap();
        let leaf_digest = AcceptedObligationFactIdentity::from_bytes([0x5A; 32]);
        let leaf_lhs = ValueId::new(1).unwrap();
        let leaf_rhs = ValueId::new(2).unwrap();
        let leaf_sum = ValueId::new(3).unwrap();
        let u64_closed =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let no_effect = EffectLink {
            input: 0,
            output: 0,
        };
        let placeholder = selected_instructions::test_support::placeholder_plan(1);
        let unit_call_plan = evaluate_call_plan(
            CallingPolicy::SystemVAMD64,
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        let empty_call = |target_machine: MachineId| LegalizedScalarCall {
            suspension_crossing: None,
            descriptor_origins: Vec::new(),
            access_bindings: Vec::new(),
            source: NativeCallOrigin::Authored,
            target: NativeCallTarget::Machine(target_machine),
            call_plan: unit_call_plan.clone(),
            arguments: Vec::new(),
            result_placement: None,
            structural_result: None,
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        };
        let empty_return = LegalizedScalarTerminator::Return(LegalizedScalarReturn {
            edge: EdgeId::new(1).unwrap(),
            value: LegalizedScalarReturnValue::Unit,
            work: Vec::new(),
            effect: no_effect,
            ownership: Vec::new(),
        });

        let legalized_plan = LegalizedOperationPlan {
            psi: placeholder.psi,
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_canonical_bytes(
                b"inlined_test",
            ),
            work_schedule: placeholder.work_schedule,
            target: placeholder.target,
            profile: None,
            entry: root_machine,
            invariant_scalar_parameters: Default::default(),
            installation_operations: Vec::new(),
            function_abis: std::sync::Arc::from([]),
            borrowed_storage_layouts: Default::default(),
            publication: Default::default(),
            execution: None,
            proved_value_ranges: ProvedValueRanges::empty(),
            scalar_functions: vec![
                LegalizedScalarFunction {
                    machine: root_machine,
                    attachment: None,
                    call_plan: unit_call_plan.clone(),
                    entry_block: block_id,
                    parameters: Vec::new(),
                    blocks: vec![LegalizedScalarBlock {
                        id: block_id,
                        structural_parameters: std::sync::Arc::from([]),
                        parameters: Vec::new(),
                        instructions: vec![LegalizedScalarInstruction {
                            operation: call_middle_op,
                            result: None,
                            kind: LegalizedScalarInstructionKind::Call(empty_call(middle_machine)),
                            work: Vec::new(),
                            effect: no_effect,
                            ownership: Vec::new(),
                        }],
                        terminator: empty_return.clone(),
                    }],
                    structural: None,
                    provenance: TerminalPsiProvenance::default(),
                },
                LegalizedScalarFunction {
                    machine: middle_machine,
                    attachment: None,
                    call_plan: unit_call_plan.clone(),
                    entry_block: block_id,
                    parameters: Vec::new(),
                    blocks: vec![LegalizedScalarBlock {
                        id: block_id,
                        structural_parameters: std::sync::Arc::from([]),
                        parameters: Vec::new(),
                        instructions: vec![LegalizedScalarInstruction {
                            operation: call_leaf_op,
                            result: None,
                            kind: LegalizedScalarInstructionKind::Call(empty_call(leaf_machine)),
                            work: Vec::new(),
                            effect: no_effect,
                            ownership: Vec::new(),
                        }],
                        terminator: empty_return.clone(),
                    }],
                    structural: None,
                    provenance: TerminalPsiProvenance::default(),
                },
                LegalizedScalarFunction {
                    machine: leaf_machine,
                    attachment: None,
                    call_plan: unit_call_plan.clone(),
                    entry_block: block_id,
                    parameters: Vec::new(),
                    blocks: vec![LegalizedScalarBlock {
                        id: block_id,
                        structural_parameters: std::sync::Arc::from([]),
                        parameters: Vec::new(),
                        instructions: vec![LegalizedScalarInstruction {
                            operation: leaf_add_op,
                            result: Some(LegalizedValueDefinition {
                                value: leaf_sum,
                                scalar_type: u64_closed,
                                definition_site: ValueDefinitionSite::Node {
                                    block: block_id,
                                    node: 0,
                                },
                            }),
                            kind: LegalizedScalarInstructionKind::ExactBinary {
                                operator: LegalizedExactIntegerOperator::Add,
                                left: leaf_lhs,
                                right: leaf_rhs,
                                obligation: leaf_obligation,
                                accepted_fact: leaf_digest,
                            },
                            work: Vec::new(),
                            effect: no_effect,
                            ownership: Vec::new(),
                        }],
                        terminator: empty_return,
                    }],
                    structural: None,
                    provenance: TerminalPsiProvenance::default(),
                },
            ],
        };

        let make_abi = |machine: MachineId| LegalizedFunctionAbi {
            machine,
            call_plan: unit_call_plan.clone(),
            entry_scalar_codecs: Vec::new(),
            scalar_parameters: Vec::new(),
            structural_parameters: Vec::new(),
            scalar: None,
            mixed_structural_scalar: None,
            assembly_return: None,
            assembly_register_versions: Vec::new(),
            assembly_hardware_entry: None,
        };
        let make_pub = |machine: MachineId| NativeFunctionPublication {
            machine,
            operation_count: 0,
            sites: Vec::new(),
            byte_literals: Vec::new(),
            call_targets: Vec::new(),
        };
        let publication = NativePublicationFacts::seal(
            vec![
                make_pub(root_machine),
                make_pub(middle_machine),
                make_pub(leaf_machine),
            ],
            Default::default(),
        )
        .unwrap();
        let empty_reach = ReachableCallableInvocations {
            roots: vec![root_machine],
            reached_machines: vec![root_machine],
            invocations: Vec::new(),
            inputs: Vec::new(),
        };
        let execution = NativeExecutionFacts::seal(
            NativeExecutionRoots {
                psi: placeholder.psi,
                optimization_unit: legalized_plan.optimization_unit,
                work_schedule: placeholder.work_schedule,
                selection: optimization_core::OptimizationSelectionIdentity::from_bytes([3u8; 32]),
                budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1)
                    .unwrap(),
                entry: root_machine,
            },
            std::sync::Arc::new(empty_reach.clone()),
            Vec::new(),
        )
        .unwrap();
        let base_contracts = SelectedProgramContracts::new(
            Default::default(),
            None,
            std::sync::Arc::from([
                make_abi(root_machine),
                make_abi(middle_machine),
                make_abi(leaf_machine),
            ]),
            publication,
            Some(execution),
        )
        .unwrap()
        .with_entry_exclusions(Vec::new(), &empty_reach);

        let env =
            register_environment::baseline_target_register_environment(placeholder.target).unwrap();
        let keys = env.selected_keys();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();
        let gp_class = add_row.operands[0].class;

        let mut inlined_add_prov =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                operations: vec![call_middle_op],
                ..Default::default()
            });
        inlined_add_prov.set_inlined_machine(leaf_machine);
        inlined_add_prov.push_inlined_obligation(leaf_machine, leaf_obligation);

        let root_function = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: root_machine,
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        scalar_type: u64_scalar(),
                        class: gp_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(0),
                            source_value: leaf_lhs,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        scalar_type: u64_scalar(),
                        class: gp_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(1),
                            source_value: leaf_rhs,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        scalar_type: u64_scalar(),
                        class: gp_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(2),
                            source_value: leaf_sum,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block_id),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::ExactAddI64 {
                        obligation: leaf_obligation,
                        accepted_fact: leaf_digest,
                    },
                    constraint: add_row.key,
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            class: gp_class,
                            access: register_model::RegisterOperandAccess::Use,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: VirtualRegisterId(1),
                            class: gp_class,
                            access: register_model::RegisterOperandAccess::Use,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 2,
                            virtual_register: VirtualRegisterId(2),
                            class: gp_class,
                            access: register_model::RegisterOperandAccess::Def,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                    ],
                    implicit_uses: add_row.implicit_uses.clone(),
                    implicit_defs: add_row.implicit_defs.clone(),
                    clobbers: add_row.clobbers.clone(),
                    provenance: inlined_add_prov,
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_row.key,
                        operands: Vec::new(),
                        implicit_uses: ret_row.implicit_uses.clone(),
                        implicit_defs: ret_row.implicit_defs.clone(),
                        clobbers: ret_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };

        let make_plan = |contracts: SelectedProgramContracts, functions: Vec<SelectedFunction>| {
            SelectedInstructionPlan {
                contracts: std::sync::Arc::new(contracts),
                psi: legalized_plan.psi,
                work_schedule: legalized_plan.work_schedule,
                target: legalized_plan.target,
                entry: root_machine,
                functions: functions.into(),
            }
        };

        // 1. Positive: transitive inlining (root -> middle -> leaf) accounts for both
        //    pruned internal callees, attributes exact tokens to leaf, and preserves
        //    leaf's provenance obligation.
        let valid_contracts = base_contracts.with_inlined_callees(vec![
            InlinedCalleeRecord {
                callee: middle_machine,
                caller: root_machine,
                call_operation: call_middle_op,
            },
            InlinedCalleeRecord {
                callee: leaf_machine,
                caller: middle_machine,
                call_operation: call_leaf_op,
            },
        ]);
        let valid_plan = make_plan(valid_contracts, vec![root_function.clone()]);
        let mut valid_report = FactTransportAuditReport::default();
        let verified =
            verify_inlined_callee_records(&legalized_plan, &valid_plan, &mut valid_report);
        assert!(valid_report.violations.is_empty());
        assert!(is_accounted_inlined_callee(
            &valid_plan,
            &verified,
            middle_machine
        ));
        assert!(is_accounted_inlined_callee(
            &valid_plan,
            &verified,
            leaf_machine
        ));
        assert!(!is_accounted_inlined_callee(
            &valid_plan,
            &verified,
            root_machine
        ));

        let definitions = OperandDefinitions::default();
        let selected_tokens = collect_selected_exact_tokens(
            &TerminalModule::declarations(),
            &legalized_plan,
            &valid_plan,
            &definitions,
            &[],
            &mut valid_report,
        );
        assert_eq!(selected_tokens.len(), 1);
        assert_eq!(selected_tokens[0].record.machine, leaf_machine);
        assert_eq!(selected_tokens[0].record.obligation, leaf_obligation);
        assert_eq!(selected_tokens[0].record.left_value, Some(leaf_lhs));
        assert_eq!(selected_tokens[0].record.right_value, Some(leaf_rhs));
        let selected_obligations = collect_selected_provenance_obligations(&valid_plan);
        assert_eq!(selected_obligations, vec![(leaf_machine, leaf_obligation)]);

        // 2. Negative: without inlining records, neither missing machine is excused.
        let bare_plan = make_plan(base_contracts.clone(), vec![root_function.clone()]);
        assert!(!is_accounted_inlined_callee(
            &bare_plan,
            &[],
            middle_machine
        ));
        assert!(!is_accounted_inlined_callee(&bare_plan, &[], leaf_machine));

        // 3. Negative: fabricated inlining record (non-existent call operation) is
        //    rejected as SilentSubstitution and cannot excuse the missing callee.
        let forged_contracts = base_contracts.with_inlined_callees(vec![InlinedCalleeRecord {
            callee: leaf_machine,
            caller: root_machine,
            call_operation: OperationId::new(999).unwrap(),
        }]);
        let forged_plan = make_plan(forged_contracts, vec![root_function.clone()]);
        let mut forged_report = FactTransportAuditReport::default();
        let forged_verified =
            verify_inlined_callee_records(&legalized_plan, &forged_plan, &mut forged_report);
        assert!(forged_verified.is_empty());
        assert_eq!(forged_report.silent_substitution_count(), 1);
        assert!(!is_accounted_inlined_callee(
            &forged_plan,
            &forged_verified,
            leaf_machine
        ));

        // 4. Negative: surviving direct call to middle_machine forbids pruning middle_machine.
        let mut calling_root = root_function.clone();
        let call_row = env.constraint(keys.call_unit[0]).unwrap();
        calling_root.blocks[0]
            .instructions
            .push(SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(middle_machine),
                },
                constraint: call_row.key,
                operands: Vec::new(),
                implicit_uses: call_row.implicit_uses.clone(),
                implicit_defs: call_row.implicit_defs.clone(),
                clobbers: call_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            });
        let still_called_plan = make_plan(
            base_contracts.with_inlined_callees(vec![InlinedCalleeRecord {
                callee: middle_machine,
                caller: root_machine,
                call_operation: call_middle_op,
            }]),
            vec![calling_root],
        );
        let mut still_called_report = FactTransportAuditReport::default();
        let still_called_edges = verify_inlined_callee_records(
            &legalized_plan,
            &still_called_plan,
            &mut still_called_report,
        );
        assert!(!is_accounted_inlined_callee(
            &still_called_plan,
            &still_called_edges,
            middle_machine
        ));

        // 5. Negative: cycle of inlining records with no surviving root is rejected.
        let cycle_edges = vec![
            (middle_machine, leaf_machine),
            (leaf_machine, middle_machine),
        ];
        assert!(!is_accounted_inlined_callee(
            &bare_plan,
            &cycle_edges,
            leaf_machine
        ));
    }
}
