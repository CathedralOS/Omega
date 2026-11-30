//! Report an impossible authored arm from one kernel-accepted refutation, using
//! its actual premise citations rather than searching again to minimize them.
//! These results are advisory and never discharge a program obligation.

use proof_admission::{
    AcceptedFactRoute, CertificateEnvelope, EvidenceRoute, Obligation, ObligationClass,
    ProofSystemMarker, verify_obligation,
};
use semantic_vocabulary::{
    BlockId, EvidenceIdentity, MachineId, ObligationId, Proposition, PropositionContext,
};
use terminal_check_tables::edges::Destination;
use terminal_check_tables::program::Branch;
use terminal_check_tables::values::Justification;
use terminal_check_tables::{KnowledgeId, MachineTables, ProgramPoint};
use terminal_psi::TerminalMachine;

use crate::graph::Graph;
use crate::{ImpossibleArm, ProofSearchActivity, hypotheses, prove};

/// Keep this machine's prepared proof inputs until accepted diagnostics need them.
/// Repeated requests reuse the warning results and release the prepared inputs.
#[derive(Default)]
pub(crate) struct Deferred {
    pending: std::sync::Mutex<Option<std::sync::Arc<crate::MachineStructure>>>,
    impossible: std::sync::OnceLock<Vec<ImpossibleArm>>,
}

impl std::fmt::Debug for Deferred {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("BranchWarnings")
            .field("materialized", &self.impossible.get())
            .finish_non_exhaustive()
    }
}

impl Deferred {
    pub(crate) fn new(structure: std::sync::Arc<crate::MachineStructure>) -> Self {
        Self {
            pending: std::sync::Mutex::new(Some(structure)),
            impossible: std::sync::OnceLock::new(),
        }
    }

    pub(crate) fn materialize(
        &self,
        lowered: &TerminalMachine,
        tables: &MachineTables,
        branches: &[Branch],
        activity: &mut ProofSearchActivity,
    ) -> &[ImpossibleArm] {
        self.impossible.get_or_init(|| {
            // A panic must not consume preparation: a later caller may retry
            // the same immutable inputs after recovering the poisoned lock.
            let mut pending = self
                .pending
                .lock()
                .unwrap_or_else(|error| error.into_inner());
            let Some(prepared) = pending.as_ref() else {
                return Vec::new();
            };
            let result = Analysis::new(
                &prepared.context,
                &prepared.graph,
                tables,
                lowered,
                lowered.id,
            )
            .run(branches, activity);
            *pending = None;
            result
        })
    }
}

struct PointRefutation {
    point: ProgramPoint,
    // Outer None means unqueried; inner None means no accepted refutation.
    rows: Option<Option<Vec<KnowledgeId>>>,
}

/// All queries share one immutable machine/context. Reuse is local to this
/// advisory analysis, never across revisions or proof-obligation allowances.
pub(crate) struct Analysis<'machine> {
    context: &'machine PropositionContext,
    graph: &'machine Graph,
    tables: &'machine MachineTables,
    lowered: &'machine TerminalMachine,
    machine: MachineId,
    points: Vec<PointRefutation>,
    #[cfg(test)]
    pub(crate) searches: usize,
}

impl<'machine> Analysis<'machine> {
    pub(crate) fn new(
        context: &'machine PropositionContext,
        graph: &'machine Graph,
        tables: &'machine MachineTables,
        lowered: &'machine TerminalMachine,
        machine: MachineId,
    ) -> Self {
        Self {
            context,
            graph,
            tables,
            lowered,
            machine,
            points: Vec::new(),
            #[cfg(test)]
            searches: 0,
        }
    }

    fn point(&self, block: BlockId, at_end: bool) -> Option<ProgramPoint> {
        let position = usize::try_from(block.get() - 1).ok()?;
        let lowered = self
            .lowered
            .blocks
            .get(position)
            .filter(|row| row.id == block)?;
        let after = at_end.then(|| lowered.operations.last()).flatten();
        Some(after.map_or(ProgramPoint::BlockEntry(block), |operation| {
            ProgramPoint::AfterOperation(operation.id)
        }))
    }

    fn query(&self, block: BlockId, at_end: bool) -> Option<usize> {
        let point = self.point(block, at_end)?;
        self.points
            .binary_search_by_key(&point, |query| query.point)
            .ok()
    }

    fn refuted(
        &mut self,
        index: usize,
        activity: &mut ProofSearchActivity,
    ) -> Option<&[KnowledgeId]> {
        let PointRefutation {
            point,
            rows: cached,
        } = &mut self.points[index];
        if cached.is_none() {
            #[cfg(test)]
            {
                self.searches += 1;
            }
            *cached = Some(refutation(
                self.context,
                self.graph,
                self.tables,
                self.machine,
                *point,
                activity,
            ));
        }
        cached.as_ref()?.as_deref()
    }

    /// Warn only at the first contradictory branch, not at later arms whose
    /// incoming context is already impossible. Missing/refused evidence stays
    /// quiet: failed search does not prove that an arrival is impossible.
    pub(crate) fn run(
        &mut self,
        branches: &[Branch],
        activity: &mut ProofSearchActivity,
    ) -> Vec<ImpossibleArm> {
        // A machine can contain many blocks but only a few authored arms.
        // Prepare only their exact query points, not a table spanning all its
        // blocks or operations. Empty branch lists allocate nothing.
        self.points = branches
            .iter()
            .flat_map(|branch| {
                [
                    self.point(branch.decided_in, true),
                    self.point(branch.block, false),
                ]
            })
            .flatten()
            .map(|point| PointRefutation { point, rows: None })
            .collect();
        self.points.sort_unstable_by_key(|query| query.point);
        self.points.dedup_by_key(|query| query.point);
        if worker_budget::current_workers() > 1 && branches.len() >= 2 {
            let mut entry_indices: Vec<usize> = branches
                .iter()
                .filter_map(|branch| self.query(branch.block, false))
                .collect();
            entry_indices.sort_unstable();
            entry_indices.dedup();
            if entry_indices.len() >= 2 {
                use rayon::prelude::*;
                let context = self.context;
                let graph = self.graph;
                let tables = self.tables;
                let machine = self.machine;
                let points = &self.points;
                let results: Vec<(usize, Option<Vec<KnowledgeId>>)> = entry_indices
                    .into_par_iter()
                    .with_max_len(1)
                    .map(|idx| {
                        let mut local_activity = ProofSearchActivity::default();
                        let res = refutation(
                            context,
                            graph,
                            tables,
                            machine,
                            points[idx].point,
                            &mut local_activity,
                        );
                        (idx, res)
                    })
                    .collect();
                for (idx, res) in results {
                    self.points[idx].rows = Some(res);
                }
            }
        }
        let mut impossible = Vec::new();
        let tables = self.tables;
        for branch in branches {
            let Some(before) = self.query(branch.decided_in, true) else {
                continue;
            };
            // Only an impossible arm can warrant a warning. A previously
            // refuted decision already rules it out, otherwise start at the arm.
            if matches!(self.points[before].rows, Some(Some(_))) {
                continue;
            }
            let Some(entry) = self.query(branch.block, false) else {
                continue;
            };
            let Some(rows) = self.refuted(entry, activity) else {
                continue;
            };
            let premises = rows
                .iter()
                .filter_map(|row| tables.knowledge.get(*row))
                .map(|row| row.justification)
                .filter(|justification| match justification {
                    Justification::BranchCondition { edge, .. } => !tables
                        .edges
                        .get(*edge)
                        .is_some_and(|row| row.destination == Destination::Block(branch.block)),
                    _ => true,
                })
                .collect();
            if self.refuted(before, activity).is_none() {
                impossible.push(ImpossibleArm {
                    block: branch.block,
                    premises,
                });
            }
        }
        impossible
    }

    #[cfg(test)]
    pub(crate) fn query_count(&self) -> usize {
        self.points.len()
    }
}

/// One search and kernel decision. The accepted certificate already records
/// its ambient assumptions, including scopes discharged inside the proof; do
/// not recover those dependencies by walking syntax or retrying subsets.
fn refutation(
    context: &PropositionContext,
    graph: &Graph,
    tables: &MachineTables,
    machine: MachineId,
    point: ProgramPoint,
    activity: &mut ProofSearchActivity,
) -> Option<Vec<KnowledgeId>> {
    let probe = ObligationId::new(1)?;
    let known = hypotheses(graph, tables, machine, probe, point).ok()?;
    let mut prover = prove::Prover::new(
        context,
        &known.assumptions,
        &known.axioms,
        &tables.values,
        activity,
    );
    let proof = prover.prove(&Proposition::Falsehood).ok()?;
    artifacts::compile_timings::counters::record_kernel_verification();
    let accepted = verify_obligation(
        context,
        &Obligation {
            id: probe,
            proposition: Proposition::Falsehood,
            class: ObligationClass::Derivable,
        },
        &known.assumptions,
        &known.axioms,
        EvidenceRoute::CertificateDerived(CertificateEnvelope {
            identity: EvidenceIdentity::new(probe.get())?,
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof: &proof,
        }),
    )
    .ok()?;
    let AcceptedFactRoute::CertificateDerived { acceptance, .. } = accepted.route else {
        return None;
    };
    // Keep authored row order regardless of the certificate's citation order.
    // Each retained citation must identify the exact supplied proposition.
    let mut used = vec![false; known.assumptions.len()];
    for premise in acceptance.assumptions {
        if known.assumptions.get(premise.index) != Some(&premise.proposition) {
            return None;
        }
        *used.get_mut(premise.index)? = true;
    }
    Some(
        known
            .assumption_rows
            .into_iter()
            .zip(used)
            .filter_map(|(row, used)| used.then_some(row))
            .collect(),
    )
}
