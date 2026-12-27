//! Match proof candidates from an explicit Psi product. A match selects a
//! certificate for kernel verification, never an unchecked machine verdict.
use super::{Hypotheses, ObligationEvidenceSeal};
use semantic_vocabulary::{MachineId, ObligationId, Proposition, PropositionContext};
use std::sync::{
    Arc, Mutex,
    atomic::{AtomicBool, AtomicUsize, Ordering},
};
use terminal_codec::proof_ledger::{MachineKey, ProofIndex, ProofLedger};
use wire::crypto::{blake3, sha256::Sha256};

pub struct ProofSession {
    compiler_binary_identity: [u8; 32],
    prior: Option<Arc<ProofLedger>>,
    pass_one_clean: Mutex<Option<Arc<[bool]>>>,
    output: Mutex<Option<Arc<ProofLedger>>>,
}

impl ProofSession {
    pub fn new(compiler_binary_identity: [u8; 32], prior: Option<Arc<ProofLedger>>) -> Self {
        Self {
            compiler_binary_identity,
            prior,
            pass_one_clean: Mutex::default(),
            output: Mutex::default(),
        }
    }

    pub fn take_output(&self) -> Option<ProofLedger> {
        let ledger = self.output.lock().ok()?.take()?;
        Arc::try_unwrap(ledger).ok()
    }

    fn pass_one_output(&self) -> Option<Arc<ProofLedger>> {
        self.output.lock().ok()?.as_ref().map(Arc::clone)
    }

    fn set_pass_one_clean(&self, clean: Option<Arc<[bool]>>) {
        if let Ok(mut guard) = self.pass_one_clean.lock() {
            *guard = clean;
        }
    }

    fn pass_one_clean(&self) -> Option<Arc<[bool]>> {
        self.pass_one_clean.lock().ok()?.as_ref().map(Arc::clone)
    }
}

fn slot(machine: MachineId) -> Option<usize> {
    usize::try_from(machine.get().checked_sub(1)?).ok()
}

fn index(
    compiler_binary_identity: [u8; 32],
    module: &terminal_psi::TerminalModule,
    checking: &terminal_check_tables::CheckTables,
    expansion_terms: usize,
) -> Option<ProofIndex> {
    let count = module.machines.len();
    if count != checking.machines.len() {
        return None;
    }
    let mut bytes = Vec::new();
    terminal_codec::encode_module_declarations_for_digest(module, &mut bytes).ok()?;
    bytes.extend((expansion_terms as u64).to_le_bytes());
    let declarations_digest = *blake3::hash(&bytes).as_bytes();
    let hash_machine = |scratch: &mut Vec<u8>,
                        position: usize,
                        machine: &terminal_psi::TerminalMachine|
     -> Option<MachineKey> {
        if slot(machine.id)? != position {
            return None;
        }
        scratch.clear();
        // The nominal selection commitment includes the enclosing source package
        // digest. The digest encoder masks it to `[1; 32]` directly; the
        // structural contract below already includes its proof inputs.
        terminal_codec::encode_machine_header_for_digest(machine, scratch).ok()?;
        let abi_hash = *blake3::hash(scratch).as_bytes();
        scratch.clear();
        terminal_codec::encode_machine_for_digest(machine, scratch).ok()?;
        Some(MachineKey {
            abi_hash,
            content_sha256: Sha256::digest(scratch),
        })
    };
    let machines: Vec<MachineKey> = if count >= 64 && worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        module
            .machines
            .par_iter()
            .enumerate()
            .map_init(Vec::new, |scratch, (position, machine)| {
                hash_machine(scratch, position, machine)
            })
            .collect::<Option<Vec<_>>>()?
    } else {
        let mut out = Vec::with_capacity(count);
        for (position, machine) in module.machines.iter().enumerate() {
            out.push(hash_machine(&mut bytes, position, machine)?);
        }
        out
    };
    let mut abi_rev = vec![Vec::new(); count];
    let mut body_rev = vec![Vec::new(); count];
    for (position, machine) in module.machines.iter().enumerate() {
        let caller = u32::try_from(position).ok()?;
        let tables = checking.machines.get(machine.id)?;
        for call in machine.module_invocations() {
            abi_rev.get_mut(slot(call.inputs.callee)?)?.push(caller);
        }
        for guarantee in &tables.realized_guarantees {
            abi_rev.get_mut(slot(guarantee.callee)?)?.push(caller);
        }
        for equation in &tables.applied_operations {
            body_rev.get_mut(slot(equation.callee)?)?.push(caller);
        }
        for invocation in tables.invocations.values() {
            match invocation.callee {
                super::Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(
                    callee,
                )) => abi_rev.get_mut(slot(callee)?)?.push(caller),
                super::Callee::Declared(semantic_vocabulary::TargetMachineCallable::Boundary(
                    _,
                )) => continue,
                super::Callee::Selected { .. } => return None,
            }
        }
    }
    for callers in abi_rev.iter_mut().chain(&mut body_rev) {
        callers.dedup();
    }
    Some(ProofIndex {
        compiler_binary_identity,
        declarations_digest,
        machines,
        abi_rev,
        body_rev,
    })
}

fn dirty(current: &ProofIndex, prior: &ProofIndex) -> Option<Vec<bool>> {
    let count = current.machines.len();
    if prior.compiler_binary_identity != current.compiler_binary_identity
        || prior.declarations_digest != current.declarations_digest
        || prior.machines.len() != count
    {
        return None;
    }
    let mut dirty = vec![false; count];
    let mut queue = Vec::new();
    let mark = |position: usize, dirty: &mut [bool], queue: &mut Vec<usize>| {
        if !std::mem::replace(dirty.get_mut(position)?, true) {
            queue.push(position);
        }
        Some(())
    };
    for (position, (now, old)) in current.machines.iter().zip(&prior.machines).enumerate() {
        if now != old {
            mark(position, &mut dirty, &mut queue)?;
        }
        if now.abi_hash != old.abi_hash {
            for &caller in current
                .abi_rev
                .get(position)?
                .iter()
                .chain(prior.abi_rev.get(position)?)
            {
                mark(caller as usize, &mut dirty, &mut queue)?;
            }
        }
    }
    // A body reader can itself be read. Its unchanged ABI cuts the other edge.
    while let Some(position) = queue.pop() {
        for &caller in current
            .body_rev
            .get(position)?
            .iter()
            .chain(prior.body_rev.get(position)?)
        {
            mark(caller as usize, &mut dirty, &mut queue)?;
        }
    }
    Some(dirty)
}

enum BatchPhase<'a> {
    PassOne {
        session: &'a ProofSession,
        index: ProofIndex,
    },
    PassTwo,
}

pub(super) struct Batch<'a> {
    phase: BatchPhase<'a>,
    pub machines: Vec<Arc<MachineProofs>>,
}

/// Remove only `ObligationId`s that carry multiple distinct component goals so
/// Section 6 keeps strictly increasing obligation IDs without discarding the
/// rest of the machine's verified certificates.
fn retain_unique_obligation_seals(records: &mut Vec<ObligationEvidenceSeal>) {
    records.sort_unstable_by_key(|seal| seal.obligation);
    records.dedup();
    if !records
        .windows(2)
        .any(|pair| pair[0].obligation == pair[1].obligation)
    {
        return;
    }
    let mut write_index = 0usize;
    let mut read_index = 0usize;
    while read_index < records.len() {
        let obligation = records[read_index].obligation;
        let mut group_end = read_index + 1;
        while group_end < records.len() && records[group_end].obligation == obligation {
            group_end += 1;
        }
        if group_end - read_index == 1 {
            if write_index != read_index {
                records.swap(write_index, read_index);
            }
            write_index += 1;
        }
        read_index = group_end;
    }
    records.truncate(write_index);
}

impl<'a> Batch<'a> {
    pub fn prepare_pass_one(
        session: &'a ProofSession,
        module: &terminal_psi::TerminalModule,
        checking: &terminal_check_tables::CheckTables,
        activity: &crate::ProofSearchActivity,
    ) -> Option<Self> {
        if activity.mode() == crate::AutomaticDischargeMode::FloorOnly {
            return None;
        }
        let index = index(
            session.compiler_binary_identity,
            module,
            checking,
            activity.index_expansion_terms(),
        )?;
        let prior = session
            .prior
            .as_ref()
            .filter(|prior| prior.evidence.len() == index.machines.len());
        let dirty = prior.and_then(|prior| dirty(&index, &prior.index));
        let clean_mask: Option<Arc<[bool]>> = dirty
            .as_ref()
            .map(|mask| mask.iter().map(|&is_dirty| !is_dirty).collect());
        session.set_pass_one_clean(clean_mask);
        let machines = (0..index.machines.len())
            .map(|position| {
                let clean = dirty.as_ref().is_some_and(|mask| !mask[position]);
                Arc::new(MachineProofs {
                    position,
                    prior: prior.filter(|_| clean).cloned(),
                    prior_post_opt: None,
                    output: Mutex::default(),
                    searched: AtomicBool::new(!clean),
                    pass_reused: AtomicBool::new(false),
                    hits: AtomicUsize::new(0),
                    record_output: true,
                })
            })
            .collect();
        Some(Self {
            phase: BatchPhase::PassOne { session, index },
            machines,
        })
    }

    /// Pass 2 checks the post-optimization closure using Pass 1's accepted
    /// certificates in memory plus (for Pass 1-clean machines) the prior `.psi`
    /// artifact's lazy Section 4 post-optimization seals (`PSIOEVD\0`).
    /// Every candidate still passes full goal, live-premise, and proof-kernel
    /// verification; Section 6 keeps Pass 1's unoptimized index and seals.
    pub fn prepare_pass_two(
        session: &'a ProofSession,
        module: &terminal_psi::TerminalModule,
        activity: &crate::ProofSearchActivity,
    ) -> Option<Self> {
        if activity.mode() == crate::AutomaticDischargeMode::FloorOnly {
            return None;
        }
        let pass_one = session.pass_one_output()?;
        if pass_one.evidence.len() != module.machines.len() {
            return None;
        }
        let prior_clean = session.pass_one_clean();
        let prior_artifact = session
            .prior
            .as_ref()
            .filter(|prior| prior.index.machines.len() == module.machines.len());
        let machines = (0..module.machines.len())
            .map(|position| {
                let clean = prior_clean
                    .as_ref()
                    .is_some_and(|mask| mask.get(position) == Some(&true));
                Arc::new(MachineProofs {
                    position,
                    prior: Some(Arc::clone(&pass_one)),
                    prior_post_opt: prior_artifact.filter(|_| clean).cloned(),
                    output: Mutex::default(),
                    searched: AtomicBool::new(false),
                    pass_reused: AtomicBool::new(false),
                    hits: AtomicUsize::new(0),
                    record_output: false,
                })
            })
            .collect();
        Some(Self {
            phase: BatchPhase::PassTwo,
            machines,
        })
    }

    pub fn finish(self) -> (usize, usize) {
        let mut reused = 0;
        let mut hits = 0;
        match self.phase {
            BatchPhase::PassOne { session, index } => {
                let mut evidence = Vec::with_capacity(self.machines.len());
                for machine in self.machines {
                    let Ok(mut output) = machine.output.lock() else {
                        return (0, 0);
                    };
                    let mut records = std::mem::take(&mut *output);
                    retain_unique_obligation_seals(&mut records);
                    if !machine.pass_reused() && !machine.rechecked() {
                        reused += 1;
                    }
                    hits += machine.hits.load(Ordering::Relaxed);
                    evidence.push(records);
                }
                if let Ok(mut output) = session.output.lock() {
                    *output = Some(Arc::new(ProofLedger::new(index, evidence)));
                }
            }
            BatchPhase::PassTwo => {
                for machine in self.machines {
                    if !machine.pass_reused() && !machine.rechecked() {
                        reused += 1;
                    }
                    hits += machine.hits.load(Ordering::Relaxed);
                }
            }
        }
        (reused, hits)
    }
}

pub(super) struct MachineProofs {
    position: usize,
    prior: Option<Arc<ProofLedger>>,
    prior_post_opt: Option<Arc<ProofLedger>>,
    output: Mutex<Vec<ObligationEvidenceSeal>>,
    searched: AtomicBool,
    pass_reused: AtomicBool,
    hits: AtomicUsize,
    record_output: bool,
}

impl MachineProofs {
    pub fn rechecked(&self) -> bool {
        self.searched.load(Ordering::Relaxed)
    }

    pub fn pass_reused(&self) -> bool {
        self.pass_reused.load(Ordering::Relaxed)
    }

    pub fn mark_pass_reused(&self) {
        self.pass_reused.store(true, Ordering::Relaxed);
    }

    pub fn records_output(&self) -> bool {
        self.record_output
    }

    pub fn search(&self) {
        self.searched.store(true, Ordering::Relaxed);
    }

    pub fn record_seal(&self, seal: ObligationEvidenceSeal) {
        if !self.record_output {
            return;
        }
        if let Ok(mut output) = self.output.lock() {
            output.push(seal);
        }
    }

    pub fn record_seal_replacing(&self, seal: ObligationEvidenceSeal) {
        if !self.record_output {
            return;
        }
        if let Ok(mut output) = self.output.lock() {
            if let Some(existing) = output
                .iter_mut()
                .rev()
                .find(|existing| existing.obligation == seal.obligation)
            {
                *existing = seal;
            } else {
                output.push(seal);
            }
        }
    }

    pub fn record(
        &self,
        machine: MachineId,
        obligation: ObligationId,
        goal: &Proposition,
        assumptions: &[Proposition],
        axioms: &[Proposition],
        proof: &proof_admission::ProofEvidenceEnvelope,
    ) {
        if !self.record_output {
            return;
        }
        if let Ok(seal) =
            ObligationEvidenceSeal::seal(machine, obligation, goal, assumptions, axioms, proof)
        {
            self.record_seal(seal);
        }
    }

    pub fn candidate(
        &self,
        machine: MachineId,
        obligation: ObligationId,
        goal: &Proposition,
    ) -> Option<&ObligationEvidenceSeal> {
        let records = self.prior.as_ref()?.evidence.get(self.position)?;
        let seal = records.get(
            records
                .binary_search_by_key(&obligation, |seal| seal.obligation)
                .ok()?,
        )?;
        (seal.machine == machine && seal.goal_matches(goal).ok() == Some(true)).then_some(seal)
    }

    /// Look up a post-optimization candidate seal from the prior `.psi`
    /// artifact's Section 4 (`PSIOEVD\0`) for a Pass 1-clean machine.
    pub fn candidate_post_opt(
        &self,
        machine: MachineId,
        obligation: ObligationId,
        goal: &Proposition,
    ) -> Option<&ObligationEvidenceSeal> {
        let records = self
            .prior_post_opt
            .as_ref()?
            .publication_evidence(self.position)?;
        let seal = records.get(
            records
                .binary_search_by_key(&obligation, |seal| seal.obligation)
                .ok()?,
        )?;
        (seal.machine == machine && seal.goal_matches(goal).ok() == Some(true)).then_some(seal)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn verify_candidate(
        &self,
        context: &PropositionContext,
        machine: MachineId,
        obligation: ObligationId,
        goal: &Proposition,
        seal: &ObligationEvidenceSeal,
        live: Option<&Hypotheses<&Proposition>>,
        shared_knowledge: Option<&super::knowledge_index::SharedKnowledgeIndex>,
        seal_mode: super::goals::EvidenceMode,
        verified: Option<&super::VerifiedGoalTable>,
        replace_arrival: bool,
    ) -> Option<super::Discharged> {
        if seal.machine != machine || seal.goal_matches(goal).ok() != Some(true) {
            return None;
        }
        let parts = seal.decode_parts().ok()?;
        let needs_rows = matches!(
            seal_mode,
            super::goals::EvidenceMode::CollectionRequirement
                | super::goals::EvidenceMode::Retained
        );
        // Names in a certificate are untrusted. Resolve each premise in its original
        // role at the current program point before invoking the same kernel as search.
        let mut assumption_rows = Vec::new();
        let mut axiom_rows = Vec::new();
        match live {
            None => {
                if !parts.assumptions.is_empty() || !parts.axioms.is_empty() {
                    return None;
                }
            }
            Some(live) => {
                let (resolved_assumptions, resolved_axioms) =
                    super::goals::resolve_hypothesis_rows_for_certificate(
                        shared_knowledge,
                        &parts.assumptions,
                        &parts.axioms,
                        live,
                        needs_rows,
                    )?;
                assumption_rows = resolved_assumptions;
                axiom_rows = resolved_axioms;
            }
        }
        let observed_axioms =
            super::knowledge_index::formed_observation_axioms(goal, &parts.axioms);
        artifacts::compile_timings::counters::record_kernel_verification();
        #[cfg(feature = "publication-profile")]
        let _sample =
            crate::reports::profile::VERIFY.start(parts.assumptions.len() + observed_axioms.len());
        let route = proof_admission::verify_proof_evidence_borrowed(
            context,
            goal,
            &parts.assumptions,
            &observed_axioms,
            parts.proof_evidence.as_ref(),
        )
        .ok()?;
        let discharged = match seal_mode {
            super::goals::EvidenceMode::None => super::Discharged::Verified,
            super::goals::EvidenceMode::OperationSafety => match observed_axioms {
                std::borrow::Cow::Borrowed(_) => {
                    super::Discharged::OperationSeal(Arc::new(seal.clone()))
                }
                std::borrow::Cow::Owned(observed) => {
                    let publication_seal = ObligationEvidenceSeal::seal(
                        machine,
                        obligation,
                        goal,
                        &parts.assumptions,
                        &observed,
                        &parts.proof_evidence,
                    )
                    .ok()?;
                    super::Discharged::OperationSeal(Arc::new(publication_seal))
                }
            },
            super::goals::EvidenceMode::CollectionRequirement
            | super::goals::EvidenceMode::Retained => {
                let evidence = super::Evidence {
                    goal: goal.clone(),
                    assumptions: Arc::from(assumption_rows),
                    axioms: Arc::from(axiom_rows),
                    proof_evidence: parts.proof_evidence,
                    fact: proof_admission::AcceptedFact {
                        obligation,
                        proposition: goal.clone(),
                        route,
                    },
                };
                super::Discharged::ProofEvidence(Arc::new(evidence))
            }
        };
        if let Some(verified) = verified {
            verified.insert(goal.clone(), parts.assumptions, parts.axioms);
        }
        if self.record_output {
            if replace_arrival {
                self.record_seal_replacing(seal.clone());
            } else {
                self.record_seal(seal.clone());
            }
        }
        self.hits.fetch_add(1, Ordering::Relaxed);
        Some(discharged)
    }

    /// Pass 2 fallback: when an optimization simplified a premise (such as
    /// branch polarity inversion), graft live Pass 2 conclusions into Pass 1's
    /// proof tree and verify the rewritten proof through the same proof kernel.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_grafted_candidate(
        &self,
        context: &PropositionContext,
        machine: MachineId,
        obligation: ObligationId,
        goal: &Proposition,
        seal: &ObligationEvidenceSeal,
        live: &Hypotheses<&Proposition>,
        shared_knowledge: Option<&super::knowledge_index::SharedKnowledgeIndex>,
        seal_mode: super::goals::EvidenceMode,
        verified: Option<&super::VerifiedGoalTable>,
    ) -> Option<super::Discharged> {
        if self.record_output
            || seal.machine != machine
            || seal.goal_matches(goal).ok() != Some(true)
        {
            return None;
        }
        let parts = seal.decode_parts().ok()?;
        let needs_rows = matches!(
            seal_mode,
            super::goals::EvidenceMode::CollectionRequirement
                | super::goals::EvidenceMode::Retained
        );
        let grafted = super::verification::graft_live_subproofs(
            &parts.assumptions,
            &parts.axioms,
            &parts.proof_evidence,
            live,
            shared_knowledge,
            needs_rows,
        )?;
        let observed_axioms =
            super::knowledge_index::formed_observation_axioms(goal, &grafted.axioms);
        artifacts::compile_timings::counters::record_kernel_verification();
        #[cfg(feature = "publication-profile")]
        let _sample = crate::reports::profile::VERIFY
            .start(grafted.assumptions.len() + observed_axioms.len());
        let route = proof_admission::verify_proof_evidence_borrowed(
            context,
            goal,
            &grafted.assumptions,
            &observed_axioms,
            grafted.proof_evidence.as_ref(),
        )
        .ok()?;
        let discharged = match seal_mode {
            super::goals::EvidenceMode::None => super::Discharged::Verified,
            super::goals::EvidenceMode::OperationSafety => {
                let publication_seal = ObligationEvidenceSeal::seal(
                    machine,
                    obligation,
                    goal,
                    &grafted.assumptions,
                    &observed_axioms,
                    &grafted.proof_evidence,
                )
                .ok()?;
                super::Discharged::OperationSeal(Arc::new(publication_seal))
            }
            super::goals::EvidenceMode::CollectionRequirement
            | super::goals::EvidenceMode::Retained => {
                let evidence = super::Evidence {
                    goal: goal.clone(),
                    assumptions: Arc::from(grafted.assumption_rows),
                    axioms: Arc::from(grafted.axiom_rows),
                    proof_evidence: grafted.proof_evidence,
                    fact: proof_admission::AcceptedFact {
                        obligation,
                        proposition: goal.clone(),
                        route,
                    },
                };
                super::Discharged::ProofEvidence(Arc::new(evidence))
            }
        };
        if let Some(verified) = verified {
            verified.insert(goal.clone(), grafted.assumptions, grafted.axioms);
        }
        self.hits.fetch_add(1, Ordering::Relaxed);
        Some(discharged)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn graph() -> ProofIndex {
        ProofIndex {
            compiler_binary_identity: [1; 32],
            declarations_digest: [2; 32],
            machines: vec![
                MachineKey {
                    abi_hash: [3; 32],
                    content_sha256: [4; 32]
                };
                5
            ],
            abi_rev: vec![vec![1], vec![2], vec![], vec![], vec![]],
            body_rev: vec![vec![], vec![3], vec![], vec![4], vec![3]],
        }
    }

    #[test]
    fn body_readers_follow_transitive_changes_but_abi_callers_stop_at_the_next_header() {
        let prior = graph();
        let mut current = prior.clone();
        current.machines[0].content_sha256[0] ^= 1;
        assert_eq!(
            dirty(&current, &prior).unwrap(),
            [true, false, false, false, false]
        );
        current.machines[0].abi_hash[0] ^= 1;
        assert_eq!(
            dirty(&current, &prior).unwrap(),
            [true, true, false, true, true]
        );
        current.body_rev[1].clear();
        assert_eq!(
            dirty(&current, &prior).unwrap(),
            [true, true, false, true, true]
        );
    }

    #[test]
    fn incompatible_producer_declarations_or_roster_reject_the_whole_prior() {
        let prior = graph();
        let mut current = prior.clone();
        current.compiler_binary_identity[0] ^= 1;
        assert!(dirty(&current, &prior).is_none());
        current = prior.clone();
        current.declarations_digest[0] ^= 1;
        assert!(dirty(&current, &prior).is_none());
        current = prior.clone();
        current.machines.pop();
        assert!(dirty(&current, &prior).is_none());
    }

    #[test]
    fn retain_unique_obligation_seals_drops_only_colliding_obligations() {
        let machine = MachineId::new(1).unwrap();
        let make_seal = |raw_obligation: u64, goal: Proposition| {
            let obligation = ObligationId::new(raw_obligation).unwrap();
            let envelope = proof_admission::ProofEvidenceEnvelope {
                identity: semantic_vocabulary::EvidenceIdentity::new(raw_obligation).unwrap(),
                proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
                proof: terminal_psi::ProofNode {
                    conclusion: goal.clone(),
                    rule: terminal_psi::ProofRule::Primitive(
                        terminal_psi::PrimitiveJudgment::Truth,
                    ),
                },
            };
            ObligationEvidenceSeal::seal(machine, obligation, &goal, &[], &[], &envelope).unwrap()
        };
        let mut records = vec![
            make_seal(3, Proposition::Truth),
            make_seal(2, Proposition::Truth),
            make_seal(1, Proposition::Truth),
            make_seal(2, Proposition::Falsehood),
        ];
        retain_unique_obligation_seals(&mut records);
        let retained_ids: Vec<u64> = records.iter().map(|seal| seal.obligation.get()).collect();
        assert_eq!(retained_ids, vec![1, 3]);
    }

    #[test]
    fn graft_live_subproofs_rewrites_boolean_polarity_transport_and_fails_closed() {
        use arena::NumericId;
        use semantic_vocabulary::{
            EvidenceIdentity, IntegerSign, IntegerType, ScalarTerm, ScalarType, ValueId,
        };
        use terminal_check_tables::KnowledgeId;
        use terminal_psi::{ProofEvidenceEnvelope, ProofSystemMarker};

        let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let bool_type = ScalarType::Boolean;
        let left_id = ValueId::new(1).unwrap();
        let right_id = ValueId::new(2).unwrap();
        let cmp_id = ValueId::new(8).unwrap();
        let const_id = ValueId::new(9).unwrap();
        let neg_id = ValueId::new(10).unwrap();
        let context = PropositionContext::from_value_types([
            (left_id, u64_type),
            (right_id, u64_type),
            (cmp_id, bool_type),
            (const_id, bool_type),
            (neg_id, bool_type),
        ])
        .unwrap();

        let left_term = ScalarTerm::value(left_id, u64_type);
        let right_term = ScalarTerm::value(right_id, u64_type);
        let cmp_term = ScalarTerm::value(cmp_id, bool_type);
        let const_term = ScalarTerm::value(const_id, bool_type);
        let neg_term = ScalarTerm::value(neg_id, bool_type);

        let goal = Proposition::LessThan(left_term.clone(), right_term.clone());
        let pass_one_branch = Proposition::Equal(neg_term.clone(), ScalarTerm::Boolean(false));
        let pass_one_neg_def = Proposition::Equal(
            neg_term.clone(),
            ScalarTerm::BooleanEqual {
                left: Box::new(cmp_term.clone()),
                right: Box::new(const_term.clone()),
            },
        );
        let pass_one_const_def = Proposition::Equal(const_term.clone(), ScalarTerm::Boolean(false));
        let pass_one_cmp_def = Proposition::Equal(
            cmp_term.clone(),
            ScalarTerm::IntegerLessThan {
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                left: Box::new(left_term),
                right: Box::new(right_term),
            },
        );

        let pass_one_assumptions = vec![pass_one_branch];
        let pass_one_axioms = vec![
            pass_one_neg_def,
            pass_one_const_def,
            pass_one_cmp_def.clone(),
        ];
        // Ask the real Pass 1 prover to build the proof tree over the negated
        // branch assumption so we test the exact shape Pass 1 produces.
        let value_types = [
            u64_type, u64_type, bool_type, bool_type, bool_type, bool_type, bool_type, bool_type,
            bool_type, bool_type,
        ];
        let mut activity = crate::ProofSearchActivity::default();
        let mut prover = crate::proofs::prove::Prover::from_slice(
            &context,
            crate::proofs::prove::PropositionSlice::Contiguous(&pass_one_assumptions),
            &pass_one_axioms,
            value_types.as_slice(),
            &mut activity,
        );
        let proved_tree = prover
            .prove(&goal)
            .expect("Pass 1 prover should derive left < right from negated branch");
        let pass_one_proof = ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(1).unwrap(),
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof: proved_tree,
        };
        assert!(
            proof_admission::verify_proof_evidence_borrowed(
                &context,
                &goal,
                &pass_one_assumptions,
                &pass_one_axioms,
                pass_one_proof.as_ref(),
            )
            .is_ok()
        );

        // Pass 2 inverted the branch to `cmp == true` and folded away `neg_def`.
        let pass_two_branch_true = Proposition::Equal(cmp_term.clone(), ScalarTerm::Boolean(true));
        let live_pass_two = Hypotheses {
            assumption_rows: vec![KnowledgeId::new(1).unwrap()],
            axiom_rows: vec![KnowledgeId::new(2).unwrap()],
            assumptions: vec![&pass_two_branch_true],
            axioms: vec![pass_one_cmp_def.clone()],
        };
        let grafted = super::super::verification::graft_live_subproofs(
            &pass_one_assumptions,
            &pass_one_axioms,
            &pass_one_proof,
            &live_pass_two,
            None,
            true,
        )
        .expect("polarity-inverted Pass 1 transport should graft onto live Pass 2 assumption");
        assert!(
            proof_admission::verify_proof_evidence_borrowed(
                &context,
                &goal,
                &grafted.assumptions,
                &grafted.axioms,
                grafted.proof_evidence.as_ref(),
            )
            .is_ok()
        );
        assert_eq!(grafted.assumption_rows, vec![KnowledgeId::new(1).unwrap()]);
        assert_eq!(grafted.axiom_rows, vec![KnowledgeId::new(2).unwrap()]);

        // Opposite polarity in Pass 2 must fail closed and never accept the goal.
        let pass_two_branch_false = Proposition::Equal(cmp_term, ScalarTerm::Boolean(false));
        let wrong_polarity_live = Hypotheses {
            assumption_rows: vec![KnowledgeId::new(1).unwrap()],
            axiom_rows: vec![KnowledgeId::new(2).unwrap()],
            assumptions: vec![&pass_two_branch_false],
            axioms: vec![pass_one_cmp_def],
        };
        assert!(
            super::super::verification::graft_live_subproofs(
                &pass_one_assumptions,
                &pass_one_axioms,
                &pass_one_proof,
                &wrong_polarity_live,
                None,
                false,
            )
            .is_none()
        );
    }
}
