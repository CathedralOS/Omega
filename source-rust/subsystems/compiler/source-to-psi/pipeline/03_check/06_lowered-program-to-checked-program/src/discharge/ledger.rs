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
    output: Mutex<Option<ProofLedger>>,
}

impl ProofSession {
    pub fn new(compiler_binary_identity: [u8; 32], prior: Option<Arc<ProofLedger>>) -> Self {
        Self {
            compiler_binary_identity,
            prior,
            output: Mutex::default(),
        }
    }

    pub fn take_output(&self) -> Option<ProofLedger> {
        self.output.lock().ok()?.take()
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
    let mut machines = Vec::with_capacity(count);
    let mut abi_rev = vec![Vec::new(); count];
    let mut body_rev = vec![Vec::new(); count];
    for (position, machine) in module.machines.iter().enumerate() {
        if slot(machine.id)? != position {
            return None;
        }
        let caller = u32::try_from(position).ok()?;
        bytes.clear();
        // The nominal selection commitment includes the enclosing source package
        // digest. The digest encoder masks it to `[1; 32]` directly; the
        // structural contract below already includes its proof inputs.
        terminal_codec::encode_machine_header_for_digest(machine, &mut bytes).ok()?;
        let abi_hash = *blake3::hash(&bytes).as_bytes();
        bytes.clear();
        terminal_codec::encode_machine_for_digest(machine, &mut bytes).ok()?;
        machines.push(MachineKey {
            abi_hash,
            content_sha256: Sha256::digest(&bytes),
        });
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

pub(super) struct Batch<'a> {
    session: &'a ProofSession,
    index: ProofIndex,
    pub machines: Vec<Arc<MachineProofs>>,
}

impl<'a> Batch<'a> {
    pub fn prepare(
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
        let machines = (0..index.machines.len())
            .map(|position| {
                let clean = dirty.as_ref().is_some_and(|mask| !mask[position]);
                Arc::new(MachineProofs {
                    position,
                    prior: prior.filter(|_| clean).cloned(),
                    output: Mutex::default(),
                    searched: AtomicBool::new(!clean),
                    hits: AtomicUsize::new(0),
                })
            })
            .collect();
        Some(Self {
            session,
            index,
            machines,
        })
    }

    pub fn finish(self) -> (usize, usize) {
        let mut reused = 0;
        let mut hits = 0;
        let mut evidence = Vec::with_capacity(self.machines.len());
        for machine in self.machines {
            let Ok(mut output) = machine.output.lock() else {
                return (0, 0);
            };
            output.sort_unstable_by_key(|seal| seal.obligation);
            // Multiple component goals for one obligation cannot share a single certificate.
            let mut records = std::mem::take(&mut *output);
            if records
                .windows(2)
                .any(|pair| pair[0].obligation == pair[1].obligation)
            {
                records.clear();
            }
            if !machine.rechecked() {
                reused += 1;
            }
            hits += machine.hits.load(Ordering::Relaxed);
            evidence.push(records);
        }
        if let Ok(mut output) = self.session.output.lock() {
            *output = Some(ProofLedger {
                index: self.index,
                evidence,
            });
        }
        (reused, hits)
    }
}

pub(super) struct MachineProofs {
    position: usize,
    prior: Option<Arc<ProofLedger>>,
    output: Mutex<Vec<ObligationEvidenceSeal>>,
    searched: AtomicBool,
    hits: AtomicUsize,
}

impl MachineProofs {
    pub fn rechecked(&self) -> bool {
        self.searched.load(Ordering::Relaxed)
    }

    pub fn search(&self) {
        self.searched.store(true, Ordering::Relaxed);
    }

    pub fn record_seal(&self, seal: ObligationEvidenceSeal) {
        if let Ok(mut output) = self.output.lock() {
            output.push(seal);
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
        if let Ok(seal) = ObligationEvidenceSeal::seal(
            machine,
            obligation,
            goal.clone(),
            assumptions.to_vec(),
            axioms.to_vec(),
            proof.clone(),
        ) {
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
        (seal.machine == machine && seal.goal == *goal).then_some(seal)
    }

    pub fn verify_candidate(
        &self,
        context: &PropositionContext,
        machine: MachineId,
        obligation: ObligationId,
        goal: &Proposition,
        seal: &ObligationEvidenceSeal,
        live: Option<&Hypotheses<&Proposition>>,
        seal_mode: super::goals::EvidenceMode,
        verified: Option<&super::VerifiedGoalTable>,
    ) -> Option<super::Discharged> {
        if seal.machine != machine || seal.goal != *goal {
            return None;
        }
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
                if !seal.assumptions.is_empty() || !seal.axioms.is_empty() {
                    return None;
                }
            }
            Some(live) => {
                if needs_rows {
                    assumption_rows.reserve(seal.assumptions.len());
                    axiom_rows.reserve(seal.axioms.len());
                }
                for wanted in &seal.assumptions {
                    let position = live
                        .assumptions
                        .iter()
                        .position(|&present| present == wanted)?;
                    let row = live.assumption_rows.get(position).copied()?;
                    if needs_rows {
                        assumption_rows.push(row);
                    }
                }
                for wanted in &seal.axioms {
                    let position = live.axioms.iter().position(|present| present == wanted)?;
                    let row = live.axiom_rows.get(position).copied()?;
                    if needs_rows {
                        axiom_rows.push(row);
                    }
                }
            }
        }
        let observed_axioms = super::knowledge_index::formed_observation_axioms(goal, &seal.axioms);
        artifacts::compile_timings::counters::record_kernel_verification();
        #[cfg(feature = "publication-profile")]
        let _sample =
            crate::reports::profile::VERIFY.start(seal.assumptions.len() + observed_axioms.len());
        let route = proof_admission::verify_proof_evidence_borrowed(
            context,
            goal,
            &seal.assumptions,
            &observed_axioms,
            seal.proof_evidence.as_ref(),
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
                        goal.clone(),
                        seal.assumptions.clone(),
                        observed,
                        seal.proof_evidence.clone(),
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
                    proof_evidence: seal.proof_evidence.clone(),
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
            verified.insert(goal.clone(), seal.assumptions.clone(), seal.axioms.clone());
        }
        self.output.lock().ok()?.push(seal.clone());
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
}
