//! Match proof candidates from an explicit Psi product or a verified shipped
//! stdlib `.psi` artifact. A match selects a certificate for kernel
//! verification, never an unchecked machine verdict.
use super::{Hypotheses, ObligationEvidenceSeal};
use semantic_vocabulary::{MachineId, ObligationId, Proposition, PropositionContext};
use std::sync::{
    Arc, Mutex, OnceLock,
    atomic::{AtomicBool, AtomicUsize, Ordering},
};
use terminal_codec::proof_ledger::{MachineKey, MappedStdlibLedger, ProofIndex, ProofLedger};
use wire::crypto::{blake3, sha256::Sha256};

const MACHINE_IDENTITY_DOMAIN: &[u8] = b"omega-psi-machine-identity-v1\0";

/// A nominal identity can appear in several packages or multiple times within
/// one package (for example, nested machines with the same local name).
/// Keep every span in ledger order. Only the live checker can select a proof.
type StdlibIndex = Arc<[([u8; 32], Arc<MappedStdlibLedger>, usize)]>;

struct StdlibCandidates {
    index: StdlibIndex,
    range: std::ops::Range<usize>,
}

impl StdlibCandidates {
    fn decode(&self) -> Vec<ObligationEvidenceSeal> {
        if let [(_, ledger, slot)] = &self.index[self.range.clone()] {
            return ledger.decode_machine_seals(*slot).unwrap_or_default();
        }
        let mut seals = Vec::new();
        for (_, ledger, slot) in &self.index[self.range.clone()] {
            if let Some(mut records) = ledger.decode_machine_seals(*slot) {
                seals.append(&mut records);
            }
        }
        seals.sort_by_key(|seal| seal.obligation);
        seals
    }
}

pub struct ProofSession {
    compiler_binary_identity: [u8; 32],
    source_digest: [u8; 32], // Zero except when emitting an explicit shipped stdlib artifact.
    prior: Option<Arc<ProofLedger>>,
    stdlib_index: StdlibIndex,
    record_output: bool, // `false` only for read-only shipped stdlib reuse sessions.
    pass_one_clean: Mutex<Option<Arc<[bool]>>>,
    output: Mutex<Option<Arc<ProofLedger>>>,
}

impl ProofSession {
    pub fn new(compiler_binary_identity: [u8; 32], prior: Option<Arc<ProofLedger>>) -> Self {
        Self {
            compiler_binary_identity,
            source_digest: [0; 32],
            prior,
            stdlib_index: Arc::from([]),
            record_output: true,
            pass_one_clean: Mutex::default(),
            output: Mutex::default(),
        }
    }

    /// Binds a live source digest into the emitted `ProofLedger` header (used
    /// only when emitting explicit shipped stdlib Format 330 artifacts).
    pub fn with_source_digest(mut self, source_digest: [u8; 32]) -> Self {
        self.source_digest = source_digest;
        self
    }

    /// Attaches verified shipped stdlib ledgers for cross-program candidate
    /// lookup while still emitting this invocation's own ledger.
    pub fn with_stdlib_ledgers(mut self, stdlib_ledgers: Vec<Arc<MappedStdlibLedger>>) -> Self {
        self.stdlib_index = build_stdlib_index(self.compiler_binary_identity, stdlib_ledgers);
        self
    }

    /// A read-only session backed only by verified shipped stdlib ledgers. It
    /// records no output ledger, so ordinary builds never hash or retain seals.
    pub fn for_stdlib_reuse(
        compiler_binary_identity: [u8; 32],
        stdlib_ledgers: Vec<Arc<MappedStdlibLedger>>,
    ) -> Self {
        Self {
            record_output: false,
            ..Self::new(compiler_binary_identity, None).with_stdlib_ledgers(stdlib_ledgers)
        }
    }

    pub fn has_stdlib_ledgers(&self) -> bool {
        !self.stdlib_index.is_empty()
    }

    fn lookup_stdlib(&self, identity_hash: [u8; 32]) -> Option<StdlibCandidates> {
        let index = &self.stdlib_index;
        if index.is_empty() || identity_hash == [0; 32] {
            return None;
        }
        let start = index.partition_point(|entry| entry.0 < identity_hash);
        let count = index[start..].partition_point(|entry| entry.0 == identity_hash);
        (count != 0).then(|| StdlibCandidates {
            index: Arc::clone(index),
            range: start..start + count,
        })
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

fn build_stdlib_index(
    expected_compiler: [u8; 32],
    raw_ledgers: Vec<Arc<MappedStdlibLedger>>,
) -> StdlibIndex {
    let mut entries = Vec::new();
    for ledger in raw_ledgers {
        if ledger.compiler_binary_identity() != expected_compiler
            || ledger.source_digest() == [0; 32]
        {
            continue;
        }
        for (slot, span) in ledger.machines().iter().enumerate() {
            if span.identity_hash != [0; 32] && span.seal_count != 0 {
                entries.push((span.identity_hash, Arc::clone(&ledger), slot));
            }
        }
    }
    entries.sort_by_key(|entry| entry.0);
    entries.into()
}

fn slot(machine: MachineId) -> Option<usize> {
    usize::try_from(machine.get().checked_sub(1)?).ok()
}

/// Canonical BLAKE3 over a machine's nominal declaration and state identity
/// (plus specialization commitment). Zero means the machine has no stable
/// cross-program identity and never matches a shipped stdlib entry.
pub(crate) fn machine_identity_hash(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
) -> [u8; 32] {
    let Some(declaration) = machine.contract.declaration.as_ref() else {
        return [0; 32];
    };
    let Some(machine_text) = module.identities.text(declaration.machine.identity()) else {
        return [0; 32];
    };
    let Some(state_text) = module.identities.text(declaration.state.identity()) else {
        return [0; 32];
    };
    if machine_text.is_empty() || state_text.is_empty() {
        return [0; 32];
    }
    let mut hasher = blake3::Hasher::new();
    hasher.update(MACHINE_IDENTITY_DOMAIN);
    hasher.update(&(machine_text.len() as u64).to_le_bytes());
    hasher.update(machine_text.as_bytes());
    hasher.update(&(state_text.len() as u64).to_le_bytes());
    hasher.update(state_text.as_bytes());
    match declaration.specialization.as_ref() {
        Some(specialization) => {
            hasher.update(&[1]);
            hasher.update(&specialization.commitment);
        }
        None => {
            hasher.update(&[0]);
        }
    }
    *hasher.finalize().as_bytes()
}

fn index(
    compiler_binary_identity: [u8; 32],
    source_digest: [u8; 32],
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
            identity_hash: machine_identity_hash(module, machine),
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
        source_digest,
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
        // `identity_hash` commits to the enclosing source package digest for
        // cross-program stdlib lookup; same-program reuse compares the
        // package-masked ABI and content digests so editing one machine does
        // not invalidate unchanged siblings in the same package.
        if now.abi_hash != old.abi_hash || now.content_sha256 != old.content_sha256 {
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
    /// Read-only shipped stdlib reuse: no index, no recorded output.
    StdlibOnly,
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
        if !session.record_output {
            if module.machines.len() != checking.machines.len() {
                return None;
            }
            return Self::prepare_stdlib_only(session, module);
        }
        let index = index(
            session.compiler_binary_identity,
            session.source_digest,
            module,
            checking,
            activity.index_expansion_terms(),
        )?;
        let prior = session
            .prior
            .as_ref()
            .filter(|prior| prior.machine_count() == index.machines.len());
        let dirty = prior.and_then(|prior| dirty(&index, &prior.index));
        let clean_mask: Option<Arc<[bool]>> = dirty
            .as_ref()
            .map(|mask| mask.iter().map(|&is_dirty| !is_dirty).collect());
        session.set_pass_one_clean(clean_mask);
        let machines = (0..index.machines.len())
            .map(|position| {
                let clean = dirty.as_ref().is_some_and(|mask| !mask[position]);
                let stdlib_prior = if clean {
                    None
                } else {
                    session.lookup_stdlib(index.machines[position].identity_hash)
                };
                let has_stdlib = stdlib_prior.is_some();
                Arc::new(MachineProofs {
                    position,
                    prior: prior.filter(|_| clean).cloned(),
                    prior_from_pass_one: false,
                    prior_seals: OnceLock::new(),
                    prior_post_opt: None,
                    stdlib_prior,
                    stdlib_seals: OnceLock::new(),
                    output: Mutex::default(),
                    sealed_output: Mutex::default(),
                    searched: AtomicBool::new(!clean && !has_stdlib),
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
        if !session.record_output {
            return Self::prepare_stdlib_only(session, module);
        }
        let pass_one = session.pass_one_output()?;
        if pass_one.machine_count() != module.machines.len() {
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
                    prior_from_pass_one: true,
                    prior_seals: OnceLock::new(),
                    prior_post_opt: prior_artifact.filter(|_| clean).cloned(),
                    stdlib_prior: module.machines.get(position).and_then(|machine| {
                        session.lookup_stdlib(machine_identity_hash(module, machine))
                    }),
                    stdlib_seals: OnceLock::new(),
                    output: Mutex::default(),
                    sealed_output: Mutex::default(),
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

    /// Both passes of a read-only shipped stdlib session match machines by
    /// canonical identity only. Every candidate still passes full goal,
    /// live-premise, and proof-kernel verification.
    fn prepare_stdlib_only(
        session: &'a ProofSession,
        module: &terminal_psi::TerminalModule,
    ) -> Option<Self> {
        if session.stdlib_index.is_empty() {
            return None;
        }
        let machines = module
            .machines
            .iter()
            .enumerate()
            .map(|(position, machine)| {
                let stdlib_prior = session.lookup_stdlib(machine_identity_hash(module, machine));
                let has_stdlib = stdlib_prior.is_some();
                Arc::new(MachineProofs {
                    position,
                    prior: None,
                    prior_from_pass_one: false,
                    prior_seals: OnceLock::new(),
                    prior_post_opt: None,
                    stdlib_prior,
                    stdlib_seals: OnceLock::new(),
                    output: Mutex::default(),
                    sealed_output: Mutex::default(),
                    searched: AtomicBool::new(!has_stdlib),
                    pass_reused: AtomicBool::new(false),
                    hits: AtomicUsize::new(0),
                    record_output: false,
                })
            })
            .collect();
        Some(Self {
            phase: BatchPhase::StdlibOnly,
            machines,
        })
    }

    /// Each machine belongs to one wave. Once its workers have joined, only
    /// the recorded output and accounting are needed by `finish`.
    pub(super) fn release_decoded_inputs(
        &mut self,
        machine: MachineId,
    ) -> Result<(), &'static str> {
        let owner = slot(machine)
            .and_then(|position| self.machines.get_mut(position))
            .ok_or("the completed machine has no proof ledger slot")?;
        let proofs = Arc::get_mut(owner).ok_or("a proof reader outlived its discharge wave")?;
        drop(proofs.prior_seals.take());
        drop(proofs.stdlib_seals.take());
        Ok(())
    }

    /// Per-pass diagnostics distinguish candidate matches from machines that
    /// actually used a certificate. A partial hit can still require search.
    pub fn report_stdlib_reuse(&self, pass: u8) {
        let mut candidates = 0usize;
        let mut multiple_rows = 0usize;
        let mut verified = 0usize;
        let mut searches = 0usize;
        for proofs in &self.machines {
            if proofs.prior.is_none()
                && let Some(rows) = &proofs.stdlib_prior
            {
                candidates += 1;
                multiple_rows += usize::from(rows.range.len() > 1);
                verified += usize::from(proofs.hits.load(Ordering::Relaxed) != 0);
                searches += usize::from(proofs.rechecked());
            }
        }
        if candidates != 0 {
            eprintln!(
                "[stdlib] pass={pass} candidates={candidates} multiple_rows={multiple_rows} with_verified_certificates={verified} required_search={searches}"
            );
        }
    }

    pub fn finish(self) -> (usize, usize) {
        let mut reused = 0;
        let mut hits = 0;
        match self.phase {
            BatchPhase::PassOne { session, mut index } => {
                let mut blobs = Vec::with_capacity(self.machines.len());
                for machine in self.machines {
                    let sealed = machine.take_sealed_output();
                    let Some(blob) = sealed else {
                        return (0, 0);
                    };
                    if machine.reused() {
                        reused += 1;
                    }
                    hits += machine.hits.load(Ordering::Relaxed);
                    blobs.push(blob);
                }
                if index.source_digest == [0; 32] {
                    // Nominal `identity_hash` is only read by `MappedStdlibLedger`
                    // (non-zero `source_digest`), so omit dead per-machine digests
                    // from ordinary modular `.psi` ledgers.
                    for machine in &mut index.machines {
                        machine.identity_hash = [0; 32];
                    }
                }
                if let Some(ledger) = ProofLedger::from_compressed_blobs(index, blobs)
                    && let Ok(mut output) = session.output.lock()
                {
                    *output = Some(Arc::new(ledger));
                }
            }
            BatchPhase::PassTwo | BatchPhase::StdlibOnly => {
                for machine in self.machines {
                    if machine.reused() {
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
    prior_from_pass_one: bool,
    prior_seals: OnceLock<Vec<ObligationEvidenceSeal>>, // Lazily decoded on first lookup from compressed prior `ProofLedger`.
    prior_post_opt: Option<Arc<ProofLedger>>,
    stdlib_prior: Option<StdlibCandidates>,
    stdlib_seals: OnceLock<Vec<ObligationEvidenceSeal>>, // Lazily decoded from the read-only `mmap` on first lookup.
    output: Mutex<Vec<ObligationEvidenceSeal>>,
    sealed_output: Mutex<Option<(u32, Vec<u8>)>>, // Compact compressed `PSIOEVD\0` blob sealed immediately when machine finishes Pass 1.
    searched: AtomicBool,
    pass_reused: AtomicBool,
    hits: AtomicUsize,
    record_output: bool,
}

impl MachineProofs {
    /// Compresses this machine's Pass 1 output seals into its compact
    /// `PSIOEVD\0` blob right after machine completion and releases all
    /// unpacked `ObligationEvidenceSeal`s so Pass 1 never accumulates
    /// whole-program unpacked seals across all machines.
    pub fn seal_machine_output(&self) {
        if !self.record_output {
            return;
        }
        let Ok(mut output) = self.output.lock() else {
            return;
        };
        let mut records = std::mem::take(&mut *output);
        drop(output);
        retain_unique_obligation_seals(&mut records);
        let blob = terminal_codec::proof_ledger::encode_machine_seals_blob(self.position, &records);
        drop(records);
        if let Ok(mut sealed) = self.sealed_output.lock() {
            *sealed = blob;
        }
    }

    fn take_sealed_output(&self) -> Option<(u32, Vec<u8>)> {
        if let Ok(mut sealed) = self.sealed_output.lock()
            && let Some(blob) = sealed.take()
        {
            return Some(blob);
        }
        let Ok(mut output) = self.output.lock() else {
            return None;
        };
        let mut records = std::mem::take(&mut *output);
        drop(output);
        retain_unique_obligation_seals(&mut records);
        terminal_codec::proof_ledger::encode_machine_seals_blob(self.position, &records)
    }
    pub fn rechecked(&self) -> bool {
        self.searched.load(Ordering::Relaxed)
    }

    fn reused(&self) -> bool {
        !self.pass_reused()
            && !self.rechecked()
            && (self.stdlib_prior.is_none()
                || self.prior.is_some()
                || self.hits.load(Ordering::Relaxed) != 0)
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
        let same_program = self.prior.as_ref().and_then(|prior| {
            let records = self.prior_seals.get_or_init(|| {
                prior
                    .decode_machine_seals(self.position)
                    .unwrap_or_default()
            });
            let seal = records.get(
                records
                    .binary_search_by_key(&obligation, |seal| seal.obligation)
                    .ok()?,
            )?;
            (seal.machine == machine && seal.goal_matches(goal).ok() == Some(true)).then_some(seal)
        });
        same_program.or_else(|| {
            self.stdlib_candidates(obligation)
                .find(|seal| seal.goal_matches(goal).ok() == Some(true))
        })
    }

    /// Prefer the same obligation ordinal. Specialization can shift that
    /// ordinal, so an exact goal in another slot is also a candidate.
    fn stdlib_candidates(
        &self,
        obligation: ObligationId,
    ) -> impl Iterator<Item = &ObligationEvidenceSeal> {
        let records = self.stdlib_prior.as_ref().map_or(&[][..], |candidates| {
            self.stdlib_seals
                .get_or_init(|| candidates.decode())
                .as_slice()
        });
        let start = records.partition_point(|seal| seal.obligation < obligation);
        let (earlier, rest) = records.split_at(start);
        let (exact, later) =
            rest.split_at(rest.partition_point(|seal| seal.obligation == obligation));
        exact.iter().chain(earlier).chain(later)
    }

    /// Whether `seal` is borrowed from this machine's decoded shipped stdlib seals.
    fn is_stdlib_seal(&self, seal: &ObligationEvidenceSeal) -> bool {
        self.stdlib_seals
            .get()
            .is_some_and(|records| records.as_ptr_range().contains(&std::ptr::from_ref(seal)))
    }

    /// Search assigns the live obligation number to the proof envelope too.
    /// A candidate at another ordinal must carry that same identity through
    /// kernel verification and both kinds of published evidence.
    fn bind_candidate<'seal>(
        &self,
        seal: &'seal ObligationEvidenceSeal,
        machine: MachineId,
        obligation: ObligationId,
        goal: &Proposition,
    ) -> Option<std::borrow::Cow<'seal, ObligationEvidenceSeal>> {
        use std::borrow::Cow;
        if !seal.goal_matches(goal).ok()? {
            return None;
        }
        if seal.machine == machine && seal.obligation == obligation {
            return Some(Cow::Borrowed(seal));
        }
        if !self.is_stdlib_seal(seal) {
            return None;
        }
        if seal.obligation == obligation {
            return seal
                .rebind_coordinates(machine, obligation)
                .ok()
                .map(Cow::Owned);
        }
        let mut parts = seal.decode_parts().ok()?;
        if parts.proof_evidence.identity.get() != seal.obligation.get() {
            return None;
        }
        parts.proof_evidence.identity =
            semantic_vocabulary::EvidenceIdentity::new(obligation.get())?;
        ObligationEvidenceSeal::seal(
            machine,
            obligation,
            goal,
            &parts.assumptions,
            &parts.axioms,
            &parts.proof_evidence,
        )
        .ok()
        .map(Cow::Owned)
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
        live: Option<&Hypotheses<&Proposition, &Proposition>>,
        shared_knowledge: Option<&super::knowledge_index::SharedKnowledgeIndex>,
        seal_mode: super::goals::EvidenceMode,
        verified: Option<&super::VerifiedGoalTable>,
        replace_arrival: bool,
    ) -> Option<super::Discharged> {
        let from_stdlib = self.is_stdlib_seal(seal);
        let verify = |candidate| {
            self.verify_seal(
                context,
                machine,
                obligation,
                goal,
                candidate,
                live,
                shared_knowledge,
                seal_mode,
                verified,
                replace_arrival,
            )
        };
        verify(seal).or_else(|| {
            if !from_stdlib {
                return None;
            }
            // Another occurrence of the same nominal machine can have the
            // same goal with different premises. Try it under this live cone.
            self.stdlib_candidates(obligation)
                .filter(|other| other.goal_bytes() == seal.goal_bytes())
                .filter(|other| !std::ptr::eq(*other, seal))
                .find_map(verify)
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_seal(
        &self,
        context: &PropositionContext,
        machine: MachineId,
        obligation: ObligationId,
        goal: &Proposition,
        seal: &ObligationEvidenceSeal,
        live: Option<&Hypotheses<&Proposition, &Proposition>>,
        shared_knowledge: Option<&super::knowledge_index::SharedKnowledgeIndex>,
        seal_mode: super::goals::EvidenceMode,
        verified: Option<&super::VerifiedGoalTable>,
        replace_arrival: bool,
    ) -> Option<super::Discharged> {
        let bound = self.bind_candidate(seal, machine, obligation, goal)?;
        let seal = bound.as_ref();
        let needs_rows = matches!(
            seal_mode,
            super::goals::EvidenceMode::CollectionRequirement
                | super::goals::EvidenceMode::Retained
        );
        if !needs_rows {
            // Hot path (`None` and `OperationSafety`): stream oracle bitstream
            // directly through `proof-admission` in O(depth) constant RAM
            // without allocating a syntactic `ProofNode` AST.
            let decoded = seal.decode_hypotheses_and_oracle().ok()?;
            if decoded.identity.get() != obligation.get() {
                return None;
            }
            match live {
                None => {
                    if !decoded.assumptions.is_empty() || !decoded.axioms.is_empty() {
                        return None;
                    }
                }
                Some(live) => {
                    let _ = super::goals::resolve_hypothesis_rows_for_certificate(
                        shared_knowledge,
                        &decoded.assumptions,
                        &decoded.axioms,
                        live,
                        false,
                    )?;
                }
            }
            let observed_axioms =
                super::knowledge_index::formed_observation_axioms(goal, &decoded.axioms);
            artifacts::compile_timings::counters::record_kernel_verification();
            #[cfg(feature = "publication-profile")]
            let _sample = crate::reports::profile::VERIFY
                .start(decoded.assumptions.len() + observed_axioms.len());
            let _route = ObligationEvidenceSeal::verify_oracle_streams_online(
                context,
                goal,
                &decoded.assumptions,
                &decoded.axioms,
                &observed_axioms,
                decoded.identity,
                decoded.proof_system_marker,
                decoded.bit_bytes,
                decoded.literal_bytes,
            )
            .ok()?;
            let discharged = match seal_mode {
                super::goals::EvidenceMode::None => super::Discharged::Verified,
                super::goals::EvidenceMode::OperationSafety => match observed_axioms {
                    std::borrow::Cow::Borrowed(_) => {
                        super::Discharged::OperationSeal(Arc::new(seal.clone()))
                    }
                    std::borrow::Cow::Owned(observed) => {
                        let parts = seal.decode_parts().ok()?;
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
                | super::goals::EvidenceMode::Retained => unreachable!(),
            };
            if let Some(verified) = verified {
                verified.insert(goal.clone(), decoded.assumptions, decoded.axioms);
            }
            if self.record_output {
                if replace_arrival {
                    self.record_seal_replacing(seal.clone());
                } else {
                    self.record_seal(seal.clone());
                }
            }
            self.hits.fetch_add(1, Ordering::Relaxed);
            return Some(discharged);
        }
        let parts = seal.decode_parts().ok()?;
        if parts.proof_evidence.identity.get() != obligation.get() {
            return None;
        }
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
                        true,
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
        let discharged = super::Discharged::ProofEvidence(Arc::new(evidence));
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
        live: &Hypotheses<&Proposition, &Proposition>,
        shared_knowledge: Option<&super::knowledge_index::SharedKnowledgeIndex>,
        seal_mode: super::goals::EvidenceMode,
        verified: Option<&super::VerifiedGoalTable>,
    ) -> Option<super::Discharged> {
        if self.record_output {
            return None;
        }
        let seal = self.bind_candidate(seal, machine, obligation, goal)?;
        let parts = seal.decode_parts().ok()?;
        if parts.proof_evidence.identity.get() != obligation.get() {
            return None;
        }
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

    #[inline]
    pub fn record_hit(&self) {
        self.hits.fetch_add(1, Ordering::Relaxed);
    }

    /// Decodes a seal that `candidate` or `candidate_post_opt` already verified
    /// against `(machine, goal)` without re-decoding the goal bitstream.
    pub(crate) fn decode_matched_candidate_parts(
        &self,
        seal: &ObligationEvidenceSeal,
    ) -> Option<(terminal_codec::ObligationEvidenceParts, bool)> {
        let from_stdlib = self.is_stdlib_seal(seal);
        let parts = seal.decode_parts().ok()?;
        Some((parts, from_stdlib))
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn prepare_decoded_candidate_for_batch(
        &self,
        machine: MachineId,
        obligation: ObligationId,
        point: terminal_check_tables::ProgramPoint,
        goal: &Proposition,
        seal: &ObligationEvidenceSeal,
        decoded_slot: &mut Option<(terminal_codec::ObligationEvidenceParts, bool)>,
        live: Option<&Hypotheses<&Proposition, &Proposition>>,
        shared_knowledge: Option<&super::knowledge_index::SharedKnowledgeIndex>,
        seal_mode: super::goals::EvidenceMode,
    ) -> Option<super::PendingBatchProof> {
        let (parts, from_stdlib) = decoded_slot.as_ref()?;
        let from_stdlib = *from_stdlib;
        let needs_rows = matches!(
            seal_mode,
            super::goals::EvidenceMode::CollectionRequirement
                | super::goals::EvidenceMode::Retained
        );
        let (assumption_rows, axiom_rows) = match live {
            None => {
                if !parts.assumptions.is_empty() || !parts.axioms.is_empty() {
                    return None;
                }
                (Vec::new(), Vec::new())
            }
            Some(live) => super::goals::resolve_hypothesis_rows_for_certificate(
                shared_knowledge,
                &parts.assumptions,
                &parts.axioms,
                live,
                needs_rows,
            )?,
        };
        let (parts, _) = decoded_slot.take()?;
        let reuse_existing_seal = matches!(seal_mode, super::goals::EvidenceMode::OperationSafety)
            && !(from_stdlib && (seal.machine != machine || seal.obligation != obligation));
        let existing_seal = reuse_existing_seal.then(|| seal.clone());
        Some(super::verification::prepare_pending_certificate_proof(
            obligation,
            point,
            goal.clone(),
            assumption_rows,
            axiom_rows,
            parts.assumptions,
            parts.axioms,
            parts.proof_evidence,
            existing_seal,
            true,
            false,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn prepare_decoded_candidate_for_batch_direct(
        &self,
        machine: MachineId,
        obligation: ObligationId,
        point: terminal_check_tables::ProgramPoint,
        goal: &Proposition,
        seal: &ObligationEvidenceSeal,
        decoded_slot: &mut Option<(terminal_codec::ObligationEvidenceParts, bool)>,
        shared_knowledge: &super::knowledge_index::SharedKnowledgeIndex,
        graph: &crate::graph::Graph,
        tables: &terminal_check_tables::MachineTables,
        seal_mode: super::goals::EvidenceMode,
    ) -> terminal_check_tables::Checked<Option<super::PendingBatchProof>> {
        let Some((parts, from_stdlib)) = decoded_slot.as_ref() else {
            return Ok(None);
        };
        let from_stdlib = *from_stdlib;
        let needs_rows = matches!(
            seal_mode,
            super::goals::EvidenceMode::CollectionRequirement
                | super::goals::EvidenceMode::Retained
        );
        let Some((assumption_rows, axiom_rows)) = super::goals::resolve_certificate_rows_directly(
            shared_knowledge,
            graph,
            tables,
            point,
            &parts.assumptions,
            &parts.axioms,
            needs_rows,
        )?
        else {
            return Ok(None);
        };
        let Some((parts, _)) = decoded_slot.take() else {
            return Ok(None);
        };
        let reuse_existing_seal = matches!(seal_mode, super::goals::EvidenceMode::OperationSafety)
            && !(from_stdlib && (seal.machine != machine || seal.obligation != obligation));
        let existing_seal = reuse_existing_seal.then(|| seal.clone());
        Ok(Some(
            super::verification::prepare_pending_certificate_proof(
                obligation,
                point,
                goal.clone(),
                assumption_rows,
                axiom_rows,
                parts.assumptions,
                parts.axioms,
                parts.proof_evidence,
                existing_seal,
                true,
                false,
            ),
        ))
    }

    /// True iff `seal` was produced and kernel-verified in-process by Pass 1
    /// of this exact compilation (never an external or shipped stdlib ledger).
    #[inline]
    fn is_pass_one_verified_seal(&self, seal: &ObligationEvidenceSeal) -> bool {
        self.prior_from_pass_one
            && !self.is_stdlib_seal(seal)
            && self
                .prior_seals
                .get()
                .is_some_and(|records| records.as_ptr_range().contains(&std::ptr::from_ref(seal)))
    }

    /// Fast path for Pass 2 hypothesis-free obligations whose `(context, goal,
    /// proof)` is bit-for-bit identical to the in-process Pass 1 seal.
    pub(crate) fn try_reuse_pass_one_empty_candidate(
        &self,
        machine: MachineId,
        obligation: ObligationId,
        goal: &Proposition,
        seal: &ObligationEvidenceSeal,
        seal_mode: super::goals::EvidenceMode,
    ) -> Option<super::Discharged> {
        if !self.is_pass_one_verified_seal(seal)
            || seal.machine != machine
            || seal.obligation != obligation
            || !matches!(
                seal_mode,
                super::goals::EvidenceMode::None | super::goals::EvidenceMode::OperationSafety
            )
            || !super::knowledge_index::extra_observation_axioms(goal).is_empty()
        {
            return None;
        }
        self.record_hit();
        if self.record_output {
            self.record_seal(seal.clone());
        }
        Some(match seal_mode {
            super::goals::EvidenceMode::None => super::Discharged::Verified,
            super::goals::EvidenceMode::OperationSafety => {
                super::Discharged::OperationSeal(Arc::new(seal.clone()))
            }
            super::goals::EvidenceMode::CollectionRequirement
            | super::goals::EvidenceMode::Retained => unreachable!(),
        })
    }

    /// Fast path for Pass 2 obligations whose Pass 1 `(context, goal,
    /// assumptions, axioms, proof)` is bit-for-bit unchanged and every cited
    /// assumption and axiom is verified verbatim live & dominating at `point`
    /// in Pass 2's `SharedKnowledgeIndex`. Decodes only the hypothesis lists
    /// without reconstructing a `ProofNode` AST or re-running `proof_admission`
    /// on identical inputs.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn try_reuse_pass_one_candidate_direct(
        &self,
        machine: MachineId,
        obligation: ObligationId,
        point: terminal_check_tables::ProgramPoint,
        goal: &Proposition,
        seal: &ObligationEvidenceSeal,
        shared_knowledge: &super::knowledge_index::SharedKnowledgeIndex,
        graph: &crate::graph::Graph,
        tables: &terminal_check_tables::MachineTables,
        seal_mode: super::goals::EvidenceMode,
    ) -> terminal_check_tables::Checked<Option<super::Discharged>> {
        if !self.is_pass_one_verified_seal(seal)
            || seal.machine != machine
            || seal.obligation != obligation
            || !matches!(
                seal_mode,
                super::goals::EvidenceMode::None | super::goals::EvidenceMode::OperationSafety
            )
            || !super::knowledge_index::extra_observation_axioms(goal).is_empty()
        {
            return Ok(None);
        }
        let Ok(decoded) = seal.decode_hypotheses_and_oracle() else {
            return Ok(None);
        };
        let Some(_) = super::goals::resolve_certificate_rows_directly(
            shared_knowledge,
            graph,
            tables,
            point,
            &decoded.assumptions,
            &decoded.axioms,
            false,
        )?
        else {
            return Ok(None);
        };
        self.record_hit();
        if self.record_output {
            self.record_seal(seal.clone());
        }
        Ok(Some(match seal_mode {
            super::goals::EvidenceMode::None => super::Discharged::Verified,
            super::goals::EvidenceMode::OperationSafety => {
                super::Discharged::OperationSeal(Arc::new(seal.clone()))
            }
            super::goals::EvidenceMode::CollectionRequirement
            | super::goals::EvidenceMode::Retained => unreachable!(),
        }))
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn prepare_decoded_grafted_candidate_for_batch_direct(
        &self,
        obligation: ObligationId,
        point: terminal_check_tables::ProgramPoint,
        goal: &Proposition,
        parts: &terminal_codec::ObligationEvidenceParts,
        shared_knowledge: &super::knowledge_index::SharedKnowledgeIndex,
        graph: &crate::graph::Graph,
        tables: &terminal_check_tables::MachineTables,
        seal_mode: super::goals::EvidenceMode,
    ) -> terminal_check_tables::Checked<Option<super::PendingBatchProof>> {
        let needs_rows = matches!(
            seal_mode,
            super::goals::EvidenceMode::CollectionRequirement
                | super::goals::EvidenceMode::Retained
        );
        let Some(grafted) = super::verification::graft_live_subproofs_directly(
            shared_knowledge,
            graph,
            tables,
            point,
            &parts.assumptions,
            &parts.axioms,
            &parts.proof_evidence,
            needs_rows,
        )?
        else {
            return Ok(None);
        };
        Ok(Some(
            super::verification::prepare_pending_certificate_proof(
                obligation,
                point,
                goal.clone(),
                grafted.assumption_rows,
                grafted.axiom_rows,
                grafted.assumptions,
                grafted.axioms,
                grafted.proof_evidence,
                None,
                true,
                true,
            ),
        ))
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn prepare_decoded_grafted_candidate_for_batch(
        &self,
        obligation: ObligationId,
        point: terminal_check_tables::ProgramPoint,
        goal: &Proposition,
        parts: &terminal_codec::ObligationEvidenceParts,
        live: &Hypotheses<&Proposition, &Proposition>,
        shared_knowledge: Option<&super::knowledge_index::SharedKnowledgeIndex>,
        seal_mode: super::goals::EvidenceMode,
    ) -> Option<super::PendingBatchProof> {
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
        Some(super::verification::prepare_pending_certificate_proof(
            obligation,
            point,
            goal.clone(),
            grafted.assumption_rows,
            grafted.axiom_rows,
            grafted.assumptions,
            grafted.axioms,
            grafted.proof_evidence,
            None,
            true,
            true,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn prepare_candidate_for_batch(
        &self,
        machine: MachineId,
        obligation: ObligationId,
        point: terminal_check_tables::ProgramPoint,
        goal: &Proposition,
        seal: &ObligationEvidenceSeal,
        live: Option<&Hypotheses<&Proposition, &Proposition>>,
        shared_knowledge: Option<&super::knowledge_index::SharedKnowledgeIndex>,
        seal_mode: super::goals::EvidenceMode,
    ) -> Option<super::PendingBatchProof> {
        let from_stdlib = self.is_stdlib_seal(seal);
        if (seal.machine != machine && !from_stdlib) || seal.goal_matches(goal).ok() != Some(true) {
            return None;
        }
        let parts = seal.decode_parts().ok()?;
        let needs_rows = matches!(
            seal_mode,
            super::goals::EvidenceMode::CollectionRequirement
                | super::goals::EvidenceMode::Retained
        );
        let (assumption_rows, axiom_rows) = match live {
            None => {
                if !parts.assumptions.is_empty() || !parts.axioms.is_empty() {
                    return None;
                }
                (Vec::new(), Vec::new())
            }
            Some(live) => super::goals::resolve_hypothesis_rows_for_certificate(
                shared_knowledge,
                &parts.assumptions,
                &parts.axioms,
                live,
                needs_rows,
            )?,
        };
        let reuse_existing_seal = matches!(seal_mode, super::goals::EvidenceMode::OperationSafety)
            && !(from_stdlib && (seal.machine != machine || seal.obligation != obligation));
        let existing_seal = reuse_existing_seal.then(|| seal.clone());
        Some(super::verification::prepare_pending_certificate_proof(
            obligation,
            point,
            goal.clone(),
            assumption_rows,
            axiom_rows,
            parts.assumptions,
            parts.axioms,
            parts.proof_evidence,
            existing_seal,
            true,
            false,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn graph() -> ProofIndex {
        ProofIndex {
            compiler_binary_identity: [1; 32],
            declarations_digest: [2; 32],
            source_digest: [0; 32],
            machines: vec![
                MachineKey {
                    abi_hash: [3; 32],
                    content_sha256: [4; 32],
                    identity_hash: [5; 32],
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

    fn truth_seal() -> ObligationEvidenceSeal {
        let goal = Proposition::Truth;
        let envelope = proof_admission::ProofEvidenceEnvelope {
            identity: semantic_vocabulary::EvidenceIdentity::new(1).unwrap(),
            proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
            proof: terminal_psi::ProofNode {
                conclusion: goal.clone(),
                rule: terminal_psi::ProofRule::Primitive(terminal_psi::PrimitiveJudgment::Truth),
            },
        };
        ObligationEvidenceSeal::seal(
            MachineId::new(1).unwrap(),
            ObligationId::new(1).unwrap(),
            &goal,
            &[],
            &[],
            &envelope,
        )
        .unwrap()
    }

    #[test]
    fn completed_wave_releases_decoded_inputs_and_keeps_sealed_output() {
        let lowered = crate::test_pipeline::lower_entry_with_core(
            "machine entry(input: bool8) -> bool8 { !input }",
        );
        let session = ProofSession::new([1; 32], None);
        let mut batch = Batch::prepare_pass_one(
            &session,
            &lowered.module,
            &lowered.tables,
            &crate::ProofSearchActivity::default(),
        )
        .unwrap();
        let seal = truth_seal();
        let machine = seal.machine;
        let worker = Arc::clone(&batch.machines[0]);
        worker.prior_seals.set(vec![seal.clone()]).unwrap();
        worker.stdlib_seals.set(vec![seal.clone()]).unwrap();
        worker.record_seal(seal.clone());
        worker.seal_machine_output();

        assert!(batch.release_decoded_inputs(machine).is_err());
        assert!(worker.prior_seals.get().is_some());
        assert!(worker.stdlib_seals.get().is_some());
        drop(worker);

        batch.release_decoded_inputs(machine).unwrap();
        assert!(batch.machines[0].prior_seals.get().is_none());
        assert!(batch.machines[0].stdlib_seals.get().is_none());
        batch.finish();
        let ledger = session.take_output().unwrap();
        assert_eq!(ledger.decode_machine_seals(0).unwrap(), vec![seal]);
    }

    fn mapped_ledger(
        compiler: [u8; 32],
        source_digest: [u8; 32],
        identity_hash: [u8; 32],
        seal: ObligationEvidenceSeal,
    ) -> Option<Arc<MappedStdlibLedger>> {
        let prefix = b"stdlib-ledger-test";
        let module = terminal_psi::TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([7; 32]),
        };
        let ledger = ProofLedger::new(
            ProofIndex {
                compiler_binary_identity: compiler,
                declarations_digest: [2; 32],
                source_digest,
                machines: vec![MachineKey {
                    abi_hash: [3; 32],
                    content_sha256: [4; 32],
                    identity_hash,
                }],
                abi_rev: vec![Vec::new()],
                body_rev: vec![Vec::new()],
            },
            vec![vec![seal]],
        );
        let mut full = prefix.to_vec();
        full.extend(ledger.encode(&[prefix], module).unwrap());
        MappedStdlibLedger::from_owned_verified(
            Arc::from(full.as_slice()),
            prefix.len(),
            module,
            compiler,
            source_digest,
        )
        .map(Arc::new)
    }

    #[test]
    fn stdlib_lookup_checks_each_matching_machine_at_the_live_obligation() {
        let lowered = crate::test_pipeline::lower_entry_with_core(
            "machine entry(input: bool8) -> bool8 { !input }",
        );
        let identity = machine_identity_hash(&lowered.module, &lowered.module.machines[0]);
        let valid = truth_seal();
        let mut evidence = valid.decode_parts().unwrap().proof_evidence;
        evidence.proof.rule = terminal_psi::ProofRule::Assumption { index: 0 };
        let needs_premise = ObligationEvidenceSeal::seal(
            valid.machine,
            valid.obligation,
            &Proposition::Truth,
            &[Proposition::Truth],
            &[],
            &evidence,
        )
        .unwrap();
        let first = mapped_ledger([1; 32], [2; 32], identity, needs_premise).unwrap();
        let second = mapped_ledger([1; 32], [3; 32], identity, valid.clone()).unwrap();

        for (ledgers, expected) in [
            (vec![Arc::clone(&first)], false),
            (vec![first, second], true),
        ] {
            let session = ProofSession::new([1; 32], None).with_stdlib_ledgers(ledgers);
            let batch = Batch::prepare_pass_one(
                &session,
                &lowered.module,
                &lowered.tables,
                &crate::ProofSearchActivity::default(),
            )
            .unwrap();
            let proofs = &batch.machines[0];
            let goal = Proposition::Truth;
            let shifted = ObligationId::new(130).unwrap();
            assert!(
                proofs
                    .candidate(valid.machine, shifted, &Proposition::Falsehood)
                    .is_none()
            );
            for obligation in [valid.obligation, shifted] {
                let candidate = proofs.candidate(valid.machine, obligation, &goal).unwrap();
                let verified = proofs.verify_candidate(
                    &PropositionContext::default(),
                    valid.machine,
                    obligation,
                    &goal,
                    candidate,
                    None,
                    None,
                    super::super::goals::EvidenceMode::None,
                    None,
                    false,
                );
                assert_eq!(verified.is_some(), expected);
            }
            assert_eq!(batch.finish().1, 2 * usize::from(expected));
            let accepted = session
                .take_output()
                .unwrap()
                .decode_machine_seals(0)
                .unwrap();
            if expected {
                assert_eq!(accepted.len(), 2);
                assert_eq!(accepted[0], valid);
                let shifted_seal = &accepted[1];
                assert!(shifted_seal.intact().unwrap());
                assert_eq!(shifted_seal.obligation, shifted);
                assert_eq!(
                    shifted_seal
                        .decode_parts()
                        .unwrap()
                        .proof_evidence
                        .identity
                        .get(),
                    shifted.get()
                );
            } else {
                assert!(accepted.is_empty());
            }
        }
    }

    #[test]
    fn stdlib_rejects_an_unrelated_evidence_identity_before_rebinding() {
        let lowered = crate::test_pipeline::lower_entry_with_core(
            "machine entry(input: bool8) -> bool8 { !input }",
        );
        let identity = machine_identity_hash(&lowered.module, &lowered.module.machines[0]);
        let valid = truth_seal();
        let mut envelope = valid.decode_parts().unwrap().proof_evidence;
        envelope.identity = semantic_vocabulary::EvidenceIdentity::new(130).unwrap();
        let seal = ObligationEvidenceSeal::seal(
            valid.machine,
            valid.obligation,
            &Proposition::Truth,
            &[],
            &[],
            &envelope,
        )
        .unwrap();
        let ledger = mapped_ledger([1; 32], [2; 32], identity, seal).unwrap();
        let session = ProofSession::new([1; 32], None).with_stdlib_ledgers(vec![ledger]);
        let batch = Batch::prepare_pass_one(
            &session,
            &lowered.module,
            &lowered.tables,
            &crate::ProofSearchActivity::default(),
        )
        .unwrap();
        let proofs = &batch.machines[0];
        for obligation in [valid.obligation, ObligationId::new(130).unwrap()] {
            let goal = Proposition::Truth;
            let candidate = proofs.candidate(valid.machine, obligation, &goal).unwrap();
            for mode in [
                super::super::goals::EvidenceMode::None,
                super::super::goals::EvidenceMode::Retained,
            ] {
                assert!(
                    proofs
                        .verify_candidate(
                            &PropositionContext::default(),
                            valid.machine,
                            obligation,
                            &goal,
                            candidate,
                            None,
                            None,
                            mode,
                            None,
                            false,
                        )
                        .is_none()
                );
            }
        }
        assert_eq!(batch.finish().1, 0);
        assert!(
            session
                .take_output()
                .unwrap()
                .decode_machine_seals(0)
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn stdlib_index_rejects_mismatched_compiler_or_zero_source_digest() {
        let identity = [0x42; 32];
        let mapped = |compiler, source_digest| {
            mapped_ledger(compiler, source_digest, [0x22; 32], truth_seal())
        };

        assert!(mapped(identity, [0; 32]).is_none());
        let foreign = mapped([0x99; 32], [0x11; 32]).unwrap();
        assert!(!ProofSession::for_stdlib_reuse(identity, vec![foreign]).has_stdlib_ledgers());

        let valid =
            ProofSession::for_stdlib_reuse(identity, vec![mapped(identity, [0x11; 32]).unwrap()]);
        assert!(valid.has_stdlib_ledgers());
        assert!(valid.lookup_stdlib([0x22; 32]).is_some());
        assert!(valid.lookup_stdlib([0x23; 32]).is_none());
        assert!(valid.lookup_stdlib([0; 32]).is_none());
        assert!(valid.take_output().is_none());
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
            crate::proofs::prove::PropositionSlice::Contiguous(&pass_one_axioms),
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
            axioms: vec![&pass_one_cmp_def],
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
            axioms: vec![&pass_one_cmp_def],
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
