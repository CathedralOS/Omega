//! Match proof candidates from an explicit Psi product, verified workspace
//! dependency `.psi` artifacts, or verified shipped stdlib `.psi` artifacts.
//! A match selects a certificate for kernel verification, never an unchecked
//! machine verdict.
use super::{Hypotheses, ObligationEvidenceSeal};
use semantic_vocabulary::{MachineId, ObligationId, Proposition, PropositionContext};
use std::sync::{
    Arc, Mutex, OnceLock,
    atomic::{AtomicBool, AtomicUsize, Ordering},
};
use terminal_codec::proof_ledger::{
    MachineKey, MappedProofLedger, MappedStdlibLedger, ProofIndex, ProofLedger,
};
use wire::crypto::{blake3, sha256::Sha256};

const MACHINE_IDENTITY_DOMAIN: &[u8] = b"omega-psi-machine-identity-v1\0";

/// A nominal identity can appear in several packages or multiple times within
/// one package (for example, nested machines with the same local name).
/// Keep every span in ledger order. Only the live checker can select a proof.
type ExternalIdentityEntry = ([u8; 32], Arc<MappedProofLedger>, usize);
type ExternalContentEntry = ([u8; 32], [u8; 32], Arc<MappedProofLedger>, usize);
type ExternalIdentityIndex = Arc<[ExternalIdentityEntry]>;
type ExternalContentIndex = Arc<[ExternalContentEntry]>;

#[derive(Clone)]
pub(super) enum ExternalCandidates {
    Identity {
        index: ExternalIdentityIndex,
        range: std::ops::Range<usize>,
    },
    Content {
        index: ExternalContentIndex,
        range: std::ops::Range<usize>,
    },
}

impl ExternalCandidates {
    fn row_count(&self) -> usize {
        match self {
            Self::Identity { range, .. } | Self::Content { range, .. } => range.len(),
        }
    }

    fn is_stdlib(&self) -> bool {
        match self {
            Self::Identity { index, range } => index[range.clone()]
                .iter()
                .any(|(_, ledger, _)| ledger.source_digest() != [0; 32]),
            Self::Content { index, range } => index[range.clone()]
                .iter()
                .any(|(_, _, ledger, _)| ledger.source_digest() != [0; 32]),
        }
    }

    fn decode(&self) -> Vec<ObligationEvidenceSeal> {
        match self {
            Self::Identity { index, range } => {
                if let [(_, ledger, slot)] = &index[range.clone()] {
                    return ledger.decode_machine_seals(*slot).unwrap_or_default();
                }
                let mut seals = Vec::new();
                for (_, ledger, slot) in &index[range.clone()] {
                    if let Some(mut records) = ledger.decode_machine_seals(*slot) {
                        seals.append(&mut records);
                    }
                }
                seals.sort_by_key(|seal| seal.obligation);
                seals
            }
            Self::Content { index, range } => {
                if let [(_, _, ledger, slot)] = &index[range.clone()] {
                    return ledger.decode_machine_seals(*slot).unwrap_or_default();
                }
                let mut seals = Vec::new();
                for (_, _, ledger, slot) in &index[range.clone()] {
                    if let Some(mut records) = ledger.decode_machine_seals(*slot) {
                        seals.append(&mut records);
                    }
                }
                seals.sort_by_key(|seal| seal.obligation);
                seals
            }
        }
    }
}

pub struct ProofSession {
    compiler_binary_identity: [u8; 32],
    source_digest: [u8; 32], // Zero except when emitting an explicit shipped stdlib artifact.
    prior: Option<Arc<ProofLedger>>,
    stdlib_index: ExternalIdentityIndex,
    content_index: ExternalContentIndex,
    has_stdlib: bool,
    has_dependency: bool,
    record_output: bool, // `false` only for read-only shipped stdlib / dependency reuse sessions.
    pass_one_clean: Mutex<Option<Arc<[bool]>>>,
    output: Mutex<(Option<Arc<ProofLedger>>, usize, usize)>,
}

impl ProofSession {
    pub fn new(compiler_binary_identity: [u8; 32], prior: Option<Arc<ProofLedger>>) -> Self {
        Self {
            compiler_binary_identity,
            source_digest: [0; 32],
            prior,
            stdlib_index: Arc::from([]),
            content_index: Arc::from([]),
            has_stdlib: false,
            has_dependency: false,
            record_output: true,
            pass_one_clean: Mutex::default(),
            output: Mutex::new((None, 0, 0)),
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
        let added = extend_external_indices(
            self.compiler_binary_identity,
            stdlib_ledgers,
            true,
            &mut self.stdlib_index,
            &mut self.content_index,
        );
        self.has_stdlib |= added;
        self
    }

    /// Attaches verified user-package or workspace dependency `.psi` proof
    /// ledgers for cross-package candidate lookup (matching by nominal
    /// `identity_hash` or exact `(abi_hash, content_sha256)` even when
    /// `machines.len()` and `declarations_digest` differ). Every matched
    /// candidate still passes full live-premise and proof-kernel verification.
    pub fn with_dependency_ledgers(
        mut self,
        dependency_ledgers: Vec<Arc<MappedProofLedger>>,
    ) -> Self {
        let added = extend_external_indices(
            self.compiler_binary_identity,
            dependency_ledgers,
            false,
            &mut self.stdlib_index,
            &mut self.content_index,
        );
        self.has_dependency |= added;
        self
    }

    /// Extracts verified Section 6 proof ledgers from explicitly supplied
    /// `CanonicalTerminalArtifact`s (such as `ComponentSuppliers` publications)
    /// and attaches them for kernel-checked cross-package certificate reuse.
    pub fn with_dependency_artifacts<'artifact>(
        self,
        artifacts: impl IntoIterator<Item = &'artifact terminal_codec::CanonicalTerminalArtifact>,
    ) -> Self {
        let expected_compiler = self.compiler_binary_identity;
        let ledgers: Vec<Arc<MappedProofLedger>> = artifacts
            .into_iter()
            .filter_map(|artifact| artifact.verified_proof_ledger(expected_compiler))
            .collect();
        self.with_dependency_ledgers(ledgers)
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

    /// A read-only session backed by verified user-package dependency `.psi`
    /// proof ledgers without recording a new output ledger.
    pub fn for_dependency_reuse(
        compiler_binary_identity: [u8; 32],
        dependency_ledgers: Vec<Arc<MappedProofLedger>>,
    ) -> Self {
        Self {
            record_output: false,
            ..Self::new(compiler_binary_identity, None).with_dependency_ledgers(dependency_ledgers)
        }
    }

    pub fn has_stdlib_ledgers(&self) -> bool {
        self.has_stdlib
    }

    pub fn has_dependency_ledgers(&self) -> bool {
        self.has_dependency
    }

    pub fn has_external_ledgers(&self) -> bool {
        !self.stdlib_index.is_empty() || !self.content_index.is_empty()
    }

    /// Returns `(reused_machines, verified_certificates)` recorded by Pass 1.
    pub fn pass_one_reuse_stats(&self) -> (usize, usize) {
        self.output
            .lock()
            .map(|guard| (guard.1, guard.2))
            .unwrap_or((0, 0))
    }

    fn lookup_stdlib(&self, identity_hash: [u8; 32]) -> Option<ExternalCandidates> {
        let index = &self.stdlib_index;
        if index.is_empty() || identity_hash == [0; 32] {
            return None;
        }
        let start = index.partition_point(|entry| entry.0 < identity_hash);
        let count = index[start..].partition_point(|entry| entry.0 == identity_hash);
        (count != 0).then(|| ExternalCandidates::Identity {
            index: Arc::clone(index),
            range: start..start + count,
        })
    }

    fn lookup_content(
        &self,
        abi_hash: [u8; 32],
        content_sha256: [u8; 32],
    ) -> Option<ExternalCandidates> {
        let index = &self.content_index;
        if index.is_empty() || abi_hash == [0; 32] || content_sha256 == [0; 32] {
            return None;
        }
        let target = (abi_hash, content_sha256);
        let start = index.partition_point(|entry| (entry.0, entry.1) < target);
        let count = index[start..].partition_point(|entry| (entry.0, entry.1) == target);
        (count != 0).then(|| ExternalCandidates::Content {
            index: Arc::clone(index),
            range: start..start + count,
        })
    }

    fn lookup_external(
        &self,
        identity_hash: [u8; 32],
        abi_hash: [u8; 32],
        content_sha256: [u8; 32],
    ) -> Option<ExternalCandidates> {
        self.lookup_stdlib(identity_hash)
            .or_else(|| self.lookup_content(abi_hash, content_sha256))
    }

    pub fn take_output(&self) -> Option<ProofLedger> {
        let ledger = self.output.lock().ok()?.0.take()?;
        Arc::try_unwrap(ledger).ok()
    }

    fn pass_one_output(&self) -> Option<Arc<ProofLedger>> {
        self.output.lock().ok()?.0.as_ref().map(Arc::clone)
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

fn extend_external_indices(
    expected_compiler: [u8; 32],
    raw_ledgers: Vec<Arc<MappedProofLedger>>,
    require_nonzero_source_digest: bool,
    identity_index: &mut ExternalIdentityIndex,
    content_index: &mut ExternalContentIndex,
) -> bool {
    let mut identity_entries: Vec<ExternalIdentityEntry> = identity_index.iter().cloned().collect();
    let mut content_entries: Vec<ExternalContentEntry> = content_index.iter().cloned().collect();
    let mut added_any = false;
    for ledger in raw_ledgers {
        if ledger.compiler_binary_identity() != expected_compiler {
            continue;
        }
        if require_nonzero_source_digest && ledger.source_digest() == [0; 32] {
            continue;
        }
        for (slot, span) in ledger.machines().iter().enumerate() {
            if span.seal_count == 0 {
                continue;
            }
            if span.identity_hash != [0; 32] {
                identity_entries.push((span.identity_hash, Arc::clone(&ledger), slot));
                added_any = true;
            }
            if !require_nonzero_source_digest
                && span.abi_hash != [0; 32]
                && span.content_sha256 != [0; 32]
            {
                content_entries.push((
                    span.abi_hash,
                    span.content_sha256,
                    Arc::clone(&ledger),
                    slot,
                ));
                added_any = true;
            }
        }
    }
    if added_any {
        identity_entries.sort_by_key(|entry| entry.0);
        *identity_index = identity_entries.into();
        if !require_nonzero_source_digest {
            content_entries.sort_by_key(|entry| (entry.0, entry.1));
            *content_index = content_entries.into();
        }
    }
    added_any
}

fn hash_machine_content(
    machine: &terminal_psi::TerminalMachine,
    scratch: &mut Vec<u8>,
) -> Option<([u8; 32], [u8; 32])> {
    scratch.clear();
    terminal_codec::encode_machine_header_for_digest(machine, scratch).ok()?;
    let abi_hash = *blake3::hash(scratch).as_bytes();
    scratch.clear();
    terminal_codec::encode_machine_for_digest(machine, scratch).ok()?;
    Some((abi_hash, Sha256::digest(scratch)))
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
    let mut selected_callers = Vec::new();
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
                super::Callee::Selected { .. } => selected_callers.push(caller),
            }
        }
    }
    // Indirect callable invocations resolve targets across the module, so any
    // machine edit must invalidate every indirect caller and its body readers
    // while keeping unchanged builds and unrelated siblings reusable in O(N) edges.
    selected_callers.dedup();
    if let Some(&first_selected) = selected_callers.first() {
        for (position, callers) in body_rev.iter_mut().enumerate() {
            if position != first_selected as usize {
                callers.push(first_selected);
            }
        }
        if selected_callers.len() > 1 {
            for pair in selected_callers.windows(2) {
                body_rev[pair[0] as usize].push(pair[1]);
            }
            if let Some(&last_selected) = selected_callers.last() {
                body_rev[last_selected as usize].push(first_selected);
            }
        }
    }
    for callers in abi_rev.iter_mut().chain(&mut body_rev) {
        callers.sort_unstable();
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
    /// Read-only shipped stdlib or dependency `.psi` reuse: no index, no recorded output.
    ExternalOnly {
        session: &'a ProofSession,
    },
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
                let key = &index.machines[position];
                let stdlib_prior = if clean {
                    None
                } else {
                    session.lookup_external(key.identity_hash, key.abi_hash, key.content_sha256)
                };
                let has_stdlib = stdlib_prior.is_some();
                Arc::new(MachineProofs {
                    position,
                    prior: prior.filter(|_| clean).cloned(),
                    prior_in_process_seals: None,
                    prior_from_pass_one: false,
                    prior_seals: OnceLock::new(),
                    prior_post_opt: None,
                    stdlib_prior,
                    stdlib_seals: OnceLock::new(),
                    opt_hints: OnceLock::new(),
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
        let mut scratch = Vec::new();
        let machines = (0..module.machines.len())
            .map(|position| {
                let clean = prior_clean
                    .as_ref()
                    .is_some_and(|mask| mask.get(position) == Some(&true));
                let stdlib_prior = module.machines.get(position).and_then(|machine| {
                    let identity_hash = machine_identity_hash(module, machine);
                    session.lookup_stdlib(identity_hash).or_else(|| {
                        if session.content_index.is_empty() {
                            return None;
                        }
                        let (abi_hash, content_sha256) =
                            hash_machine_content(machine, &mut scratch)?;
                        session.lookup_content(abi_hash, content_sha256)
                    })
                });
                Arc::new(MachineProofs {
                    position,
                    prior: Some(Arc::clone(&pass_one)),
                    prior_in_process_seals: None,
                    prior_from_pass_one: true,
                    prior_seals: OnceLock::new(),
                    prior_post_opt: prior_artifact.filter(|_| clean).cloned(),
                    stdlib_prior,
                    stdlib_seals: OnceLock::new(),
                    opt_hints: OnceLock::new(),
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

    /// Both passes of a read-only external `.psi` session match machines by
    /// canonical identity or exact structural content. Every candidate still
    /// passes full goal, live-premise, and proof-kernel verification.
    fn prepare_stdlib_only(
        session: &'a ProofSession,
        module: &terminal_psi::TerminalModule,
    ) -> Option<Self> {
        if !session.has_external_ledgers() {
            return None;
        }
        let mut scratch = Vec::new();
        let machines = module
            .machines
            .iter()
            .enumerate()
            .map(|(position, machine)| {
                let identity_hash = machine_identity_hash(module, machine);
                let stdlib_prior = session.lookup_stdlib(identity_hash).or_else(|| {
                    if session.content_index.is_empty() {
                        return None;
                    }
                    let (abi_hash, content_sha256) = hash_machine_content(machine, &mut scratch)?;
                    session.lookup_content(abi_hash, content_sha256)
                });
                let has_stdlib = stdlib_prior.is_some();
                Arc::new(MachineProofs {
                    position,
                    prior: None,
                    prior_in_process_seals: None,
                    prior_from_pass_one: false,
                    prior_seals: OnceLock::new(),
                    prior_post_opt: None,
                    stdlib_prior,
                    stdlib_seals: OnceLock::new(),
                    opt_hints: OnceLock::new(),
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
            phase: BatchPhase::ExternalOnly { session },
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
                && rows.is_stdlib()
            {
                candidates += 1;
                multiple_rows += usize::from(rows.row_count() > 1);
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
            BatchPhase::PassOne { session, index } => {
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
                if let Some(ledger) = ProofLedger::from_compressed_blobs(index, blobs)
                    && let Ok(mut output) = session.output.lock()
                {
                    *output = (Some(Arc::new(ledger)), reused, hits);
                }
            }
            BatchPhase::PassTwo => {
                for machine in self.machines {
                    if machine.reused() {
                        reused += 1;
                    }
                    hits += machine.hits.load(Ordering::Relaxed);
                }
            }
            BatchPhase::ExternalOnly { session } => {
                for machine in self.machines {
                    if machine.reused() {
                        reused += 1;
                    }
                    hits += machine.hits.load(Ordering::Relaxed);
                }
                if let Ok(mut output) = session.output.lock()
                    && output.1 == 0
                    && output.2 == 0
                {
                    output.1 = reused;
                    output.2 = hits;
                }
            }
        }
        (reused, hits)
    }
}

pub(super) struct MachineProofs {
    position: usize,
    prior: Option<Arc<ProofLedger>>,
    prior_in_process_seals: Option<super::PassOneMachineSeals>,
    prior_from_pass_one: bool,
    prior_seals: OnceLock<Vec<ObligationEvidenceSeal>>, // Lazily decoded on first lookup from compressed prior `ProofLedger` or in-process Pass 1 seals.
    prior_post_opt: Option<Arc<ProofLedger>>,
    stdlib_prior: Option<ExternalCandidates>,
    stdlib_seals: OnceLock<Vec<ObligationEvidenceSeal>>, // Lazily decoded from verified external `.psi` ledger on first lookup.
    opt_hints: OnceLock<Arc<super::verification::PassOneOptHints>>, // Untrusted Pass 2 GVN/CopyProp/ProofCheckElision hints for kernel-verified grafting.
    output: Mutex<Vec<ObligationEvidenceSeal>>,
    sealed_output: Mutex<Option<(u32, Vec<u8>)>>, // Compact compressed `PSIOEVD\0` blob sealed immediately when machine finishes Pass 1.
    searched: AtomicBool,
    pass_reused: AtomicBool,
    hits: AtomicUsize,
    record_output: bool,
}

impl MachineProofs {
    /// Constructs a Pass 2 proof-candidate handle backed by compressed Pass 1
    /// in-process `OperationSafety` / terminal `CollectionRequirement` seals
    /// while preserving any external stdlib/dependency fallback candidates.
    /// Seals decode lazily via `OnceLock` only on machines entering Pass 2.
    pub(super) fn from_pass_one_in_process_seals(
        position: usize,
        seals: super::PassOneMachineSeals,
        stdlib_prior: Option<ExternalCandidates>,
        opt_hints: Option<Arc<super::verification::PassOneOptHints>>,
    ) -> Self {
        let hints_cell = OnceLock::new();
        if let Some(hints) = opt_hints {
            let _ = hints_cell.set(hints);
        }
        Self {
            position,
            prior: None,
            prior_in_process_seals: Some(seals),
            prior_from_pass_one: true,
            prior_seals: OnceLock::new(),
            prior_post_opt: None,
            stdlib_prior,
            stdlib_seals: OnceLock::new(),
            opt_hints: hints_cell,
            output: Mutex::default(),
            sealed_output: Mutex::default(),
            searched: AtomicBool::new(false),
            pass_reused: AtomicBool::new(false),
            hits: AtomicUsize::new(0),
            record_output: false,
        }
    }

    /// Constructs a Pass 2 handle carrying only untrusted optimization hints
    /// when this machine had no Pass 1 operation seals (so `VerifiedGoalTable`
    /// and `PassOneJoinWitness` grafting still see the hints).
    pub(super) fn from_opt_hints_only(
        position: usize,
        opt_hints: Arc<super::verification::PassOneOptHints>,
        stdlib_prior: Option<ExternalCandidates>,
    ) -> Self {
        let hints_cell = OnceLock::new();
        let _ = hints_cell.set(opt_hints);
        Self {
            position,
            prior: None,
            prior_in_process_seals: None,
            prior_from_pass_one: false,
            prior_seals: OnceLock::new(),
            prior_post_opt: None,
            stdlib_prior,
            stdlib_seals: OnceLock::new(),
            opt_hints: hints_cell,
            output: Mutex::default(),
            sealed_output: Mutex::default(),
            searched: AtomicBool::new(true),
            pass_reused: AtomicBool::new(false),
            hits: AtomicUsize::new(0),
            record_output: false,
        }
    }

    #[inline]
    pub(super) fn set_opt_hints(&self, hints: Arc<super::verification::PassOneOptHints>) {
        let _ = self.opt_hints.set(hints);
    }

    #[inline]
    pub(super) fn opt_hints(&self) -> Option<&super::verification::PassOneOptHints> {
        self.opt_hints.get().map(Arc::as_ref)
    }

    #[inline]
    pub(super) fn has_prior_from_pass_one(&self) -> bool {
        self.prior_from_pass_one
    }

    #[inline]
    pub(super) fn stdlib_prior_clone(&self) -> Option<ExternalCandidates> {
        self.stdlib_prior.clone()
    }

    #[inline]
    pub(super) fn hits(&self) -> usize {
        self.hits.load(Ordering::Relaxed)
    }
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
                || self.prior_in_process_seals.is_some()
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

    fn decoded_prior_seals(&self) -> &[ObligationEvidenceSeal] {
        if self.prior.is_none() && self.prior_in_process_seals.is_none() {
            return &[];
        }
        self.prior_seals
            .get_or_init(|| {
                if let Some(prior) = &self.prior {
                    prior
                        .decode_machine_seals(self.position)
                        .unwrap_or_default()
                } else if let Some(in_process) = &self.prior_in_process_seals {
                    let mut decoded = in_process.decode_seals(self.position).unwrap_or_default();
                    if !decoded
                        .windows(2)
                        .all(|pair| pair[0].obligation < pair[1].obligation)
                    {
                        retain_unique_obligation_seals(&mut decoded);
                    }
                    decoded
                } else {
                    Vec::new()
                }
            })
            .as_slice()
    }

    pub fn candidate(
        &self,
        machine: MachineId,
        obligation: ObligationId,
        goal: &Proposition,
    ) -> Option<&ObligationEvidenceSeal> {
        let same_program = {
            let records = self.decoded_prior_seals();
            records
                .binary_search_by_key(&obligation, |seal| seal.obligation)
                .ok()
                .and_then(|found_index| records.get(found_index))
                .filter(|seal| {
                    seal.machine == machine && seal.goal_matches(goal).ok() == Some(true)
                })
        };
        same_program.or_else(|| {
            self.stdlib_candidates(obligation)
                .find(|seal| seal.goal_matches(goal).ok() == Some(true))
        })
    }

    /// Pass 2 fallback lookup by exact `(machine, obligation)` ignoring goal
    /// equality so GVN/CopyProp operand substitutions on an obligation-bearing
    /// op can remap and independently kernel-verify Pass 1's seal.
    pub fn candidate_for_grafting(
        &self,
        machine: MachineId,
        obligation: ObligationId,
    ) -> Option<&ObligationEvidenceSeal> {
        if self.record_output
            || !self.prior_from_pass_one
            || !self
                .opt_hints()
                .is_some_and(|hints| !hints.value_substitutions.is_empty())
        {
            return None;
        }
        let records = self.decoded_prior_seals();
        records
            .binary_search_by_key(&obligation, |seal| seal.obligation)
            .ok()
            .and_then(|found_index| records.get(found_index))
            .filter(|seal| seal.machine == machine)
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
    /// branch polarity inversion, `ProofCheckElision` `!(a < b) -> b <= a`, or
    /// GVN/CopyProp operand substitution `v12 -> v5`), graft live Pass 2
    /// conclusions into Pass 1's proof tree and verify the rewritten proof
    /// through the same proof kernel.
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
        machine_values: Option<&terminal_check_tables::MachineValues>,
        seal_mode: super::goals::EvidenceMode,
        verified: Option<&super::VerifiedGoalTable>,
    ) -> Option<super::Discharged> {
        if self.record_output {
            return None;
        }
        let parts = if seal.goal_matches(goal).ok() == Some(true) {
            let bound = self.bind_candidate(seal, machine, obligation, goal)?;
            bound.decode_parts().ok()?
        } else if self.is_pass_one_verified_seal(seal)
            && seal.machine == machine
            && seal.obligation == obligation
        {
            seal.decode_parts().ok()?
        } else {
            return None;
        };
        if parts.proof_evidence.identity.get() != obligation.get() {
            return None;
        }
        let needs_rows = matches!(
            seal_mode,
            super::goals::EvidenceMode::CollectionRequirement
                | super::goals::EvidenceMode::Retained
        );
        let grafted = super::verification::graft_live_subproofs_with_hints(
            &parts.assumptions,
            &parts.axioms,
            &parts.proof_evidence,
            goal,
            live,
            shared_knowledge,
            needs_rows,
            self.opt_hints(),
            machine_values,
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

    fn rebind_batch_parts(
        seal: &ObligationEvidenceSeal,
        obligation: ObligationId,
        from_stdlib: bool,
        parts: &mut terminal_codec::ObligationEvidenceParts,
    ) -> Option<()> {
        if from_stdlib {
            if parts.proof_evidence.identity.get() != seal.obligation.get() {
                return None;
            }
            if seal.obligation != obligation {
                parts.proof_evidence.identity =
                    semantic_vocabulary::EvidenceIdentity::new(obligation.get())?;
            }
        } else if parts.proof_evidence.identity.get() != obligation.get() {
            return None;
        }
        Some(())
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
        let needs_rows = matches!(
            seal_mode,
            super::goals::EvidenceMode::CollectionRequirement
                | super::goals::EvidenceMode::Retained
        );
        let from_stdlib = decoded_slot
            .as_ref()
            .map_or_else(|| self.is_stdlib_seal(seal), |&(_, flag)| flag);
        let try_parts = |candidate_seal: &ObligationEvidenceSeal,
                         mut parts: terminal_codec::ObligationEvidenceParts,
                         is_stdlib: bool|
         -> Option<super::PendingBatchProof> {
            Self::rebind_batch_parts(candidate_seal, obligation, is_stdlib, &mut parts)?;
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
            let reuse_existing_seal =
                matches!(seal_mode, super::goals::EvidenceMode::OperationSafety)
                    && !(is_stdlib
                        && (candidate_seal.machine != machine
                            || candidate_seal.obligation != obligation));
            let existing_seal = reuse_existing_seal.then(|| candidate_seal.clone());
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
        };
        if let Some((parts, is_stdlib)) = decoded_slot.as_ref() {
            let expected_id = if *is_stdlib {
                seal.obligation.get()
            } else {
                obligation.get()
            };
            let rows_ok = parts.proof_evidence.identity.get() == expected_id
                && match live {
                    None => parts.assumptions.is_empty() && parts.axioms.is_empty(),
                    Some(live) => super::goals::resolve_hypothesis_rows_for_certificate(
                        shared_knowledge,
                        &parts.assumptions,
                        &parts.axioms,
                        live,
                        false,
                    )
                    .is_some(),
                };
            if rows_ok
                && let Some((parts, is_stdlib)) = decoded_slot.take()
                && let Some(pending) = try_parts(seal, parts, is_stdlib)
            {
                return Some(pending);
            }
        }
        if !from_stdlib {
            return None;
        }
        // Mirror `verify_candidate`: another occurrence of the same nominal
        // stdlib machine can carry the same goal with different premises.
        self.stdlib_candidates(obligation)
            .filter(|other| other.goal_bytes() == seal.goal_bytes())
            .filter(|other| !std::ptr::eq(*other, seal))
            .find_map(|other| {
                let parts = other.decode_parts().ok()?;
                try_parts(other, parts, true)
            })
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
        let needs_rows = matches!(
            seal_mode,
            super::goals::EvidenceMode::CollectionRequirement
                | super::goals::EvidenceMode::Retained
        );
        let from_stdlib = decoded_slot
            .as_ref()
            .map_or_else(|| self.is_stdlib_seal(seal), |&(_, flag)| flag);
        if let Some((parts, is_stdlib)) = decoded_slot.as_ref() {
            let is_stdlib = *is_stdlib;
            let expected_id = if is_stdlib {
                seal.obligation.get()
            } else {
                obligation.get()
            };
            if parts.proof_evidence.identity.get() == expected_id
                && let Some((assumption_rows, axiom_rows)) =
                    super::goals::resolve_certificate_rows_directly(
                        shared_knowledge,
                        graph,
                        tables,
                        point,
                        &parts.assumptions,
                        &parts.axioms,
                        needs_rows,
                    )?
                && let Some((mut parts, is_stdlib)) = decoded_slot.take()
                && Self::rebind_batch_parts(seal, obligation, is_stdlib, &mut parts).is_some()
            {
                let reuse_existing_seal =
                    matches!(seal_mode, super::goals::EvidenceMode::OperationSafety)
                        && !(is_stdlib
                            && (seal.machine != machine || seal.obligation != obligation));
                let existing_seal = reuse_existing_seal.then(|| seal.clone());
                return Ok(Some(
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
                ));
            }
        }
        if !from_stdlib {
            return Ok(None);
        }
        for other in self
            .stdlib_candidates(obligation)
            .filter(|other| other.goal_bytes() == seal.goal_bytes())
            .filter(|other| !std::ptr::eq(*other, seal))
        {
            let Ok(mut parts) = other.decode_parts() else {
                continue;
            };
            if Self::rebind_batch_parts(other, obligation, true, &mut parts).is_none() {
                continue;
            }
            if let Some((assumption_rows, axiom_rows)) =
                super::goals::resolve_certificate_rows_directly(
                    shared_knowledge,
                    graph,
                    tables,
                    point,
                    &parts.assumptions,
                    &parts.axioms,
                    needs_rows,
                )?
            {
                let reuse_existing_seal =
                    matches!(seal_mode, super::goals::EvidenceMode::OperationSafety)
                        && !(other.machine != machine || other.obligation != obligation);
                let existing_seal = reuse_existing_seal.then(|| other.clone());
                return Ok(Some(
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
                ));
            }
        }
        Ok(None)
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
    ) -> terminal_check_tables::Checked<
        Option<(
            super::Discharged,
            Option<(Vec<Proposition>, Vec<Proposition>)>,
        )>,
    > {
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
        let premises = matches!(seal_mode, super::goals::EvidenceMode::None)
            .then_some((decoded.assumptions, decoded.axioms));
        let discharged = match seal_mode {
            super::goals::EvidenceMode::None => super::Discharged::Verified,
            super::goals::EvidenceMode::OperationSafety => {
                super::Discharged::OperationSeal(Arc::new(seal.clone()))
            }
            super::goals::EvidenceMode::CollectionRequirement
            | super::goals::EvidenceMode::Retained => unreachable!(),
        };
        Ok(Some((discharged, premises)))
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
        if self.record_output || parts.proof_evidence.identity.get() != obligation.get() {
            return Ok(None);
        }
        let needs_rows = matches!(
            seal_mode,
            super::goals::EvidenceMode::CollectionRequirement
                | super::goals::EvidenceMode::Retained
        );
        let Some(grafted) = super::verification::graft_live_subproofs_directly_with_hints(
            shared_knowledge,
            graph,
            tables,
            point,
            &parts.assumptions,
            &parts.axioms,
            &parts.proof_evidence,
            goal,
            needs_rows,
            self.opt_hints(),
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
        machine_values: Option<&terminal_check_tables::MachineValues>,
        seal_mode: super::goals::EvidenceMode,
    ) -> Option<super::PendingBatchProof> {
        if self.record_output || parts.proof_evidence.identity.get() != obligation.get() {
            return None;
        }
        let needs_rows = matches!(
            seal_mode,
            super::goals::EvidenceMode::CollectionRequirement
                | super::goals::EvidenceMode::Retained
        );
        let grafted = super::verification::graft_live_subproofs_with_hints(
            &parts.assumptions,
            &parts.axioms,
            &parts.proof_evidence,
            goal,
            live,
            shared_knowledge,
            needs_rows,
            self.opt_hints(),
            machine_values,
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
        let needs_rows = matches!(
            seal_mode,
            super::goals::EvidenceMode::CollectionRequirement
                | super::goals::EvidenceMode::Retained
        );
        let try_seal =
            |candidate_seal: &ObligationEvidenceSeal| -> Option<super::PendingBatchProof> {
                let mut parts = candidate_seal.decode_parts().ok()?;
                Self::rebind_batch_parts(candidate_seal, obligation, from_stdlib, &mut parts)?;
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
                let reuse_existing_seal =
                    matches!(seal_mode, super::goals::EvidenceMode::OperationSafety)
                        && !(from_stdlib
                            && (candidate_seal.machine != machine
                                || candidate_seal.obligation != obligation));
                let existing_seal = reuse_existing_seal.then(|| candidate_seal.clone());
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
            };
        try_seal(seal).or_else(|| {
            if !from_stdlib {
                return None;
            }
            self.stdlib_candidates(obligation)
                .filter(|other| other.goal_bytes() == seal.goal_bytes())
                .filter(|other| !std::ptr::eq(*other, seal))
                .find_map(try_seal)
        })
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
    fn selected_callers_invalidate_on_any_machine_edit_without_dirtying_unrelated_siblings() {
        let mut prior = graph();
        // Machines 1 and 3 are indirect (`Callee::Selected`) callers; wire the
        // O(N) star-into-first-selected + selected-caller cycle in `body_rev`.
        prior.abi_rev = vec![Vec::new(); 5];
        prior.body_rev = vec![
            vec![1],    // 0 -> first_selected (1)
            vec![3],    // 1 -> next selected (3)
            vec![1],    // 2 -> first_selected (1)
            vec![1, 4], // 3 -> cycle back to 1, plus body reader 4
            vec![1],    // 4 -> first_selected (1)
        ];
        // Unchanged module reuses every machine including indirect callers.
        assert_eq!(
            dirty(&prior, &prior).unwrap(),
            [false, false, false, false, false]
        );
        // Editing unrelated machine 0 invalidates 0, both indirect callers (1, 3),
        // and body reader 4, while keeping unrelated sibling 2 clean.
        let mut edited = prior.clone();
        edited.machines[0].content_sha256[0] ^= 1;
        assert_eq!(
            dirty(&edited, &prior).unwrap(),
            [true, true, false, true, true]
        );
        // Editing indirect caller 1 itself invalidates 1, peer indirect caller 3,
        // and body reader 4, while keeping unrelated siblings 0 and 2 clean.
        let mut edited_selected = prior.clone();
        edited_selected.machines[1].content_sha256[0] ^= 1;
        assert_eq!(
            dirty(&edited_selected, &prior).unwrap(),
            [false, true, false, true, true]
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

    fn mapped_user_dependency_ledger(
        compiler: [u8; 32],
        declarations_digest: [u8; 32],
        machines: Vec<MachineKey>,
        evidence: Vec<Vec<ObligationEvidenceSeal>>,
    ) -> Arc<MappedProofLedger> {
        let prefix = b"user-dep-ledger-test";
        let module = terminal_psi::TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([8; 32]),
        };
        let count = machines.len();
        let ledger = ProofLedger::new(
            ProofIndex {
                compiler_binary_identity: compiler,
                declarations_digest,
                source_digest: [0; 32],
                machines,
                abi_rev: vec![Vec::new(); count],
                body_rev: vec![Vec::new(); count],
            },
            evidence,
        );
        let mut full = prefix.to_vec();
        full.extend(ledger.encode(&[prefix], module).unwrap());
        Arc::new(
            MappedProofLedger::from_owned_verified_artifact(
                Arc::from(full.as_slice()),
                prefix.len(),
                module,
                compiler,
            )
            .unwrap(),
        )
    }

    #[test]
    fn user_dependency_modular_ledger_reuses_by_identity_and_content_across_different_rosters() {
        let lowered = crate::test_pipeline::lower_entry_with_core(
            "machine entry(input: bool8) -> bool8 { !input }",
        );
        let machine = &lowered.module.machines[0];
        let identity = machine_identity_hash(&lowered.module, machine);
        let mut scratch = Vec::new();
        let (abi_hash, content_sha256) = hash_machine_content(machine, &mut scratch).unwrap();
        let valid_seal = truth_seal();
        let shifted_machine_seal = ObligationEvidenceSeal::seal(
            MachineId::new(2).unwrap(),
            ObligationId::new(9).unwrap(),
            &Proposition::Truth,
            &[],
            &[],
            &proof_admission::ProofEvidenceEnvelope {
                identity: semantic_vocabulary::EvidenceIdentity::new(9).unwrap(),
                proof_system_marker: proof_admission::ProofSystemMarker::CURRENT,
                proof: terminal_psi::ProofNode {
                    conclusion: Proposition::Truth,
                    rule: terminal_psi::ProofRule::Primitive(
                        terminal_psi::PrimitiveJudgment::Truth,
                    ),
                },
            },
        )
        .unwrap();

        // 1. User dependency ledger with DIFFERENT machine count (2 vs 1) and
        // DIFFERENT declarations_digest matches by `identity_hash` even on shifted
        // machine & obligation IDs, and re-verifies every seal through the kernel.
        let by_identity = mapped_user_dependency_ledger(
            [0x42; 32],
            [0xdd; 32],
            vec![
                MachineKey {
                    abi_hash: [0xaa; 32],
                    content_sha256: [0xbb; 32],
                    identity_hash: [0xcc; 32],
                },
                MachineKey {
                    abi_hash: [0x11; 32],
                    content_sha256: [0x22; 32],
                    identity_hash: identity,
                },
            ],
            vec![Vec::new(), vec![shifted_machine_seal.clone()]],
        );

        // Foreign compiler identity fails closed.
        let foreign = mapped_user_dependency_ledger(
            [0x99; 32],
            [0xdd; 32],
            vec![MachineKey {
                abi_hash,
                content_sha256,
                identity_hash: identity,
            }],
            vec![vec![valid_seal.clone()]],
        );
        assert!(
            !ProofSession::for_dependency_reuse([0x42; 32], vec![foreign]).has_dependency_ledgers()
        );
        // Zero source_digest is still rejected by `for_stdlib_reuse`.
        assert!(
            !ProofSession::for_stdlib_reuse([0x42; 32], vec![Arc::clone(&by_identity)])
                .has_stdlib_ledgers()
        );

        // 2. Also test exact `(abi_hash, content_sha256)` fallback when `identity_hash`
        // differs (e.g. standalone package root vs imported package path).
        let by_content = mapped_user_dependency_ledger(
            [0x42; 32],
            [0xee; 32],
            vec![
                MachineKey {
                    abi_hash: [0xaa; 32],
                    content_sha256: [0xbb; 32],
                    identity_hash: [0; 32],
                },
                MachineKey {
                    abi_hash,
                    content_sha256,
                    identity_hash: [0; 32],
                },
            ],
            vec![Vec::new(), vec![shifted_machine_seal]],
        );

        for dep_ledger in [by_identity, by_content] {
            for read_only in [false, true] {
                let session = if read_only {
                    ProofSession::for_dependency_reuse([0x42; 32], vec![Arc::clone(&dep_ledger)])
                } else {
                    ProofSession::new([0x42; 32], None)
                        .with_dependency_ledgers(vec![Arc::clone(&dep_ledger)])
                };
                assert!(session.has_dependency_ledgers());
                let batch = Batch::prepare_pass_one(
                    &session,
                    &lowered.module,
                    &lowered.tables,
                    &crate::ProofSearchActivity::default(),
                )
                .unwrap();
                let proofs = &batch.machines[0];
                let live_obligation = ObligationId::new(17).unwrap();
                let candidate = proofs
                    .candidate(valid_seal.machine, live_obligation, &Proposition::Truth)
                    .expect("expected dependency candidate match");
                let verified = proofs.verify_candidate(
                    &PropositionContext::default(),
                    valid_seal.machine,
                    live_obligation,
                    &Proposition::Truth,
                    candidate,
                    None,
                    None,
                    super::super::goals::EvidenceMode::None,
                    None,
                    false,
                );
                assert!(verified.is_some());
                let (reused, hits) = batch.finish();
                assert_eq!((reused, hits), (1, 1));
                assert_eq!(session.pass_one_reuse_stats(), (1, 1));
                if !read_only {
                    // Emitted Mode A modular ledger preserves canonical `identity_hash`.
                    let emitted = session.take_output().unwrap();
                    assert_eq!(emitted.index.machines[0].identity_hash, identity);
                    let recorded = emitted.decode_machine_seals(0).unwrap();
                    assert_eq!(recorded.len(), 1);
                    assert_eq!(recorded[0].machine, valid_seal.machine);
                    assert_eq!(recorded[0].obligation, live_obligation);
                } else {
                    assert!(session.take_output().is_none());
                }
            }
        }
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
        let bool_type = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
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

    #[test]
    fn graft_live_subproofs_handles_gvn_value_substitution_and_proof_elision_and_fails_closed_on_tampered_hints()
     {
        use arena::NumericId;
        use semantic_vocabulary::{
            EvidenceIdentity, IntegerSign, IntegerType, ScalarTerm, ScalarType, ValueId,
        };
        use terminal_check_tables::{
            KnowledgeId, MachineValues,
            values::{ValueOrigin, ValueRow},
        };
        use terminal_psi::{ProofEvidenceEnvelope, ProofSystemMarker};

        let u64_int = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let u64_type = ScalarType::Integer(u64_int);
        let u8_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let bool_type = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);

        let base_left = ValueId::new(1).unwrap();
        let base_right = ValueId::new(2).unwrap();
        let dominant_val = ValueId::new(3).unwrap();
        let replaced_val = ValueId::new(4).unwrap();
        let wrong_val = ValueId::new(5).unwrap();
        let wrong_type_val = ValueId::new(6).unwrap();
        let cmp_id = ValueId::new(7).unwrap();
        let not_id = ValueId::new(8).unwrap();

        let context = PropositionContext::from_value_types([
            (base_left, u64_type),
            (base_right, u64_type),
            (dominant_val, u64_type),
            (replaced_val, u64_type),
            (wrong_val, u64_type),
            (wrong_type_val, u8_type),
            (cmp_id, bool_type),
            (not_id, bool_type),
        ])
        .unwrap();
        let mut machine_values = MachineValues::default();
        for scalar_type in [
            u64_type, u64_type, u64_type, u64_type, u64_type, u8_type, bool_type, bool_type,
        ] {
            machine_values.push(ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position: 0 },
                rigid: None,
            });
        }
        let value_types = [
            u64_type, u64_type, u64_type, u64_type, u64_type, u8_type, bool_type, bool_type,
        ];

        // 1. GVN substitution `replaced_val -> dominant_val` + ProofCheckElision `!(a < b) -> b <= a`.
        let left_term = ScalarTerm::value(base_left, u64_type);
        let right_term = ScalarTerm::value(base_right, u64_type);
        let dominant_term = ScalarTerm::value(dominant_val, u64_type);
        let replaced_term = ScalarTerm::value(replaced_val, u64_type);
        let wrong_term = ScalarTerm::value(wrong_val, u64_type);
        let cmp_term = ScalarTerm::value(cmp_id, bool_type);
        let not_term = ScalarTerm::value(not_id, bool_type);

        // Pass 1 proves `replaced_val <= base_left` from:
        //   assumption: `not_id == true`
        //   axioms: `not_id == !cmp_id`, `cmp_id == (base_left < replaced_val)`
        let pass_one_goal = Proposition::LessOrEqual(replaced_term.clone(), left_term.clone());
        let pass_one_branch = Proposition::Equal(not_term.clone(), ScalarTerm::Boolean(true));
        let pass_one_not_def = Proposition::Equal(
            not_term.clone(),
            ScalarTerm::BooleanNot {
                operand: Box::new(cmp_term.clone()),
            },
        );
        let pass_one_cmp_def = Proposition::Equal(
            cmp_term.clone(),
            ScalarTerm::IntegerLessThan {
                scalar_type: u64_int,
                left: Box::new(left_term.clone()),
                right: Box::new(replaced_term.clone()),
            },
        );
        let pass_one_assumptions = vec![pass_one_branch.clone()];
        let pass_one_axioms = vec![pass_one_not_def, pass_one_cmp_def];
        let mut activity = crate::ProofSearchActivity::default();
        let mut prover = crate::proofs::prove::Prover::from_slice(
            &context,
            crate::proofs::prove::PropositionSlice::Contiguous(&pass_one_assumptions),
            crate::proofs::prove::PropositionSlice::Contiguous(&pass_one_axioms),
            value_types.as_slice(),
            &mut activity,
        );
        let pass_one_tree = prover
            .prove(&pass_one_goal)
            .expect("Pass 1 prover should derive replaced_val <= base_left");
        let pass_one_proof = ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(1).unwrap(),
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof: pass_one_tree,
        };
        assert!(
            proof_admission::verify_proof_evidence_borrowed(
                &context,
                &pass_one_goal,
                &pass_one_assumptions,
                &pass_one_axioms,
                pass_one_proof.as_ref(),
            )
            .is_ok()
        );

        // Pass 2 after GVN (`replaced_val -> dominant_val`) + ProofCheckElision (`not_id = dominant_val <= base_left`):
        let pass_two_goal = Proposition::LessOrEqual(dominant_term.clone(), left_term.clone());
        let pass_two_elided_def = Proposition::Equal(
            not_term.clone(),
            ScalarTerm::IntegerLessOrEqual {
                scalar_type: u64_int,
                left: Box::new(dominant_term.clone()),
                right: Box::new(left_term.clone()),
            },
        );
        let live_pass_two = Hypotheses {
            assumption_rows: vec![KnowledgeId::new(1).unwrap()],
            axiom_rows: vec![KnowledgeId::new(2).unwrap()],
            assumptions: vec![&pass_one_branch],
            axioms: vec![&pass_two_elided_def],
        };
        let valid_hints = super::super::PassOneOptHints {
            value_substitutions: Box::from([(replaced_val, dominant_val)]),
            elided_booleans: Box::from([super::super::ElidedBooleanHint {
                result: not_id,
                kind: super::super::ElidedBooleanKind::NegatedLessThan {
                    negated_comparison: cmp_id,
                    left: base_left,
                    right: dominant_val,
                },
            }]),
        };
        let grafted = super::super::verification::graft_live_subproofs_with_hints(
            &pass_one_assumptions,
            &pass_one_axioms,
            &pass_one_proof,
            &pass_two_goal,
            &live_pass_two,
            None,
            true,
            Some(&valid_hints),
            Some(&machine_values),
        )
        .expect("GVN + ProofCheckElision hint should graft cleanly");
        assert!(
            proof_admission::verify_proof_evidence_borrowed(
                &context,
                &pass_two_goal,
                &grafted.assumptions,
                &grafted.axioms,
                grafted.proof_evidence.as_ref(),
            )
            .is_ok(),
            "grafted GVN + ProofCheckElision certificate must pass proof_admission kernel"
        );

        // Positive 2: Value-equality bridge when `replaced_val` stays live with the same RHS as `dominant_val`.
        let shared_rhs = ScalarTerm::WrappingIntegerAdd {
            scalar_type: u64_int,
            left: Box::new(left_term.clone()),
            right: Box::new(right_term),
        };
        let replaced_def = Proposition::Equal(replaced_term.clone(), shared_rhs.clone());
        let dominant_def = Proposition::Equal(dominant_term, shared_rhs);
        let pass_one_direct_assumption = Proposition::LessOrEqual(replaced_term, left_term.clone());
        let pass_one_direct_proof = ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(2).unwrap(),
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof: terminal_psi::ProofNode {
                conclusion: pass_one_goal.clone(),
                rule: terminal_psi::ProofRule::Assumption { index: 0 },
            },
        };
        let live_shared_rhs = Hypotheses {
            assumption_rows: vec![KnowledgeId::new(1).unwrap()],
            axiom_rows: vec![KnowledgeId::new(2).unwrap(), KnowledgeId::new(3).unwrap()],
            assumptions: vec![&pass_one_direct_assumption],
            axioms: vec![&replaced_def, &dominant_def],
        };
        let bridged = super::super::verification::graft_live_subproofs_with_hints(
            std::slice::from_ref(&pass_one_direct_assumption),
            &[],
            &pass_one_direct_proof,
            &pass_two_goal,
            &live_shared_rhs,
            None,
            true,
            Some(&valid_hints),
            Some(&machine_values),
        )
        .expect("shared-RHS value equality transport should bridge old goal to new goal");
        assert!(
            proof_admission::verify_proof_evidence_borrowed(
                &context,
                &pass_two_goal,
                &bridged.assumptions,
                &bridged.axioms,
                bridged.proof_evidence.as_ref(),
            )
            .is_ok(),
            "value-equality bridged proof must pass proof_admission kernel"
        );

        // Negative twin 1: tampered hint mapping `replaced_val -> wrong_val` (no live premise on `wrong_val`).
        let bogus_goal = Proposition::LessOrEqual(wrong_term, left_term.clone());
        let bogus_hints = super::super::PassOneOptHints {
            value_substitutions: Box::from([(replaced_val, wrong_val)]),
            elided_booleans: valid_hints.elided_booleans.clone(),
        };
        if let Some(candidate) = super::super::verification::graft_live_subproofs_with_hints(
            &pass_one_assumptions,
            &pass_one_axioms,
            &pass_one_proof,
            &bogus_goal,
            &live_pass_two,
            None,
            false,
            Some(&bogus_hints),
            Some(&machine_values),
        ) {
            assert!(
                proof_admission::verify_proof_evidence_borrowed(
                    &context,
                    &bogus_goal,
                    &candidate.assumptions,
                    &candidate.axioms,
                    candidate.proof_evidence.as_ref(),
                )
                .is_err(),
                "tampered value substitution must NEVER pass proof_admission"
            );
        }

        // Negative twin 2: tampered hint mapping `u64` value to `u8` value is filtered out fail-closed.
        let wrong_type_hints = super::super::PassOneOptHints {
            value_substitutions: Box::from([(replaced_val, wrong_type_val)]),
            elided_booleans: Box::default(),
        };
        let wrong_type_goal =
            Proposition::LessOrEqual(ScalarTerm::value(wrong_type_val, u8_type), left_term);
        assert!(
            super::super::verification::graft_live_subproofs_with_hints(
                &pass_one_assumptions,
                &pass_one_axioms,
                &pass_one_proof,
                &wrong_type_goal,
                &live_pass_two,
                None,
                false,
                Some(&wrong_type_hints),
                Some(&machine_values),
            )
            .is_none(),
            "mismatched ScalarType substitution hint must fail closed"
        );
    }
}
