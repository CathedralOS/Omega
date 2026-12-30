// Seals a `TerminalModule` together with its canonical bytes, closed type
// catalog, semantic identity, and host-trust / local-review state.

use semantic_vocabulary::source_selections::BuildCallSite;
use std::sync::Arc;

use terminal_psi::{TerminalModule, TerminalPsiIdentity};

use crate::{ClosedTypeCatalog, CodecError, EvidenceSeals};

/// Source-issued Build operations whose installed host must agree with
/// the checked suspension plan. This authority is local to one invocation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuildTransfer {
    Request(BuildCallSite),
    Wait(BuildCallSite),
}

impl BuildTransfer {
    pub fn site(self) -> BuildCallSite {
        match self {
            Self::Request(site) | Self::Wait(site) => site,
        }
    }
}

#[derive(Debug)]
pub(crate) struct LoadedSemanticBody {
    module: Arc<TerminalModule>,
    bytes: std::sync::OnceLock<Result<Arc<[u8]>, CodecError>>,
    identity: std::sync::OnceLock<TerminalPsiIdentity>,
}

#[derive(Debug)]
pub(crate) struct WireArchiveSemanticBody {
    bytes: Arc<[u8]>,
    identity: TerminalPsiIdentity,
    rehydrated: std::sync::OnceLock<Arc<TerminalModule>>,
}

/// Explicit body state for a sealed module: either an in-memory `Loaded`
/// `TerminalModule` (with lazily materialized wire bytes and identity) or a
/// compact `WireArchive` carrying canonical Format 332 bytes and identity.
#[derive(Debug, Clone)]
pub(crate) enum SemanticBody {
    Loaded(Arc<LoadedSemanticBody>),
    WireArchive(Arc<WireArchiveSemanticBody>),
}

impl SemanticBody {
    fn from_loaded(
        module: TerminalModule,
        bytes: Option<Vec<u8>>,
        identity: Option<TerminalPsiIdentity>,
    ) -> Self {
        let bytes_cell = std::sync::OnceLock::new();
        if let Some(bytes) = bytes {
            let _ = bytes_cell.set(Ok(Arc::from(bytes)));
        }
        let identity_cell = std::sync::OnceLock::new();
        if let Some(identity) = identity {
            let _ = identity_cell.set(identity);
        }
        Self::Loaded(Arc::new(LoadedSemanticBody {
            module: Arc::new(module),
            bytes: bytes_cell,
            identity: identity_cell,
        }))
    }

    fn from_wire_archive(bytes: Vec<u8>, identity: TerminalPsiIdentity) -> Self {
        Self::WireArchive(Arc::new(WireArchiveSemanticBody {
            bytes: Arc::from(bytes),
            identity,
            rehydrated: std::sync::OnceLock::new(),
        }))
    }

    #[cfg(test)]
    pub(crate) fn wire_is_deferred(&self) -> bool {
        match self {
            Self::Loaded(loaded) => loaded.bytes.get().is_none(),
            Self::WireArchive(_) => false,
        }
    }

    #[cfg(test)]
    pub(crate) fn identity_is_deferred(&self) -> bool {
        match self {
            Self::Loaded(loaded) => loaded.identity.get().is_none(),
            Self::WireArchive(_) => false,
        }
    }

    pub(crate) fn loaded_module(&self) -> Option<&TerminalModule> {
        match self {
            Self::Loaded(loaded) => Some(loaded.module.as_ref()),
            Self::WireArchive(archive) => archive.rehydrated.get().map(Arc::as_ref),
        }
    }

    pub(crate) fn module_arc(&self) -> Arc<TerminalModule> {
        match self {
            Self::Loaded(loaded) => Arc::clone(&loaded.module),
            Self::WireArchive(archive) => Arc::clone(archive.rehydrated.get_or_init(|| {
                let decoded = terminal_wire::sealing::decode_verified_module_bytes(&archive.bytes)
                    .expect("compacted WireArchiveSemanticBody bytes must decode");
                Arc::new(decoded)
            })),
        }
    }

    pub(crate) fn module(&self) -> &TerminalModule {
        match self {
            Self::Loaded(loaded) => loaded.module.as_ref(),
            Self::WireArchive(archive) => archive
                .rehydrated
                .get_or_init(|| {
                    let decoded =
                        terminal_wire::sealing::decode_verified_module_bytes(&archive.bytes)
                            .expect("compacted WireArchiveSemanticBody bytes must decode");
                    Arc::new(decoded)
                })
                .as_ref(),
        }
    }

    fn bytes_arc(&self) -> Result<Arc<[u8]>, CodecError> {
        match self {
            Self::Loaded(loaded) => loaded
                .bytes
                .get_or_init(|| {
                    terminal_wire::sealing::encode_closed_execution_module(loaded.module.as_ref())
                        .map(|(bytes, _)| Arc::from(bytes))
                })
                .as_ref()
                .map(Arc::clone)
                .map_err(Clone::clone),
            Self::WireArchive(archive) => Ok(Arc::clone(&archive.bytes)),
        }
    }

    fn bytes(&self) -> Result<&[u8], CodecError> {
        match self {
            Self::Loaded(loaded) => loaded
                .bytes
                .get_or_init(|| {
                    terminal_wire::sealing::encode_closed_execution_module(loaded.module.as_ref())
                        .map(|(bytes, _)| Arc::from(bytes))
                })
                .as_deref()
                .map_err(Clone::clone),
            Self::WireArchive(archive) => Ok(archive.bytes.as_ref()),
        }
    }

    pub(crate) fn identity(&self) -> TerminalPsiIdentity {
        match self {
            Self::Loaded(loaded) => *loaded.identity.get_or_init(|| {
                let module = loaded.module.as_ref();
                TerminalPsiIdentity {
                    vocabulary_marker: module.vocabulary_marker,
                    program_fingerprint: terminal_wire::sealing::encoded_fingerprint(
                        module,
                        self.bytes().expect("validated module must encode"),
                    ),
                }
            }),
            Self::WireArchive(archive) => archive.identity,
        }
    }

    pub(crate) fn same_storage(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Loaded(left), Self::Loaded(right)) => Arc::ptr_eq(left, right),
            (Self::WireArchive(left), Self::WireArchive(right)) => {
                Arc::ptr_eq(left, right) || Arc::ptr_eq(&left.bytes, &right.bytes)
            }
            (Self::Loaded(loaded), Self::WireArchive(archive))
            | (Self::WireArchive(archive), Self::Loaded(loaded)) => loaded
                .bytes
                .get()
                .and_then(|result| result.as_ref().ok())
                .is_some_and(|bytes| Arc::ptr_eq(bytes, &archive.bytes)),
        }
    }

    /// Materialize canonical wire bytes and semantic identity, returning an
    /// explicit `WireArchive` handle that drops the in-memory `TerminalModule`.
    pub(crate) fn compact_to_wire(&self) -> Result<Self, CodecError> {
        match self {
            Self::WireArchive(archive) if archive.rehydrated.get().is_none() => {
                Ok(Self::WireArchive(Arc::clone(archive)))
            }
            Self::WireArchive(archive) => {
                Ok(Self::WireArchive(Arc::new(WireArchiveSemanticBody {
                    bytes: Arc::clone(&archive.bytes),
                    identity: archive.identity,
                    rehydrated: std::sync::OnceLock::new(),
                })))
            }
            Self::Loaded(_) => {
                let bytes = self.bytes_arc()?;
                let identity = self.identity();
                Ok(Self::WireArchive(Arc::new(WireArchiveSemanticBody {
                    bytes,
                    identity,
                    rehydrated: std::sync::OnceLock::new(),
                })))
            }
        }
    }

    fn into_unique_module(self) -> Option<TerminalModule> {
        match self {
            Self::Loaded(loaded) => {
                Arc::into_inner(loaded).and_then(|body| Arc::into_inner(body.module))
            }
            Self::WireArchive(archive) => Arc::into_inner(archive)
                .and_then(|body| body.rehydrated.into_inner())
                .and_then(Arc::into_inner),
        }
    }
}

/// A checked issuer binds rows to immutable storage immediately. Only an
/// external reader needs the fingerprint of that exact storage.
#[derive(Debug)]
pub struct DeferredEvidence {
    origin: SemanticBody,
    rows: crate::EvidenceSealList,
    bound: std::sync::OnceLock<Arc<EvidenceSeals>>,
}

impl DeferredEvidence {
    pub fn bound(&self) -> &Arc<EvidenceSeals> {
        self.bound.get_or_init(|| {
            Arc::new(EvidenceSeals {
                module: self.origin.identity(),
                seals: self.rows.clone(),
            })
        })
    }
}

impl std::ops::Deref for DeferredEvidence {
    type Target = EvidenceSeals;
    fn deref(&self) -> &Self::Target {
        self.bound()
    }
}

impl PartialEq for DeferredEvidence {
    fn eq(&self, other: &Self) -> bool {
        self.rows == other.rows
            && (self.origin.same_storage(&other.origin)
                || self.origin.identity() == other.origin.identity())
    }
}

impl Eq for DeferredEvidence {}

/// Lightweight module header facts retained when a portable
/// `ClosedTerminalModule` streams into compact Format 332 wire bytes so Stage
/// 07 entry custody and metadata validation never rehydrate `TerminalModule`.
#[derive(Debug)]
pub struct CompactPublicationFacts {
    pub is_portable: bool,
    pub machine_ids: Box<[semantic_vocabulary::MachineId]>,
    pub unoptimized_machine_ids: Box<[semantic_vocabulary::MachineId]>,
    pub entry_declarations: Box<[(terminal_psi::TerminalIdentityIndex, Option<Arc<str>>)]>,
    pub calling_policy_requests:
        Box<[Option<(terminal_psi::TerminalIdentityIndex, Option<Arc<str>>)>]>,
}

impl CompactPublicationFacts {
    pub(crate) fn from_module(module: &TerminalModule) -> Self {
        let mut machine_ids: Vec<semantic_vocabulary::MachineId> =
            module.machines.iter().map(|machine| machine.id).collect();
        if !machine_ids.is_sorted() {
            machine_ids.sort_unstable();
        }
        let mut unoptimized_machine_ids: Vec<semantic_vocabulary::MachineId> = module
            .execution
            .unoptimized_behavior
            .iter()
            .map(|body| body.machine)
            .collect();
        if !unoptimized_machine_ids.is_sorted() {
            unoptimized_machine_ids.sort_unstable();
        }
        let entry_declarations: Box<[(terminal_psi::TerminalIdentityIndex, Option<Arc<str>>)]> =
            module
                .interfaces
                .program_entry_contracts
                .iter()
                .map(|contract| {
                    let id = contract.schema_declaration;
                    let text = module.identities.text(id).map(Arc::<str>::from);
                    (id, text)
                })
                .collect();
        let calling_policy_requests: Box<
            [Option<(terminal_psi::TerminalIdentityIndex, Option<Arc<str>>)>],
        > = module
            .interfaces
            .calling_policy_requests
            .iter()
            .map(|request| {
                request.declaration.as_ref().ok().copied().map(|id| {
                    let text = module.identities.text(id).map(Arc::<str>::from);
                    (id, text)
                })
            })
            .collect();
        Self {
            is_portable: module.identities.invocation_scope().is_none(),
            machine_ids: machine_ids.into_boxed_slice(),
            unoptimized_machine_ids: unoptimized_machine_ids.into_boxed_slice(),
            entry_declarations,
            calling_policy_requests,
        }
    }
}

/// Authorizing received bytes spends their load account but must preserve
/// their origin. Native proof verification needs to distinguish them from
/// a module compiled directly in this process.
#[derive(Debug, Clone, Copy)]
enum ModuleAdmission {
    Local,
    Received(terminal_wire::LoadAccount),
    HostAuthorized,
    Contained,
}

/// Controls the lifetime of a locally checked module after portable publication.
/// Both consumers receive the same canonical bytes and identity.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PublicationUse {
    Export,
    Deployment,
}

#[derive(Debug, Clone)]
pub struct ClosedTerminalModule {
    pub(crate) image: SemanticBody,
    types: ClosedTypeCatalog,
    synchronization: crate::synchronization::ClosedSynchronization,
    // A local package review can authorize only its closed, effect-free
    // policy entries. This evidence is never encoded or loaded from bytes.
    package_policies: Option<Arc<[semantic_vocabulary::MachineId]>>, // Sorted for binary search in `admits_package_policy`.
    // Local to the source-issued invocation. No bytes carry this review.
    build_waits: Option<Arc<[BuildTransfer]>>,
    admission: ModuleAdmission,
    /// Sorted `(MachineId, declaration_text)` retained when compacted to wire so
    /// sidecar symbol maps never need to rehydrate the full `TerminalModule`.
    compacted_machine_declarations: Option<Arc<[(semantic_vocabulary::MachineId, Arc<str>)]>>,
    /// Compact module header facts retained when streamed into wire bytes so
    /// Stage 07 custody and publication checks never rehydrate `TerminalModule`.
    publication_facts: Option<Arc<CompactPublicationFacts>>,
}

/// Equality compares the program. Where its bytes came from does not change
/// what they mean; it changes only who may execute them.
impl PartialEq for ClosedTerminalModule {
    fn eq(&self, other: &Self) -> bool {
        self.image.same_storage(&other.image)
            || (self.module() == other.module() && self.types == other.types)
    }
}

impl Eq for ClosedTerminalModule {}

impl ClosedTerminalModule {
    pub fn new(module: TerminalModule) -> Result<Self, CodecError> {
        let types = terminal_wire::sealing::close_execution_module(&module)?;
        Ok(Self::from_parts(
            module,
            None,
            types,
            ModuleAdmission::Local,
        ))
    }

    /// Bind the target closure without walking the executable rows again.
    /// Dependencies refer to existing declarations and introduce no types,
    /// call edges, synchronization sites or changes to publication facts.
    pub fn with_folded_constants(
        &self,
        folded: terminal_psi::FoldedConstantClosure,
    ) -> Result<Self, CodecError> {
        let prior = self.module();
        folded
            .validate(prior)
            .map_err(CodecError::MalformedStructuralFoundation)?;
        if prior.scalars.folded_constants == folded {
            return Ok(self.clone());
        }
        // The public module owns its machine headers. Cloning it shares the
        // immutable block and operation slabs with the portable program.
        let mut module = prior.clone();
        module.scalars.folded_constants = folded;
        let bytes = terminal_wire::sealing::rebind_folded_declarations(
            self.try_semantic_bytes()?,
            &module,
        )?;
        Ok(Self {
            image: SemanticBody::from_loaded(module, Some(bytes), None),
            // Local reviews apply to the exact original program.
            package_policies: None,
            build_waits: None,
            ..self.clone()
        })
    }

    /// Rebind an already-checked portable module's primary entry root for
    /// `target_name` to `entry` without re-running source checking or re-closing
    /// its type catalog.
    pub fn with_program_entry(
        &self,
        target_name: &str,
        entry: semantic_vocabulary::MachineId,
    ) -> Result<Self, CodecError> {
        let prior = self.module();
        if prior.machine(entry).is_none() {
            return Err(CodecError::MalformedStructuralFoundation(
                "rebound program entry does not name a machine in this module",
            ));
        }
        let target_matches = prior
            .program_entry_contract(target_name)
            .is_ok_and(|contract| contract.entry == entry);
        let root_matches =
            prior.entry == Some(semantic_vocabulary::TargetMachineCallable::Machine(entry));
        if target_matches && root_matches {
            return Ok(self.clone());
        }
        let mut module = prior.clone();
        module.entry = Some(semantic_vocabulary::TargetMachineCallable::Machine(entry));
        for contract in &mut module.interfaces.program_entry_contracts {
            if contract.target.as_ref() == target_name {
                contract.entry = entry;
            }
        }
        Ok(Self {
            image: SemanticBody::from_loaded(module, None, None),
            package_policies: None,
            build_waits: None,
            publication_facts: None,
            ..self.clone()
        })
    }

    /// Wraps a verified shipped stdlib Build module whose `ClosedTypeCatalog`
    /// was already constructed during verified wire decoding.
    pub fn from_verified_stdlib_build(module: TerminalModule, types: ClosedTypeCatalog) -> Self {
        Self::from_parts(module, None, types, ModuleAdmission::HostAuthorized)
    }

    /// Constructs a portable `ClosedTerminalModule` directly from streamed
    /// Format 332 wire bytes, closed type catalog, synchronization summary, and
    /// compact machine declarations without retaining an unpacked `TerminalModule`.
    pub(crate) fn from_streamed_wire(
        bytes: Vec<u8>,
        types: ClosedTypeCatalog,
        synchronization: crate::synchronization::ClosedSynchronization,
        identity: TerminalPsiIdentity,
        compacted_machine_declarations: Arc<[(semantic_vocabulary::MachineId, Arc<str>)]>,
        publication_facts: Arc<CompactPublicationFacts>,
    ) -> Self {
        Self {
            synchronization,
            package_policies: None,
            build_waits: None,
            image: SemanticBody::from_wire_archive(bytes, identity),
            types,
            admission: ModuleAdmission::Local,
            compacted_machine_declarations: Some(compacted_machine_declarations),
            publication_facts: Some(publication_facts),
        }
    }

    fn collect_publication_metadata(
        module: &TerminalModule,
    ) -> (
        crate::synchronization::ClosedSynchronization,
        Arc<CompactPublicationFacts>,
        Arc<[(semantic_vocabulary::MachineId, Arc<str>)]>,
    ) {
        let collect_facts_and_decls = || {
            let facts = Arc::new(CompactPublicationFacts::from_module(module));
            let declaration = |machine: &terminal_psi::TerminalMachine| {
                let checked = machine.declaration.as_ref()?;
                let text = module.identities.text(checked.machine.identity())?;
                Some((machine.id, Arc::<str>::from(text)))
            };
            let mut declarations: Vec<_> =
                if module.machines.len() >= 512 && worker_budget::current_workers() > 1 {
                    use worker_budget::prelude::*;
                    module.machines.par_iter().filter_map(declaration).collect()
                } else {
                    module.machines.iter().filter_map(declaration).collect()
                };
            if !declarations.is_sorted_by_key(|(id, _)| *id) {
                declarations.sort_unstable_by_key(|(id, _)| *id);
            }
            (facts, Arc::from(declarations))
        };
        let (synchronization, (facts, declarations)) =
            if module.machines.len() >= 128 && worker_budget::current_workers() > 1 {
                worker_budget::join(
                    || crate::synchronization::ClosedSynchronization::inspect(module),
                    collect_facts_and_decls,
                )
            } else {
                (
                    crate::synchronization::ClosedSynchronization::inspect(module),
                    collect_facts_and_decls(),
                )
            };
        (synchronization, facts, declarations)
    }

    /// Portable publication consumes `module` immediately, streaming its
    /// machines wave-by-wave into canonical Format 332 wire bytes and releasing
    /// unpacked `TerminalModule` bodies so published artifacts retain only the
    /// compact wire image (`~8.8 MiB` on `tools/xtask`) plus small headers.
    pub fn for_publication(module: TerminalModule) -> Result<Self, CodecError> {
        let (synchronization, facts, declarations) = Self::collect_publication_metadata(&module);
        let (bytes, types, identity) =
            terminal_wire::sealing::encode_closed_execution_module_consuming(module)?;
        Ok(Self::from_streamed_wire(
            bytes,
            types,
            synchronization,
            identity,
            declarations,
            facts,
        ))
    }

    /// Completes portable publication from pre-encoded Format 332 wire bytes
    /// without re-encoding. Immediate deployment retains `SemanticBody::Loaded`
    /// until archive compaction; portable export stores `SemanticBody::WireArchive`
    /// directly and releases `module`.
    pub fn for_pre_encoded_publication(
        module: TerminalModule,
        bytes: Vec<u8>,
        types: ClosedTypeCatalog,
        identity: TerminalPsiIdentity,
        consumer: PublicationUse,
    ) -> Self {
        let (synchronization, facts, declarations) = Self::collect_publication_metadata(&module);
        match consumer {
            PublicationUse::Deployment => Self {
                synchronization,
                package_policies: None,
                build_waits: None,
                image: SemanticBody::from_loaded(module, Some(bytes), Some(identity)),
                types,
                admission: ModuleAdmission::Local,
                compacted_machine_declarations: Some(declarations),
                publication_facts: Some(facts),
            },
            PublicationUse::Export => {
                if module.machines.len() >= 512
                    && worker_budget::current_workers() > 1
                    && worker_budget::on_budget_worker()
                {
                    // The wire archive owns all facts needed for sealing. Release the
                    // old bodies on this invocation's pool while publication continues.
                    worker_budget::spawn(move || drop_terminal_module_parallel(module));
                } else {
                    drop(module);
                }
                Self::from_streamed_wire(
                    bytes,
                    types,
                    synchronization,
                    identity,
                    declarations,
                    facts,
                )
            }
        }
    }

    pub fn is_portable(&self) -> bool {
        if let Some(facts) = &self.publication_facts {
            return facts.is_portable;
        }
        self.module().identities.invocation_scope().is_none()
    }

    pub fn invocation_scope(&self) -> Option<&terminal_psi::InvocationCodeScope> {
        if self
            .publication_facts
            .as_ref()
            .is_some_and(|facts| facts.is_portable)
        {
            return None;
        }
        self.module().identities.invocation_scope()
    }

    pub fn publication_facts(&self) -> Option<&CompactPublicationFacts> {
        self.publication_facts.as_deref()
    }

    pub fn from_semantic_bytes(bytes: &[u8]) -> Result<Self, CodecError> {
        Self::from_semantic_bytes_within(bytes, terminal_wire::PsiLoadLimits::default())
    }

    /// Decodes received bytes under the receiving host's load limits. The
    /// module keeps what remains of the work budget for its execution
    /// preparation.
    pub fn from_semantic_bytes_within(
        bytes: &[u8],
        limits: terminal_wire::PsiLoadLimits,
    ) -> Result<Self, CodecError> {
        let mut account = terminal_wire::LoadAccount::open(limits, bytes.len())?;
        Self::decode_within(bytes, &mut account, &[])
    }

    pub(crate) fn decode_within(
        bytes: &[u8],
        account: &mut terminal_wire::LoadAccount,
        seals: &[crate::ObligationEvidenceSeal],
    ) -> Result<Self, CodecError> {
        let (module, types) =
            terminal_wire::sealing::decode_closed_parts_within(bytes, account, seals)?;
        // Keep the verified packed tables for target binding. Reconstructing
        // them from decoded machines would undo the declarations-only splice.
        let identity = TerminalPsiIdentity {
            vocabulary_marker: module.vocabulary_marker,
            program_fingerprint: terminal_wire::sealing::encoded_fingerprint(&module, bytes),
        };
        let closed = Self::from_parts_with_identity(
            module,
            Some(bytes.to_vec()),
            Some(identity),
            types,
            ModuleAdmission::Received(*account),
        );
        Ok(closed)
    }

    /// A received module keeps its load account until execution preparation.
    pub fn load_account(&self) -> Option<terminal_wire::LoadAccount> {
        match self.admission {
            ModuleAdmission::Received(account) => Some(account),
            ModuleAdmission::Local
            | ModuleAdmission::HostAuthorized
            | ModuleAdmission::Contained => None,
        }
    }

    /// Producer trust never turns a decoded program into a locally built one.
    pub const fn is_locally_built(&self) -> bool {
        matches!(self.admission, ModuleAdmission::Local)
    }

    fn from_parts(
        module: TerminalModule,
        bytes: Option<Vec<u8>>,
        types: ClosedTypeCatalog,
        admission: ModuleAdmission,
    ) -> Self {
        Self::from_parts_with_identity(module, bytes, None, types, admission)
    }

    fn from_parts_with_identity(
        module: TerminalModule,
        bytes: Option<Vec<u8>>,
        identity: Option<TerminalPsiIdentity>,
        types: ClosedTypeCatalog,
        admission: ModuleAdmission,
    ) -> Self {
        let synchronization = crate::synchronization::ClosedSynchronization::inspect(&module);
        Self {
            synchronization,
            package_policies: None,
            build_waits: None,
            image: SemanticBody::from_loaded(module, bytes, identity),
            types,
            admission,
            compacted_machine_declarations: None,
            publication_facts: None,
        }
    }

    /// Whether the host must still authorize this program for trusted execution.
    pub const fn requires_host_trust(&self) -> bool {
        matches!(
            self.admission,
            ModuleAdmission::Received(_) | ModuleAdmission::Contained
        )
    }

    /// Whether the host admitted this received module for contained
    /// interpretation only. It still requires producer trust for every other
    /// use, native lowering and optimization included.
    pub const fn admitted_for_contained_interpretation(&self) -> bool {
        matches!(self.admission, ModuleAdmission::Contained)
    }

    /// The same program after the receiving host accepted it. Only the
    /// authorization crate may reach this, after binding its producer trust
    /// to the exact artifact; a repository test keeps every other caller out.
    ///
    /// Received code first passes the execution-only checks that decoding
    /// skips (`terminal_wire::sealing::prepare_received_execution`). They
    /// run once here, so inspection stays cheap and execution never sees a
    /// received module that skipped them.
    pub(crate) fn host_admitted(&self) -> Result<Self, CodecError> {
        self.prepared(ModuleAdmission::HostAuthorized)
    }

    /// The same program admitted for contained interpretation without
    /// producer trust. It passes the same execution-only checks; only the
    /// authorization crate may reach this.
    pub(crate) fn contained_admitted(&self) -> Result<Self, CodecError> {
        self.prepared(ModuleAdmission::Contained)
    }

    // Run execution-only checks once when transitioning out of the received
    // state so inspection stays cheap while execution never sees unchecked code.
    fn prepared(&self, admission: ModuleAdmission) -> Result<Self, CodecError> {
        if let Some(mut account) = self.load_account() {
            terminal_wire::sealing::prepare_received_execution_within(
                self.image.module(),
                &mut account,
            )?;
        }
        Ok(Self {
            admission,
            ..self.clone()
        })
    }

    /// Inspect all pending obligations before preparing the package's
    /// calling policies. This grants no program or callback entry.
    pub fn review_package_inventory(&mut self) -> Result<(), String> {
        if self.requires_host_trust() {
            return Err("package review requires a locally checked module".into());
        }
        let policies = crate::synchronization::package_policies(self.module())?;
        self.package_policies = Some(policies.into());
        Ok(())
    }

    /// Only the compile-time evaluator may use this entry-specific decision.
    pub fn admits_package_policy(&self, entry: semantic_vocabulary::MachineId) -> bool {
        self.package_policies
            .as_ref()
            .is_some_and(|roots| roots.binary_search(&entry).is_ok())
    }

    /// Before selecting providers, a locally admitted program may compute
    /// an ABI plan only with a declared, independently checked policy.
    pub fn admits_published_policy(&self, entry: semantic_vocabulary::MachineId) -> bool {
        !self.requires_host_trust()
            && self.image.module().entry.is_some()
            && self.synchronization.admit_publication().is_ok()
            && crate::synchronization::admits_published_policy_entry(self.module(), entry)
    }

    /// Record the exact preparation requests in emitted order for this local
    /// invocation only. The host still has to install the corresponding imports.
    pub fn review_build_waits(&mut self, waits: &[BuildTransfer]) -> Result<(), String> {
        if self.requires_host_trust() {
            return Err("Build waits require a locally checked module".into());
        }
        crate::synchronization::review_build_waits(self.module(), waits)?;
        self.build_waits = Some(Arc::from(waits));
        Ok(())
    }

    /// Only the checked entry under its own host can use the wait protocol.
    pub fn admits_build_waits(
        &self,
        entry: semantic_vocabulary::MachineId,
        installed: impl Fn(&BuildTransfer) -> bool,
    ) -> bool {
        self.image.module().entry == Some(terminal_psi::TargetMachineCallable::Machine(entry))
            && self
                .build_waits
                .as_ref()
                .is_some_and(|waits| waits.iter().all(installed))
    }

    /// Compatibility data only. This cannot authorize interpretation or lowering.
    pub const fn synchronization_report(&self) -> crate::SynchronizationReport {
        self.synchronization.report
    }

    pub fn module(&self) -> &TerminalModule {
        self.image.module()
    }

    pub fn module_arc(&self) -> Arc<TerminalModule> {
        self.image.module_arc()
    }

    pub fn admit_psi_preparation(&self) -> Result<(), String> {
        self.synchronization.admit_preparation()
    }

    pub fn admit_psi_publication(&self) -> Result<(), String> {
        self.synchronization.admit_publication()
    }

    pub fn first_unreviewed_publication_row(
        &self,
        root: Option<terminal_psi::TargetMachineCallable>,
    ) -> Option<(u64, u8)> {
        let module = self.image.module();
        if root == module.entry {
            self.synchronization.native
        } else {
            crate::synchronization::first_unreviewed_publication_row(module, root)
        }
    }

    /// Unwraps the owned `TerminalModule` when this closed handle holds the
    /// final strong reference, enabling callers to drop large IR tables in parallel.
    pub fn into_unique_module(self) -> Option<TerminalModule> {
        self.image.into_unique_module()
    }

    /// Compact this closed module to its canonical Format 332 wire bytes,
    /// releasing the unpacked in-memory `TerminalModule` while keeping lazy
    /// rehydration and symbol-map declaration coordinates available.
    pub fn compact_to_wire(&self) -> Result<Self, CodecError> {
        let declarations = if let Some(existing) = &self.compacted_machine_declarations {
            Some(Arc::clone(existing))
        } else if let Some(module) = self.image.loaded_module() {
            let mut rows: Vec<(semantic_vocabulary::MachineId, Arc<str>)> = module
                .machines
                .iter()
                .filter_map(|machine| {
                    let declaration = machine.declaration.as_ref()?;
                    let text = module.identities.text(declaration.machine.identity())?;
                    (!text.is_empty()).then(|| (machine.id, Arc::<str>::from(text)))
                })
                .collect();
            if !rows.is_sorted_by_key(|(machine_id, _)| *machine_id) {
                rows.sort_unstable_by_key(|(machine_id, _)| *machine_id);
            }
            Some(rows.into())
        } else {
            None
        };
        let facts = self.publication_facts.clone().or_else(|| {
            self.image
                .loaded_module()
                .map(|module| Arc::new(CompactPublicationFacts::from_module(module)))
        });
        let compacted_image = self.image.compact_to_wire()?;
        Ok(Self {
            image: compacted_image,
            types: self.types.clone(),
            synchronization: self.synchronization,
            package_policies: self.package_policies.clone(),
            build_waits: self.build_waits.clone(),
            admission: self.admission,
            compacted_machine_declarations: declarations,
            publication_facts: facts,
        })
    }

    /// Return the authored declaration text for `machine_id` without rehydrating
    /// a compacted `TerminalModule`.
    pub fn machine_declaration_text(&self, machine_id: semantic_vocabulary::MachineId) -> &str {
        if let Some(module) = self.image.loaded_module() {
            return module
                .machine(machine_id)
                .and_then(|machine| machine.declaration.as_ref())
                .and_then(|declaration| module.identities.text(declaration.machine.identity()))
                .unwrap_or("");
        }
        if let Some(rows) = &self.compacted_machine_declarations {
            return rows
                .binary_search_by_key(&machine_id, |(id, _)| *id)
                .ok()
                .map(|index| rows[index].1.as_ref())
                .unwrap_or("");
        }
        let module = self.module();
        module
            .machine(machine_id)
            .and_then(|machine| machine.declaration.as_ref())
            .and_then(|declaration| module.identities.text(declaration.machine.identity()))
            .unwrap_or("")
    }

    pub const fn closed_types(&self) -> &ClosedTypeCatalog {
        &self.types
    }

    pub fn deferred_evidence(&self, rows: crate::EvidenceSealList) -> DeferredEvidence {
        DeferredEvidence {
            origin: self.image.clone(),
            rows,
            bound: Default::default(),
        }
    }

    pub fn try_semantic_bytes(&self) -> Result<&[u8], CodecError> {
        self.image.bytes()
    }

    pub fn semantic_bytes(&self) -> &[u8] {
        self.try_semantic_bytes()
            .expect("validated module must encode")
    }

    pub fn identity(&self) -> TerminalPsiIdentity {
        self.image.identity()
    }

    /// Binds evidence to this exact closed module without encoding or
    /// closing it again. The owner retains the bytes behind this identity.
    pub fn evidence_seals(&self, seals: impl Into<crate::EvidenceSealList>) -> EvidenceSeals {
        EvidenceSeals {
            module: self.identity(),
            seals: seals.into(),
        }
    }
}

fn drop_terminal_module_parallel(mut module: TerminalModule) {
    use worker_budget::prelude::*;
    std::mem::take(&mut module.machines)
        .into_par_iter()
        .for_each(drop);
    drop(module);
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        CallableContractId, ClosedScalarType, IntegerSign, IntegerType, MachineId, ScalarType,
        StructuralTypeId, ValueId, WidthParameter,
    };
    use terminal_psi::{
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityTableBuilder,
    };

    fn parameterized() -> IntegerType {
        IntegerType::parameterized(
            IntegerSign::Unsigned,
            WidthParameter {
                owner: MachineId::new(1).unwrap(),
                value: ValueId::new(3).unwrap(),
            },
        )
    }

    fn module(integer: IntegerType) -> TerminalModule {
        let mut identities = TerminalIdentityTableBuilder::default();
        let identity = identities.intern("closed_width_test");
        let mut module = TerminalModule::declarations();
        module.identities = identities.build();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: StructuralTypeId::new(1).unwrap(),
                identity,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer)),
                scalar_restriction: None,
                requires: Vec::new(),
            });
        module
    }

    #[test]
    fn closed_callable_membership_follows_the_retained_catalog_through_encoding() {
        use semantic_vocabulary::ContractId;
        use terminal_psi::{
            BoundaryMachineResult, MachineContract, TerminalCallableContract,
            TerminalCallableEnvelope, TerminalCallableTermination, TerminalMachineResult,
        };

        let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let contract = CallableContractId::new(1).unwrap();
        let foreign = CallableContractId::new(2).unwrap();
        let mut module = module(integer);
        let mut identities = TerminalIdentityTableBuilder::default();
        identities.intern("closed_width_test");
        let identity = identities.intern("closed_callable_unit");
        module.identities = identities.build();
        module
            .execution
            .callables
            .contracts
            .push(TerminalCallableContract {
                id: contract,
                identity,
                requirement: None,
                scalar_parameters: Vec::new(),
                parameter_order: Vec::new(),
                structural_parameters: Vec::new(),
                result: BoundaryMachineResult::Unit,
                proof_result: TerminalMachineResult::Unit,
                entry_claim_paths: Vec::new(),
                result_claim_paths: Vec::new(),
                proof: MachineContract::empty(ContractId::new(1).unwrap()),
                evidence_contract: Vec::new(),
                envelope: TerminalCallableEnvelope {
                    service_reach: Vec::new(),
                    invocations: Vec::new(),
                    suspends: false,
                    blocks: false,
                    termination: TerminalCallableTermination::NotGuaranteed,
                },
            });
        let closed = ClosedTerminalModule::new(module).unwrap();
        let decoded = ClosedTerminalModule::from_semantic_bytes(closed.semantic_bytes()).unwrap();
        assert_eq!(closed.identity(), decoded.identity());
        assert_eq!(closed.semantic_bytes(), decoded.semantic_bytes());
        for publication in [&closed, &decoded] {
            assert!(
                publication
                    .module()
                    .execution
                    .callables
                    .contract(contract)
                    .is_some()
            );
            assert_eq!(
                publication
                    .closed_types()
                    .scalar(ScalarType::Callable(contract))
                    .unwrap(),
                ClosedScalarType::Callable(contract),
            );
            assert!(
                publication
                    .closed_types()
                    .scalar(ScalarType::Callable(foreign))
                    .is_err()
            );
            assert_eq!(
                publication
                    .closed_types()
                    .integer(integer)
                    .unwrap()
                    .as_checking(),
                integer
            );
        }
        let without_contract = ClosedTerminalModule::new(self::module(integer)).unwrap();
        assert!(
            without_contract
                .closed_types()
                .scalar(ScalarType::Callable(contract))
                .is_err()
        );
    }

    #[test]
    fn a_dormant_symbolic_type_is_refused_by_the_complete_encoder() {
        assert!(matches!(
            ClosedTerminalModule::new(module(parameterized())),
            Err(CodecError::IntegerWidthClosure(_))
        ));
    }

    #[test]
    fn closing_and_retaining_keep_the_original_module_storage_and_bytes() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let module = module(integer);
        let storage = module.types.structural_types.as_ptr();
        let closed = ClosedTerminalModule::new(module).unwrap();
        let retained = closed.clone();
        assert!(closed.image.wire_is_deferred());
        assert!(closed.image.identity_is_deferred());
        assert_eq!(closed.module().types.structural_types.as_ptr(), storage);
        assert_eq!(retained.module().types.structural_types.as_ptr(), storage);
        assert!(std::ptr::eq(
            closed.semantic_bytes(),
            retained.semantic_bytes()
        ));
        assert!(closed.image.identity_is_deferred());
        assert_eq!(closed.identity(), retained.identity());
        assert_eq!(
            closed.identity(),
            crate::terminal_psi_identity(closed.module()).unwrap()
        );
        assert_eq!(
            closed
                .closed_types()
                .scalar(ScalarType::Integer(integer))
                .unwrap()
                .as_checking(),
            ScalarType::Integer(integer)
        );
        assert!(
            closed
                .closed_types()
                .integer(IntegerType::new(IntegerSign::Unsigned, 13).unwrap())
                .is_err(),
            "an independently closed foreign input is not a retained module leaf"
        );
    }

    #[test]
    fn closed_module_evidence_preserves_the_original_identity_and_seals() {
        let module = module(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let original = EvidenceSeals::for_module(&module, Vec::new()).unwrap();
        let closed = ClosedTerminalModule::new(module).unwrap();
        let evidence = closed.evidence_seals(original.seals.clone());
        assert_eq!(evidence.module, closed.identity());
        assert_eq!(evidence, original);
    }

    #[test]
    fn closed_admission_matches_direct_scan_on_valid_and_tampered_modules() {
        let fixture_bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let decoded = crate::CanonicalTerminalArtifact::from_bytes(fixture_bytes).unwrap();
        let default_root = decoded.semantic_module().entry;
        assert_eq!(
            decoded.admit_psi_preparation(),
            crate::admit_psi_preparation(decoded.semantic_module())
        );
        assert_eq!(decoded.admit_psi_preparation(), Ok(()));
        assert_eq!(
            decoded.first_unreviewed_publication_row(default_root),
            crate::first_unreviewed_publication_row(decoded.semantic_module(), default_root)
        );
        assert_eq!(decoded.first_unreviewed_publication_row(default_root), None);
        // A different entry requires its own admission review.
        assert_eq!(
            decoded.first_unreviewed_publication_row(None),
            crate::first_unreviewed_publication_row(decoded.semantic_module(), None)
        );

        let mut component = decoded.semantic_module().clone();
        component.entry = None;
        let component = ClosedTerminalModule::new(component).unwrap();
        assert_eq!(component.synchronization_report().first, Some((1, 255)));
        assert_eq!(
            component.admit_psi_preparation(),
            crate::admit_psi_preparation(component.module())
        );
        assert_eq!(
            component.first_unreviewed_publication_row(None),
            crate::first_unreviewed_publication_row(component.module(), None)
        );

        let mut tampered_module = decoded.semantic_module().clone();
        tampered_module
            .machines
            .last_mut()
            .unwrap()
            .declared_must_block = true;
        let tampered_closed = ClosedTerminalModule::new(tampered_module).unwrap();
        let tampered_decoded =
            ClosedTerminalModule::from_semantic_bytes(tampered_closed.semantic_bytes()).unwrap();
        let expected_prep = crate::admit_psi_preparation(tampered_decoded.module());
        let expected_native = crate::first_unreviewed_publication_row(
            tampered_decoded.module(),
            tampered_decoded.module().entry,
        );
        assert!(expected_prep.is_err());
        assert!(expected_native.is_some());
        assert_eq!(tampered_closed.admit_psi_preparation(), expected_prep);
        assert_eq!(tampered_decoded.admit_psi_preparation(), expected_prep);
        assert_eq!(
            tampered_decoded.first_unreviewed_publication_row(tampered_decoded.module().entry),
            expected_native
        );
    }

    #[test]
    fn immediate_deployment_preserves_checked_rows_until_archive_compaction() {
        let publish = |consumer| {
            let program = module(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
            let (bytes, types) =
                terminal_wire::sealing::encode_closed_execution_module(&program).unwrap();
            let identity = terminal_psi::TerminalPsiIdentity {
                vocabulary_marker: program.vocabulary_marker,
                program_fingerprint: terminal_wire::sealing::encoded_fingerprint(&program, &bytes),
            };
            ClosedTerminalModule::for_pre_encoded_publication(
                program, bytes, types, identity, consumer,
            )
        };
        let export = publish(super::PublicationUse::Export);
        let deployment = publish(super::PublicationUse::Deployment);
        assert!(matches!(export.image, super::SemanticBody::WireArchive(_)));
        assert!(matches!(deployment.image, super::SemanticBody::Loaded(_)));
        let archive = deployment.compact_to_wire().unwrap();
        assert!(matches!(archive.image, super::SemanticBody::WireArchive(_)));
        assert!(archive.image.loaded_module().is_none());
        assert!(
            export.image.same_storage(&archive.image) || export.identity() == archive.identity()
        );
        assert!(deployment.image.same_storage(&archive.image));
        assert_eq!(export.identity(), deployment.identity());
        assert_eq!(archive.semantic_bytes(), export.semantic_bytes());
        assert_eq!(deployment.module(), export.module());
        assert_eq!(archive.module(), deployment.module());
    }

    #[test]
    fn into_unique_module_returns_module_only_when_uniquely_owned() {
        let module = module(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let closed = ClosedTerminalModule::new(module).unwrap();
        let shared = closed.clone();
        assert!(closed.into_unique_module().is_none());
        assert!(shared.into_unique_module().is_some());
    }
}
