// Evidence seals: the canonical bytes and SHA-256 fingerprint of one obligation's
// accepted evidence, so a later stage can verify that a fact it consumes came with
// proof evidence the proof kernel accepted (`wiki/drafts/designs/stage_trust.md`,
// rule 2).
//
// Each `ObligationEvidenceSeal` pairs `(machine, obligation, goal, assumptions,
// axioms, proof_evidence)` with a domain-separated SHA-256 fingerprint (`DOMAIN`)
// over their canonical wire encoding. `EvidenceSeals` binds a copy-on-write
// `EvidenceSealList` (`Arc<Vec<_>>`) to a `TerminalPsiIdentity` so seals from one
// build can never be reattached to a different module. Companion wire records use
// the separate `PSIOEVD\0` magic (`OPERATION_EVIDENCE_FORMAT_MARKER = 3`) and
// encode/verify in weighted parallel chunks (`weighted_seal_ranges`) when worker
// threads are available.
//
// `EvidenceSealValidator` reconstructs the expected execution goals per machine
// (`MachineEvidenceGoals`) once and checks that every seal's `(machine, obligation)`
// is unique, owned by exactly one `ExecutionSite`, matches the reconstructed
// proposition, and has an intact fingerprint. `project_for_machines` validates the
// entire bundle — including dormant machines — before filtering to a selected subset
// so projection can never hide a damaged, duplicate, or foreign seal.
//
// Scope boundary: decoding and validation check canonical wire shape, fingerprints,
// and module-site correspondence only; they never replay the proof kernel and grant
// no truth, execution, or host-trust authority. Receiving owners separately
// authorize the artifact and attach checked facts to their exact sites.
//
// Provenance: unit tests for seal integrity and proof-rule wire round-trips live in
// `obligation_evidence/tests.rs`; machine projection and site-ownership tests live
// in `obligation_evidence/projection_tests.rs`; parallel precheck and Stage 06
// digest tests live in `precheck_tests` at the bottom of this file.

#[cfg(test)]
use semantic_vocabulary::OperationId;
use semantic_vocabulary::{MachineId, ObligationId, Proposition};
use terminal_psi::{ExecutionSite, ProofEvidenceEnvelope};

use crate::CodecError;
#[cfg(test)]
use crate::semantic_module::Reader;
use crate::semantic_module::{Writer, encode_proposition};
use crate::wire_fields::Field;

pub(crate) mod codec;
mod goals;
mod type_lookup;
mod validator;

pub use codec::{SealHypothesesAndOracle, decode_operation_evidence, encode_operation_evidence};
use codec::{
    decode_operation_evidence_goal, decode_operation_evidence_hypotheses_and_oracle,
    decode_operation_evidence_payload_parts, verify_operation_evidence_oracle_online,
    write_operation_evidence_payload_parts,
};
pub(crate) use codec::{purge_thread_local_scratch, read_seals};
#[cfg(test)]
use goals::WantedObligations;

const DOMAIN: &[u8] = b"psi-obligation-evidence-fingerprint\0";

/// Materialized parts of an [`ObligationEvidenceSeal`], decoded on demand when
/// replaying Section 6 certificates or inspecting proof payloads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObligationEvidenceParts {
    pub goal: Proposition,
    /// The kernel's assumptions, in the order the proof evidence cites them.
    pub assumptions: Vec<Proposition>,
    /// The kernel's semantic axioms, in the order the proof evidence cites them.
    pub axioms: Vec<Proposition>,
    pub proof_evidence: ProofEvidenceEnvelope,
}

/// One accepted obligation's evidence and its fingerprint.
///
/// Separate from the semantic module's bytes. Stores its canonical wire payload
/// (`goal || assumptions || axioms || proof_evidence`) as one compact boxed byte
/// slice instead of unpacked `Proposition`/`ProofNode` trees so Stage 06/07 and
/// `CanonicalTerminalArtifact` avoid holding millions of proof AST nodes in RAM.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObligationEvidenceSeal {
    pub machine: MachineId,
    pub obligation: ObligationId,
    /// Canonical wire bytes for `goal || assumptions || axioms || proof_evidence`.
    pub(crate) payload: Box<[u8]>,
    /// Byte offset inside `payload` immediately after the encoded `goal` proposition.
    pub(crate) goal_end: u32,
    pub fingerprint: [u8; 32],
}

impl ObligationEvidenceSeal {
    /// Seals accepted evidence into canonical wire payload bytes, computing its fingerprint.
    pub fn seal(
        machine: MachineId,
        obligation: ObligationId,
        goal: &Proposition,
        assumptions: &[Proposition],
        axioms: &[Proposition],
        proof_evidence: &ProofEvidenceEnvelope,
    ) -> Result<Self, CodecError> {
        let mut seal = Self::from_unsealed_parts(
            machine,
            obligation,
            goal,
            assumptions,
            axioms,
            proof_evidence,
            [0; 32],
        )?;
        seal.fingerprint = seal.recompute()?;
        Ok(seal)
    }

    /// Builds a seal from parts with an explicit caller-provided fingerprint
    /// (used by tests verifying tampered or stale fingerprints).
    pub fn from_unsealed_parts(
        machine: MachineId,
        obligation: ObligationId,
        goal: &Proposition,
        assumptions: &[Proposition],
        axioms: &[Proposition],
        proof_evidence: &ProofEvidenceEnvelope,
        fingerprint: [u8; 32],
    ) -> Result<Self, CodecError> {
        let mut writer = Writer::default();
        let goal_end = write_operation_evidence_payload_parts(
            &mut writer,
            goal,
            assumptions,
            axioms,
            proof_evidence,
        )?;
        let payload = writer.finish().into_boxed_slice();
        Ok(Self {
            machine,
            obligation,
            payload,
            goal_end,
            fingerprint,
        })
    }

    /// Replaces the encoded payload parts while keeping the existing
    /// `machine`, `obligation`, and `fingerprint`.
    pub fn with_parts(
        self,
        goal: &Proposition,
        assumptions: &[Proposition],
        axioms: &[Proposition],
        proof_evidence: &ProofEvidenceEnvelope,
    ) -> Result<Self, CodecError> {
        Self::from_unsealed_parts(
            self.machine,
            self.obligation,
            goal,
            assumptions,
            axioms,
            proof_evidence,
            self.fingerprint,
        )
    }

    /// Canonical wire bytes for this seal's encoded `goal` proposition.
    pub fn goal_bytes(&self) -> &[u8] {
        &self.payload[..self.goal_end as usize]
    }

    /// Decodes only this seal's `goal` proposition without touching hypotheses
    /// or proof evidence.
    pub fn goal(&self) -> Result<Proposition, CodecError> {
        decode_operation_evidence_goal(self.goal_bytes())
    }

    /// Checks whether this seal's encoded `goal` matches `expected`.
    pub fn goal_matches(&self, expected: &Proposition) -> Result<bool, CodecError> {
        Ok(self.goal()? == *expected)
    }

    /// Whether both `assumptions` and `axioms` are empty, checked in O(1)
    /// directly from the wire counts following the encoded `goal`.
    pub fn has_no_hypotheses(&self) -> bool {
        let start = self.goal_end as usize;
        self.payload.get(start..start + 2) == Some(&[0u8, 0u8])
    }

    /// Decodes only this seal's `(assumptions, axioms)` and zero-copy oracle
    /// bitstream slices without allocating a syntactic `ProofNode` AST.
    pub fn decode_hypotheses_and_oracle(&self) -> Result<SealHypothesesAndOracle<'_>, CodecError> {
        decode_operation_evidence_hypotheses_and_oracle(self)
    }

    /// Verifies oracle bitstream slices directly through `proof-admission`'s
    /// constant-RAM online streaming verifier (zero `ProofNode` AST allocation).
    #[allow(clippy::too_many_arguments)]
    pub fn verify_oracle_streams_online(
        context: &semantic_vocabulary::PropositionContext,
        goal: &Proposition,
        assumptions: &[Proposition],
        seal_axioms: &[Proposition],
        verified_axioms: &[Proposition],
        identity: semantic_vocabulary::EvidenceIdentity,
        proof_system_marker: terminal_psi::ProofSystemMarker,
        bit_bytes: &[u8],
        literal_bytes: &[u8],
    ) -> Result<
        terminal_semantics::proof_admission::AcceptedFactRoute,
        terminal_semantics::proof_admission::EvidenceError,
    > {
        verify_operation_evidence_oracle_online(
            context,
            goal,
            assumptions,
            seal_axioms,
            verified_axioms,
            identity,
            proof_system_marker,
            bit_bytes,
            literal_bytes,
        )
    }

    /// Decodes all payload parts (`goal`, `assumptions`, `axioms`, `proof_evidence`).
    pub fn decode_parts(&self) -> Result<ObligationEvidenceParts, CodecError> {
        decode_operation_evidence_payload_parts(&self.payload)
    }

    /// The fingerprint of the seal's parts as they are now.
    pub fn recompute(&self) -> Result<[u8; 32], CodecError> {
        let total_len = 16usize
            .checked_add(self.payload.len())
            .ok_or(CodecError::NonCanonicalEncoding)?;
        let length = u64::try_from(total_len).map_err(|_| CodecError::NonCanonicalEncoding)?;
        let mut digest = crate::digest_encoder::DomainDigestEncoder::new(DOMAIN);
        digest.raw(&length.to_le_bytes());
        digest.raw(&self.machine.get().to_le_bytes());
        digest.raw(&self.obligation.get().to_le_bytes());
        digest.raw(&self.payload);
        Ok(digest.finish())
    }

    /// Rebinds this verified seal's canonical payload to new `(machine, obligation)`
    /// coordinates without decoding or re-encoding the oracle proof tree.
    pub fn rebind_coordinates(
        &self,
        machine: MachineId,
        obligation: ObligationId,
    ) -> Result<Self, CodecError> {
        let mut rebound = Self {
            machine,
            obligation,
            payload: self.payload.clone(),
            goal_end: self.goal_end,
            fingerprint: [0; 32],
        };
        rebound.fingerprint = rebound.recompute()?;
        Ok(rebound)
    }

    /// Whether the stored fingerprint is the fingerprint of the stored parts.
    pub fn intact(&self) -> Result<bool, CodecError> {
        Ok(self.recompute()? == self.fingerprint)
    }
}

/// Domain separation tag for compact 32-byte Stage 06 non-sealed obligation evidence digests.
pub const STAGE06_OBLIGATION_EVIDENCE_DIGEST_DOMAIN: &[u8] =
    b"omega.stage06-obligation-evidence.v1\0";

/// Computes a canonical, domain-separated 32-byte digest for a kernel-proved
/// Stage 06 obligation `(machine, obligation, goal, proof_evidence)` before
/// heavyweight proof trees are released.
///
/// The digest commits to canonical wire bytes without storing `ProofNode` ASTs
/// and grants no execution or host trust authority (Firewall B).
pub fn stage06_obligation_evidence_digest(
    machine: MachineId,
    obligation: ObligationId,
    goal: &Proposition,
    proof_evidence: &ProofEvidenceEnvelope,
) -> Result<[u8; 32], CodecError> {
    let mut writer = Writer::default();
    writer.id(machine);
    writer.id(obligation);
    encode_proposition(&mut writer, goal)?;
    ProofEvidence::write(&mut writer, proof_evidence)?;
    let encoded = writer.finish();
    let mut digest =
        crate::digest_encoder::DomainDigestEncoder::new(STAGE06_OBLIGATION_EVIDENCE_DIGEST_DOMAIN);
    let length = u64::try_from(encoded.len()).map_err(|_| CodecError::NonCanonicalEncoding)?;
    digest.raw(&length.to_le_bytes());
    digest.raw(&encoded);
    let finished = digest.finish();
    if finished == [0u8; 32] {
        return Err(CodecError::NonCanonicalEncoding);
    }
    Ok(finished)
}

/// Copy-on-write shared list of evidence seals. Cloning is an O(1) `Arc`
/// bump, avoiding deep clones of proof trees across checked-program
/// publication and folded-entry rebinding while preserving value semantics.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EvidenceSealList(std::sync::Arc<Vec<ObligationEvidenceSeal>>);

impl EvidenceSealList {
    pub fn new(seals: Vec<ObligationEvidenceSeal>) -> Self {
        Self(std::sync::Arc::new(seals))
    }

    pub fn as_slice(&self) -> &[ObligationEvidenceSeal] {
        self.0.as_slice()
    }

    pub fn make_mut(&mut self) -> &mut Vec<ObligationEvidenceSeal> {
        std::sync::Arc::make_mut(&mut self.0)
    }

    pub fn into_vec(self) -> Vec<ObligationEvidenceSeal> {
        std::sync::Arc::unwrap_or_clone(self.0)
    }

    pub fn ptr_eq(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0)
    }
}

impl std::ops::Deref for EvidenceSealList {
    type Target = [ObligationEvidenceSeal];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.0.as_slice()
    }
}

impl std::ops::DerefMut for EvidenceSealList {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        std::sync::Arc::make_mut(&mut self.0).as_mut_slice()
    }
}

impl From<Vec<ObligationEvidenceSeal>> for EvidenceSealList {
    fn from(seals: Vec<ObligationEvidenceSeal>) -> Self {
        Self::new(seals)
    }
}

impl PartialEq<Vec<ObligationEvidenceSeal>> for EvidenceSealList {
    fn eq(&self, other: &Vec<ObligationEvidenceSeal>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl PartialEq<[ObligationEvidenceSeal]> for EvidenceSealList {
    fn eq(&self, other: &[ObligationEvidenceSeal]) -> bool {
        self.as_slice() == other
    }
}

impl PartialEq<&[ObligationEvidenceSeal]> for EvidenceSealList {
    fn eq(&self, other: &&[ObligationEvidenceSeal]) -> bool {
        self.as_slice() == *other
    }
}

impl<'a> IntoIterator for &'a EvidenceSealList {
    type Item = &'a ObligationEvidenceSeal;
    type IntoIter = std::slice::Iter<'a, ObligationEvidenceSeal>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

impl<'a> IntoIterator for &'a mut EvidenceSealList {
    type Item = &'a mut ObligationEvidenceSeal;
    type IntoIter = std::slice::IterMut<'a, ObligationEvidenceSeal>;

    fn into_iter(self) -> Self::IntoIter {
        self.make_mut().iter_mut()
    }
}

impl IntoIterator for EvidenceSealList {
    type Item = ObligationEvidenceSeal;
    type IntoIter = std::vec::IntoIter<ObligationEvidenceSeal>;

    fn into_iter(self) -> Self::IntoIter {
        self.into_vec().into_iter()
    }
}

impl EvidenceSealList {
    pub fn shares_storage(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0)
    }

    pub fn downgrade(&self) -> std::sync::Weak<Vec<ObligationEvidenceSeal>> {
        std::sync::Arc::downgrade(&self.0)
    }

    pub fn matches_weak(&self, weak: &std::sync::Weak<Vec<ObligationEvidenceSeal>>) -> bool {
        weak.strong_count() > 0 && std::ptr::eq(std::sync::Arc::as_ptr(&self.0), weak.as_ptr())
    }
}

/// The seals produced beside one in-memory module, bound to that module's
/// identity. A consumer attaches them only to the module they name, so seals
/// from an earlier build never reach a different module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvidenceSeals {
    pub module: crate::TerminalPsiIdentity,
    pub seals: EvidenceSealList,
}

impl EvidenceSeals {
    pub fn for_module(
        module: &terminal_psi::TerminalModule,
        seals: impl Into<EvidenceSealList>,
    ) -> Result<Self, CodecError> {
        Ok(Self {
            module: crate::terminal_psi_identity(module)?,
            seals: seals.into(),
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EvidenceSealValidationError {
    Codec(CodecError),
    ModuleIdentityMismatch,
    UnknownSelectedMachine(MachineId),
    DuplicateSeal {
        machine: MachineId,
        obligation: ObligationId,
    },
    /// No unique execution site owns this seal's obligation.
    UnownedSeal {
        machine: MachineId,
        obligation: ObligationId,
    },
    SealMismatch {
        machine: MachineId,
        site: ExecutionSite,
        obligation: ObligationId,
    },
}

impl std::fmt::Display for EvidenceSealValidationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "cannot attach obligation evidence: {self:?}")
    }
}

impl std::error::Error for EvidenceSealValidationError {}

impl From<CodecError> for EvidenceSealValidationError {
    fn from(error: CodecError) -> Self {
        Self::Codec(error)
    }
}

/// The canonical encoder checked every fingerprint in this immutable bundle.
/// A consumer still checks that each seal belongs to its module and operation.
#[derive(Clone, Debug)]
pub struct EncodedOperationEvidence {
    evidence: std::sync::Arc<EvidenceSeals>,
    validated_module: std::sync::Arc<std::sync::OnceLock<Result<(), EvidenceSealValidationError>>>,
}

struct ExecutionEvidenceGoal {
    site: ExecutionSite,
    obligation: ObligationId,
    proposition: Option<Proposition>,
}

struct MachineEvidenceGoals<'module> {
    machine: &'module terminal_psi::TerminalMachine,
    /// `true` when every block ID and operation ID in `machine` is strictly
    /// increasing (all sites are unique without populating `sites`).
    sites_strictly_unique: bool,
    sites: Vec<ExecutionSite>,
    goals: Vec<ExecutionEvidenceGoal>, // Sorted by `obligation`; `proposition: None` marks a malformed path that still claims ownership.
}

enum PrecheckedIntact {
    Unchecked,
    AllIntact,
}

/// Borrows seals and their original semantic module. Goal reconstruction is
/// shared by whole-bundle projection and receiving operation-fact attachment.
/// This checks correspondence and fingerprints, never kernel derivations.
///
/// Construction indexes the operation goals once per machine with evidence. A
/// receiver may validate only its consumed seals and retain its own unmatched
/// seal refusal; projection must call `validate_all` before dropping any row.
pub struct EvidenceSealValidator<'module, 'seals> {
    seals: &'seals [ObligationEvidenceSeal],
    /// Empty when `seals` is already sorted by `(machine, obligation)` (identity order).
    order: Vec<usize>,
    machines: Vec<MachineEvidenceGoals<'module>>, // Sorted by `machine.id`; built only for machines referenced by `seals`.
    prechecked_intact: PrecheckedIntact, // Avoids re-hashing seals already verified at encode or `precheck_intact`.
}

pub(crate) use psi_callable_encoding::proof_evidence::ProofEvidence;
pub use psi_callable_encoding::proof_evidence::canonical_proof_evidence_bytes;

#[cfg(test)]
mod tests;

#[cfg(test)]
mod projection_tests;

#[cfg(test)]
mod precheck_tests;
