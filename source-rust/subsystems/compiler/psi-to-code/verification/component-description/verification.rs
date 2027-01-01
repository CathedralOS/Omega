// Support module for component-description: verifies every roster, provider
// claim, custody constraint, and obligation in a decoded description against
// the embedded Psi artifact.

use terminal_psi::{TerminalModule, TerminalPsiIdentity};

use crate::inventory::{
    DerivedInventory, component_description_identity, derive_component_inventory_for_artifact,
    identity_text, requirement_contract_identity, requirement_export_identity,
};
use crate::records::{
    ComponentDescription, ComponentEntry, CustodyConstraint, CustodyEvidence, CustodyKind,
    DescriptionDecodeRejection, DescriptionFrontier, EntryEvidence, ExportSurface, ImportSlot,
    InstallationObligation, MAX_COMPONENT_DESCRIPTION_BYTES, ObligationKind, OutgoingAuthority,
    OutgoingAuthorityClass, OutgoingEvidence, RetainedProvider,
};
use crate::retained_plan::{ProviderPlanInput, ProviderPlanInputRow};
use crate::wire_format::decode_component_description_with_artifact;
use ::wire::digest_encoder::{self, hex};

const VERIFIED_COMPONENT_CLOSURE_DOMAIN: &[u8] = b"omega-verified-component-closure-v1";
const VERIFICATION_PROFILE_DOMAIN: &[u8] = b"omega-component-verification-profile-v1";

#[derive(Debug, Clone)]
pub struct ComponentVerificationRequest {
    pub expected_subject: TerminalPsiIdentity,
    pub accepted_schemas: Vec<u32>,
    pub accepted_assumptions: AcceptedComponentAssumptions,
}

// Which environmental premises the verifier may admit (component_publication.md,
// "Consumer acceptance and Build attenuation"). A standalone verifier names the
// exact accepted digests. Product compilation instead verifies everything else
// about the description and leaves the description's own roster pending: the
// consuming project's lock acceptance owns that decision, and root Product
// admission compares the canonical component-assumption rows against it before
// any artifact is produced. Pending is never acceptance; it only moves the
// comparison to the owner that holds the consumer's reviewed rows.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AcceptedComponentAssumptions {
    Exact(Vec<[u8; 32]>),
    PendingConsumerAcceptance,
}

impl ComponentVerificationRequest {
    fn profile_identity(&self, roster: &[[u8; 32]]) -> [u8; 32] {
        use std::borrow::Cow;
        let mut digest = digest_encoder::DomainDigestEncoder::new(VERIFICATION_PROFILE_DOMAIN);
        digest.raw(&self.expected_subject.vocabulary_marker.get().to_le_bytes());
        digest.raw(self.expected_subject.program_fingerprint.as_bytes());
        let schemas: Cow<'_, [u32]> = if self
            .accepted_schemas
            .windows(2)
            .all(|pair| pair[0] < pair[1])
        {
            Cow::Borrowed(&self.accepted_schemas)
        } else {
            let mut owned = self.accepted_schemas.clone();
            if owned.len() > 1 && !owned.is_sorted() {
                owned.sort_unstable();
            }
            owned.dedup();
            Cow::Owned(owned)
        };
        digest.u64(schemas.len() as u64);
        for schema in schemas.as_ref() {
            digest.raw(&schema.to_le_bytes());
        }
        let accepted_source: &[[u8; 32]] = match &self.accepted_assumptions {
            AcceptedComponentAssumptions::Exact(accepted) => accepted.as_slice(),
            AcceptedComponentAssumptions::PendingConsumerAcceptance => roster,
        };
        let accepted: Cow<'_, [[u8; 32]]> =
            if accepted_source.windows(2).all(|pair| pair[0] < pair[1]) {
                Cow::Borrowed(accepted_source)
            } else {
                let mut owned = accepted_source.to_vec();
                if owned.len() > 1 && !owned.is_sorted() {
                    owned.sort_unstable();
                }
                owned.dedup();
                Cow::Owned(owned)
            };
        digest.u64(accepted.len() as u64);
        for assumption in accepted.as_ref() {
            digest.raw(assumption);
        }
        digest.finish()
    }
}

#[derive(Debug)]
pub enum ComponentVerificationRejection {
    Corrupt(DescriptionDecodeRejection),
    IncompatibleSchema {
        schema: u32,
    },
    WrongSubject {
        reconstructed: std::sync::Arc<TerminalPsiIdentity>,
        expected: std::sync::Arc<TerminalPsiIdentity>,
    },
    ArtifactInvalid(std::sync::Arc<str>),
    ProofSection(std::sync::Arc<str>),
    ModuleVerification(std::sync::Arc<str>),
    EarlyFrontier(DescriptionFrontier),
    UnacceptedAssumption([u8; 32]),
    UnboundAssumptionReference([u8; 32]),
    MissingComponentEntry(std::sync::Arc<str>),
    UnexpectedDerivedEntry(std::sync::Arc<str>),
    MissingExport(std::sync::Arc<str>),
    UnexpectedDerivedExport(std::sync::Arc<str>),
    MissingOutgoingAuthority(std::sync::Arc<str>),
    UnexpectedDerivedAuthority(std::sync::Arc<str>),
    InvalidAuthorityEvidence(std::sync::Arc<str>),
    UnsealedProvider(std::sync::Arc<str>),
    SmuggledProviderRequirement(std::sync::Arc<str>),
    UnboundRequirement(std::sync::Arc<str>),
    SmuggledImport(std::sync::Arc<str>),
    ImportContractMismatch(std::sync::Arc<str>),
    MissingCustodyConstraint(std::sync::Arc<str>),
    UnexpectedDerivedCustody(std::sync::Arc<str>),
    MissingServiceBound(std::sync::Arc<str>),
    UnexpectedServiceBound(std::sync::Arc<str>),
    MissingObligation(std::sync::Arc<str>),
    InconsistentProviderClosure(&'static str),
}

impl std::fmt::Display for ComponentVerificationRejection {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Corrupt(rejection) => write!(formatter, "corrupt description: {rejection}"),
            Self::IncompatibleSchema { schema } => {
                write!(formatter, "description schema {schema} is not admitted")
            }
            Self::WrongSubject {
                reconstructed,
                expected,
            } => write!(
                formatter,
                "description subject {reconstructed:?} is not the admitted subject {expected:?}"
            ),
            Self::ArtifactInvalid(detail) => {
                write!(formatter, "embedded artifact is invalid: {detail}")
            }
            Self::ProofSection(detail) => {
                write!(formatter, "embedded proof section failed: {detail}")
            }
            Self::ModuleVerification(detail) => {
                write!(formatter, "embedded module failed verification: {detail}")
            }
            Self::EarlyFrontier(frontier) => write!(
                formatter,
                "description frontier {frontier:?} precedes a closed artifact"
            ),
            Self::UnacceptedAssumption(digest) => {
                write!(formatter, "assumption {} is not accepted", hex(digest))
            }
            Self::UnboundAssumptionReference(digest) => write!(
                formatter,
                "row binds assumption {} absent from the roster",
                hex(digest)
            ),
            Self::MissingComponentEntry(identity) => {
                write!(formatter, "module-derived entry `{identity}` is missing")
            }
            Self::UnexpectedDerivedEntry(identity) => write!(
                formatter,
                "entry `{identity}` claims module-derived evidence the artifact lacks"
            ),
            Self::MissingExport(identity) => {
                write!(formatter, "module-derived export `{identity}` is missing")
            }
            Self::UnexpectedDerivedExport(identity) => write!(
                formatter,
                "export `{identity}` claims a surface the artifact lacks"
            ),
            Self::MissingOutgoingAuthority(identity) => {
                write!(formatter, "outgoing authority `{identity}` is missing")
            }
            Self::UnexpectedDerivedAuthority(identity) => write!(
                formatter,
                "outgoing authority `{identity}` claims a fact the artifact lacks"
            ),
            Self::InvalidAuthorityEvidence(identity) => write!(
                formatter,
                "outgoing authority `{identity}` carries a forbidden evidence kind"
            ),
            Self::UnsealedProvider(identity) => write!(
                formatter,
                "requirement `{identity}` is sealed to a provider outside the roster"
            ),
            Self::SmuggledProviderRequirement(identity) => write!(
                formatter,
                "retained provider claims unrequired requirement `{identity}`"
            ),
            Self::UnboundRequirement(identity) => write!(
                formatter,
                "requirement `{identity}` is neither provider-sealed nor import-bound"
            ),
            Self::SmuggledImport(identity) => write!(
                formatter,
                "import slot `{identity}` names no unsealed requirement"
            ),
            Self::ImportContractMismatch(identity) => write!(
                formatter,
                "import `{identity}` contract digest is not canonical"
            ),
            Self::MissingCustodyConstraint(identity) => {
                write!(formatter, "custody constraint `{identity}` is missing")
            }
            Self::UnexpectedDerivedCustody(identity) => write!(
                formatter,
                "custody `{identity}` claims a fact the artifact lacks"
            ),
            Self::MissingServiceBound(identity) => write!(
                formatter,
                "installation-bound service bound `{identity}` is missing"
            ),
            Self::UnexpectedServiceBound(identity) => write!(
                formatter,
                "service bound `{identity}` names a bound the artifact does not retain"
            ),
            Self::MissingObligation(identity) => {
                write!(formatter, "installation obligation `{identity}` is missing")
            }
            Self::InconsistentProviderClosure(detail) => {
                write!(formatter, "provider closure is inconsistent: {detail}")
            }
        }
    }
}

impl std::error::Error for ComponentVerificationRejection {}

#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedComponent {
    description: ComponentDescription,
    description_identity: [u8; 32], // Domain-separated digest over the exact canonical description bytes.
    closure: [u8; 32], // Commits to both `description_identity` and `request.profile_identity`.
    artifact: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
}

impl VerifiedComponent {
    pub fn subject(&self) -> TerminalPsiIdentity {
        self.artifact.view().identity()
    }

    pub const fn closure(&self) -> &[u8; 32] {
        &self.closure
    }

    pub const fn frontier(&self) -> DescriptionFrontier {
        self.description.frontier
    }

    pub fn module(&self) -> &TerminalModule {
        self.artifact.semantic_module()
    }

    pub fn artifact(&self) -> &terminal_codec::CanonicalTerminalArtifact {
        &self.artifact
    }

    pub fn shared_artifact(&self) -> &std::sync::Arc<terminal_codec::CanonicalTerminalArtifact> {
        &self.artifact
    }

    /// Verification decodes the description's embedded artifact, so that copy
    /// is received code. When the caller already holds the same artifact as
    /// executable code (produced here or authorized by the host), keep that
    /// copy instead; an equal received copy cannot replace it.
    pub fn with_executable_artifact(
        mut self,
        artifact: &std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    ) -> Result<Self, ComponentVerificationRejection> {
        if artifact.requires_host_trust() || artifact.as_ref() != self.artifact.as_ref() {
            return Err(ComponentVerificationRejection::ArtifactInvalid(
                "the executable component artifact differs from its verified description".into(),
            ));
        }
        self.artifact = std::sync::Arc::clone(artifact);
        Ok(self)
    }

    pub fn imports(&self) -> &[ImportSlot] {
        &self.description.imports
    }

    pub fn exports(&self) -> &[ExportSurface] {
        &self.description.exports
    }

    pub fn entries(&self) -> &[ComponentEntry] {
        &self.description.entries
    }

    pub fn outgoing(&self) -> &[OutgoingAuthority] {
        &self.description.outgoing
    }

    pub fn custody(&self) -> &[CustodyConstraint] {
        &self.description.custody
    }

    pub fn providers(&self) -> &[RetainedProvider] {
        &self.description.providers
    }

    pub const fn provider_closure_digest(&self) -> &[u8; 32] {
        &self.description.provider_closure_digest
    }

    pub fn obligations(&self) -> &[InstallationObligation] {
        &self.description.obligations
    }

    pub fn assumptions(&self) -> &[[u8; 32]] {
        &self.description.assumptions
    }

    pub fn encode_native_realization(
        &self,
        locator: [u8; 32],
        stack: InstallationObligation,
    ) -> Result<Vec<u8>, String> {
        if stack.kind != ObligationKind::StackProvision
            || self.description.realization_identity.is_some()
        {
            return Err("expected a portable closure and measured stack provision".into());
        }
        let mut description = self.description.clone();
        description.realization_identity = Some(locator);
        description.obligations.push(stack);
        description.obligations.sort_unstable();
        crate::encode_component_description_checked(&description).map_err(|error| error.to_string())
    }

    /// A native realization adds its image locator and measured stack provision to the reviewed closure.
    pub fn verify_native_realization(
        &self,
        bytes: &[u8],
        locator: [u8; 32],
        stack: &InstallationObligation,
    ) -> Result<(), String> {
        let request = ComponentVerificationRequest {
            expected_subject: self.subject(),
            accepted_schemas: vec![self.description.schema],
            accepted_assumptions: AcceptedComponentAssumptions::Exact(self.assumptions().to_vec()),
        };
        let mut physical = verify_component(bytes, &request)
            .map_err(|reason| reason.to_string())?
            .description;
        if stack.kind != ObligationKind::StackProvision
            || physical.realization_identity.take() != Some(locator)
        {
            return Err("native component description differs from its emitted image locator or stack provision".into());
        }
        let position = physical
            .obligations
            .iter()
            .position(|row| row == stack)
            .ok_or("native component description omits its measured stack provision")?;
        physical.obligations.remove(position);
        if physical != self.description {
            return Err(
                "native component description changes the reviewed portable closure".into(),
            );
        }
        Ok(())
    }

    /// Complete coordinates of the rows that rely on each environmental premise.
    /// The closure commits to the exact subject, description and verification profile.
    pub fn assumption_rows(&self) -> Result<Vec<([u8; 32], Vec<String>)>, &'static str> {
        let mut rows: Vec<([u8; 32], Vec<String>)> = self
            .assumptions()
            .iter()
            .map(|&digest| (digest, Vec::new()))
            .collect();
        if rows.is_empty() {
            return Ok(Vec::new());
        }
        if rows.len() > 1 && !rows.is_sorted_by_key(|row| row.0) {
            rows.sort_unstable_by_key(|row| row.0);
        }
        rows.dedup_by_key(|row| row.0);
        let closure = hex(self.closure());
        let mut bind = |digest, family, kind, identity: &str| {
            let slot = rows
                .binary_search_by_key(&digest, |row| row.0)
                .map_err(|_| "component evidence uses an undeclared assumption")?;
            rows[slot].1.push(format!(
                "{family} {kind} {identity} in verified closure {closure}"
            ));
            Ok::<_, &'static str>(())
        };
        for entry in self.entries() {
            if let EntryEvidence::AssumptionBound(digest) = entry.evidence {
                bind(digest, "entry", entry.kind.tag(), &entry.identity)?;
            }
        }
        for outgoing in self.outgoing() {
            match outgoing.evidence {
                OutgoingEvidence::PhysicalMechanism(digest) => bind(
                    digest,
                    "physical mechanism",
                    outgoing.class.tag(),
                    &outgoing.identity,
                )?,
                OutgoingEvidence::AssumptionBound(digest) => bind(
                    digest,
                    "outgoing authority",
                    outgoing.class.tag(),
                    &outgoing.identity,
                )?,
                OutgoingEvidence::ModuleDerived | OutgoingEvidence::ProviderSealed(_) => {}
            }
        }
        for custody in self.custody() {
            if let CustodyEvidence::AssumptionBound(digest) = custody.evidence {
                bind(digest, "custody", custody.kind.tag(), &custody.identity)?;
            }
        }
        for (_, coordinates) in &mut rows {
            if coordinates.is_empty() {
                return Err("a component assumption has no bound review row");
            }
            if coordinates.len() > 1 {
                coordinates.sort();
                coordinates.dedup();
            }
        }
        Ok(rows)
    }

    pub const fn realization_identity(&self) -> Option<&[u8; 32]> {
        self.description.realization_identity.as_ref()
    }

    /// Match a candidate from this module to its verified, fully qualified export.
    pub fn exports_candidate_at(&self, position: usize) -> bool {
        let module = self.module();
        let Some(candidate) = module.interfaces.provider_candidates.get(position) else {
            return false;
        };
        let export = requirement_export_identity(
            identity_text(module, candidate.requirement_identity),
            identity_text(module, candidate.provider_identity),
            identity_text(module, candidate.candidate_identity),
        );
        if self.description.exports.len() > 8 {
            self.description
                .exports
                .binary_search_by(|surface| surface.identity.as_ref().cmp(export.as_str()))
                .is_ok()
        } else {
            self.description
                .exports
                .iter()
                .any(|surface| surface.identity.as_ref() == export.as_str())
        }
    }
}

pub fn verify_component(
    description_bytes: &[u8],
    request: &ComponentVerificationRequest,
) -> Result<VerifiedComponent, ComponentVerificationRejection> {
    if description_bytes.len() > MAX_COMPONENT_DESCRIPTION_BYTES {
        return Err(ComponentVerificationRejection::Corrupt(
            DescriptionDecodeRejection::RosterBoundExceeded("description byte length"),
        ));
    }
    let (description, artifact) = decode_component_description_with_artifact(description_bytes)
        .map_err(ComponentVerificationRejection::Corrupt)?;
    if !request.accepted_schemas.contains(&description.schema) {
        return Err(ComponentVerificationRejection::IncompatibleSchema {
            schema: description.schema,
        });
    }
    let module = artifact.semantic_module();
    let reconstructed = terminal_codec::terminal_psi_identity(module).map_err(|error| {
        ComponentVerificationRejection::ArtifactInvalid(error.to_string().into())
    })?;
    if reconstructed != request.expected_subject {
        return Err(ComponentVerificationRejection::WrongSubject {
            reconstructed: std::sync::Arc::new(reconstructed),
            expected: std::sync::Arc::new(request.expected_subject),
        });
    }
    if description.frontier != DescriptionFrontier::TerminalArtifactClosure {
        return Err(ComponentVerificationRejection::EarlyFrontier(
            description.frontier,
        ));
    }
    if let AcceptedComponentAssumptions::Exact(accepted) = &request.accepted_assumptions {
        let accepted_roster = AssumptionRoster::new(accepted);
        for &assumption in &description.assumptions {
            if !accepted_roster.contains(assumption) {
                return Err(ComponentVerificationRejection::UnacceptedAssumption(
                    assumption,
                ));
            }
        }
    }

    let inventory = derive_component_inventory_for_artifact(&artifact).map_err(|error| {
        ComponentVerificationRejection::ArtifactInvalid(
            format!("verified module did not admit a component inventory: {error}").into(),
        )
    })?;

    let assumption_roster = AssumptionRoster::new(&description.assumptions);
    check_entries(&description, &inventory, &assumption_roster)?;
    check_exports(&description, &inventory)?;
    let sealed = check_outgoing_with_roster(&description, &inventory, &assumption_roster)?;
    check_providers(&description, module, &inventory, &sealed)?;
    check_service_bounds(&description, &inventory)?;
    check_custody(&description, &inventory, &assumption_roster)?;
    check_imports(&description)?;
    check_obligations(&description, &inventory)?;

    let description_identity = component_description_identity(description_bytes);
    let mut digest = digest_encoder::DomainDigestEncoder::new(VERIFIED_COMPONENT_CLOSURE_DOMAIN);
    digest.raw(&description_identity);
    digest.raw(&request.profile_identity(&description.assumptions));
    let closure = digest.finish();

    Ok(VerifiedComponent {
        description,
        description_identity,
        closure,
        artifact: std::sync::Arc::new(artifact),
    })
}

enum SortedKeySet<'a, T, K> {
    Direct(&'a [T]),
    Owned(Vec<K>),
}

impl<'a, T, K: Ord> SortedKeySet<'a, T, K> {
    fn from_slice(items: &'a [T], key: impl Fn(&'a T) -> K) -> Self {
        let strictly_sorted = items.windows(2).all(|pair| key(&pair[0]) < key(&pair[1]));
        if strictly_sorted {
            return Self::Direct(items);
        }
        let mut owned: Vec<K> = items.iter().map(key).collect();
        if owned.len() > 1 && !owned.is_sorted() {
            owned.sort_unstable();
        }
        owned.dedup();
        Self::Owned(owned)
    }

    #[inline]
    fn contains(&self, target: &K, key: impl Fn(&'a T) -> K) -> bool {
        match self {
            Self::Direct(items) => items.binary_search_by(|item| key(item).cmp(target)).is_ok(),
            Self::Owned(keys) => keys.binary_search(target).is_ok(),
        }
    }
}

macro_rules! check_derived_roster {
    ($description:expr, $inventory:expr, $assumptions:expr, $rows:ident, $evidence:ident, $unexpected:ident, $missing:ident) => {{
        if $inventory.$rows.is_empty() && $description.$rows.is_empty() {
            return Ok(());
        }
        let derived = SortedKeySet::from_slice(&$inventory.$rows, |row| {
            (row.kind.tag(), row.identity.as_ref())
        });
        for row in &$description.$rows {
            let key = (row.kind.tag(), row.identity.as_ref());
            match row.evidence {
                $evidence::ModuleDerived => {
                    if !derived.contains(&key, |item| (item.kind.tag(), item.identity.as_ref())) {
                        return Err(ComponentVerificationRejection::$unexpected(
                            row.identity.clone(),
                        ));
                    }
                }
                $evidence::AssumptionBound(digest) => {
                    $assumptions.require_bound(digest)?;
                }
            }
        }
        let seen = SortedKeySet::from_slice(&$description.$rows, |row| {
            (row.kind.tag(), row.identity.as_ref())
        });
        match derived {
            SortedKeySet::Direct(rows) => {
                for row in rows {
                    let key = (row.kind.tag(), row.identity.as_ref());
                    if !seen.contains(&key, |item| (item.kind.tag(), item.identity.as_ref())) {
                        return Err(ComponentVerificationRejection::$missing(
                            row.identity.clone(),
                        ));
                    }
                }
            }
            SortedKeySet::Owned(keys) => {
                for (tag, identity) in keys {
                    if !seen.contains(&(tag, identity), |item| {
                        (item.kind.tag(), item.identity.as_ref())
                    }) {
                        return Err(ComponentVerificationRejection::$missing(
                            std::sync::Arc::from(identity),
                        ));
                    }
                }
            }
        }
        Ok(())
    }};
}

fn check_entries(
    description: &ComponentDescription,
    inventory: &DerivedInventory,
    assumptions: &AssumptionRoster<'_>,
) -> Result<(), ComponentVerificationRejection> {
    check_derived_roster!(
        description,
        inventory,
        assumptions,
        entries,
        EntryEvidence,
        UnexpectedDerivedEntry,
        MissingComponentEntry
    )
}

fn check_exports(
    description: &ComponentDescription,
    inventory: &DerivedInventory,
) -> Result<(), ComponentVerificationRejection> {
    if inventory.export_contracts.is_empty() && description.exports.is_empty() {
        return Ok(());
    }
    let derived = SortedKeySet::from_slice(&inventory.export_contracts, |contract| {
        contract.identity.as_ref()
    });
    for export in &description.exports {
        if !derived.contains(&export.identity.as_ref(), |contract| {
            contract.identity.as_ref()
        }) {
            return Err(ComponentVerificationRejection::UnexpectedDerivedExport(
                export.identity.clone(),
            ));
        }
    }
    let described =
        SortedKeySet::from_slice(&description.exports, |export| export.identity.as_ref());
    match derived {
        SortedKeySet::Direct(contracts) => {
            for contract in contracts {
                if !described.contains(&contract.identity.as_ref(), |export| {
                    export.identity.as_ref()
                }) {
                    return Err(ComponentVerificationRejection::MissingExport(
                        contract.identity.clone(),
                    ));
                }
            }
        }
        SortedKeySet::Owned(identities) => {
            for identity in identities {
                if !described.contains(&identity, |export| export.identity.as_ref()) {
                    return Err(ComponentVerificationRejection::MissingExport(
                        std::sync::Arc::from(identity),
                    ));
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
fn check_outgoing(
    description: &ComponentDescription,
    inventory: &DerivedInventory,
) -> Result<Vec<(std::sync::Arc<str>, [u8; 32])>, ComponentVerificationRejection> {
    let assumptions = AssumptionRoster::new(&description.assumptions);
    check_outgoing_with_roster(description, inventory, &assumptions)
}

fn check_outgoing_with_roster(
    description: &ComponentDescription,
    inventory: &DerivedInventory,
    assumptions: &AssumptionRoster<'_>,
) -> Result<Vec<(std::sync::Arc<str>, [u8; 32])>, ComponentVerificationRejection> {
    use std::borrow::Cow;
    if description.outgoing.is_empty()
        && inventory.called_requirement_identities.is_empty()
        && inventory.port_writes.is_empty()
        && inventory.register_accesses.is_empty()
        && inventory.concrete_service_reach.is_empty()
    {
        return Ok(Vec::new());
    }
    let mut provider_requirements: Vec<([u8; 32], Vec<&str>)> = description
        .providers
        .iter()
        .map(|provider| {
            let mut reqs: Vec<&str> = provider
                .requirement_identities
                .iter()
                .map(AsRef::as_ref)
                .collect();
            if reqs.len() > 1 && !reqs.is_sorted() {
                reqs.sort_unstable();
            }
            reqs.dedup();
            (provider.plan_digest, reqs)
        })
        .collect();
    if !provider_requirements
        .windows(2)
        .all(|pair| pair[0].0 < pair[1].0)
    {
        if provider_requirements.len() > 1
            && !provider_requirements.is_sorted_by_key(|(digest, _)| *digest)
        {
            provider_requirements.sort_by_key(|(digest, _)| *digest);
        }
        // Keep last entry on duplicate plan_digest to match BTreeMap::from_iter.
        let mut write_index = 0usize;
        for read_index in 0..provider_requirements.len() {
            if write_index > 0
                && provider_requirements[write_index - 1].0 == provider_requirements[read_index].0
            {
                provider_requirements.swap(write_index - 1, read_index);
            } else {
                if write_index != read_index {
                    provider_requirements.swap(write_index, read_index);
                }
                write_index += 1;
            }
        }
        provider_requirements.truncate(write_index);
    }

    // Physical premises bind one exact operation derived from the module.
    let mut derived_keys: Vec<((OutgoingAuthorityClass, Cow<'_, str>), Option<[u8; 32]>)> =
        Vec::with_capacity(
            inventory.called_requirement_identities.len()
                + inventory.port_writes.len()
                + inventory.register_accesses.len()
                + inventory.concrete_service_reach.len(),
        );
    for requirement in &inventory.called_requirement_identities {
        derived_keys.push((
            (
                OutgoingAuthorityClass::BoundaryRequirement,
                Cow::Borrowed(requirement.as_ref()),
            ),
            None,
        ));
    }
    for &(service, port, value) in &inventory.port_writes {
        let identity = format!("port-write:{}:{port}:{value}", service.get());
        derived_keys.push((
            (OutgoingAuthorityClass::PortSpaceWrite, Cow::Owned(identity)),
            Some(crate::inventory::port_mechanism_assumption(
                service, port, value,
            )),
        ));
    }
    for &(service, operation) in &inventory.register_accesses {
        let identity = format!(
            "register-access:{}:{}",
            service.get(),
            operation.catalog_tag()
        );
        derived_keys.push((
            (OutgoingAuthorityClass::RegisterAccess, Cow::Owned(identity)),
            Some(crate::inventory::register_mechanism_assumption(
                service, operation,
            )),
        ));
    }
    for service in &inventory.concrete_service_reach {
        let identity = format!("service-ceiling:{}", service.get());
        derived_keys.push((
            (OutgoingAuthorityClass::ServiceCeiling, Cow::Owned(identity)),
            None,
        ));
    }
    if derived_keys.len() > 1 && !derived_keys.is_sorted_by(|left, right| left.0 <= right.0) {
        derived_keys.sort_by(|left, right| left.0.cmp(&right.0));
    }
    derived_keys.dedup_by(|left, right| left.0 == right.0);

    let mut sealed_by_identity: Vec<(std::sync::Arc<str>, [u8; 32])> = Vec::new();
    for row in &description.outgoing {
        let expected = derived_keys
            .binary_search_by(|((c, id), _)| {
                c.cmp(&row.class)
                    .then_with(|| id.as_ref().cmp(row.identity.as_ref()))
            })
            .ok()
            .map(|idx| &derived_keys[idx].1);
        let derived = expected.is_some();
        match (row.class, row.evidence, derived) {
            (
                OutgoingAuthorityClass::BoundaryRequirement,
                OutgoingEvidence::ModuleDerived,
                true,
            ) => {}
            (
                OutgoingAuthorityClass::BoundaryRequirement,
                OutgoingEvidence::ProviderSealed(plan_digest),
                true,
            ) => {
                let req_index = provider_requirements
                    .binary_search_by_key(&plan_digest, |(digest, _)| *digest)
                    .map_err(|_| {
                        ComponentVerificationRejection::UnsealedProvider(row.identity.clone())
                    })?;
                if provider_requirements[req_index]
                    .1
                    .binary_search(&row.identity.as_ref())
                    .is_err()
                {
                    return Err(ComponentVerificationRejection::UnsealedProvider(
                        row.identity.clone(),
                    ));
                }
                sealed_by_identity.push((row.identity.clone(), plan_digest));
            }
            (OutgoingAuthorityClass::ServiceCeiling, OutgoingEvidence::ModuleDerived, true) => {}
            (
                OutgoingAuthorityClass::PortSpaceWrite | OutgoingAuthorityClass::RegisterAccess,
                OutgoingEvidence::PhysicalMechanism(assumption),
                true,
            ) if expected == Some(&Some(assumption)) => {
                assumptions.require_bound(assumption)?;
            }
            (_, OutgoingEvidence::AssumptionBound(assumption), false) => {
                assumptions.require_bound(assumption)?;
            }
            (_, _, false) => {
                return Err(ComponentVerificationRejection::UnexpectedDerivedAuthority(
                    row.identity.clone(),
                ));
            }
            (_, _, true) => {
                return Err(ComponentVerificationRejection::InvalidAuthorityEvidence(
                    row.identity.clone(),
                ));
            }
        }
    }

    let mut described_keys: Vec<(OutgoingAuthorityClass, &str)> = description
        .outgoing
        .iter()
        .map(|row| (row.class, row.identity.as_ref()))
        .collect();
    if described_keys.len() > 1 && !described_keys.is_sorted() {
        described_keys.sort_unstable();
    }
    described_keys.dedup();
    for ((class, identity), _) in derived_keys {
        if described_keys
            .binary_search(&(class, identity.as_ref()))
            .is_err()
        {
            return Err(ComponentVerificationRejection::MissingOutgoingAuthority(
                std::sync::Arc::from(identity.as_ref()),
            ));
        }
    }

    // Each called requirement reads the first boundary-requirement row that
    // names it, so keep only the first evidence per identity.
    let mut boundary_evidence_by_identity: Vec<(&str, OutgoingEvidence)> = description
        .outgoing
        .iter()
        .filter(|row| row.class == OutgoingAuthorityClass::BoundaryRequirement)
        .map(|row| (row.identity.as_ref(), row.evidence))
        .collect();
    if !boundary_evidence_by_identity
        .windows(2)
        .all(|pair| pair[0].0 < pair[1].0)
    {
        boundary_evidence_by_identity.sort_by_key(|&(identity, _)| identity);
        boundary_evidence_by_identity.dedup_by(|later, earlier| later.0 == earlier.0);
    }
    let mut imported: Vec<&str> = description
        .imports
        .iter()
        .map(|slot| slot.requirement_identity.as_ref())
        .collect();
    if !imported.is_sorted() {
        imported.sort_unstable();
    }
    imported.dedup();
    for requirement in &inventory.called_requirement_identities {
        let ev = boundary_evidence_by_identity
            .binary_search_by_key(&requirement.as_ref(), |&(id, _)| id)
            .ok()
            .map(|idx| boundary_evidence_by_identity[idx].1);
        match ev {
            Some(OutgoingEvidence::ProviderSealed(_)) => {}
            Some(OutgoingEvidence::ModuleDerived) => {
                if imported.binary_search(&requirement.as_ref()).is_err() {
                    return Err(ComponentVerificationRejection::UnboundRequirement(
                        requirement.clone(),
                    ));
                }
            }
            _ => {
                return Err(ComponentVerificationRejection::UnboundRequirement(
                    requirement.clone(),
                ));
            }
        }
    }
    if !sealed_by_identity
        .windows(2)
        .all(|pair| pair[0].0 < pair[1].0)
    {
        sealed_by_identity.sort_by(|left, right| left.0.cmp(&right.0));
        let mut write_index = 0usize;
        for read_index in 0..sealed_by_identity.len() {
            if write_index > 0
                && sealed_by_identity[write_index - 1].0 == sealed_by_identity[read_index].0
            {
                sealed_by_identity[write_index - 1].1 = sealed_by_identity[read_index].1;
            } else {
                if write_index != read_index {
                    sealed_by_identity.swap(write_index, read_index);
                }
                write_index += 1;
            }
        }
        sealed_by_identity.truncate(write_index);
    }
    Ok(sealed_by_identity)
}

fn check_providers(
    description: &ComponentDescription,
    module: &terminal_psi::TerminalModule,
    inventory: &DerivedInventory,
    sealed: &[(std::sync::Arc<str>, [u8; 32])],
) -> Result<(), ComponentVerificationRejection> {
    let called = SortedKeySet::from_slice(&inventory.called_requirement_identities, AsRef::as_ref);
    let mut claimed_requirements: FlatUniqueSet<&str> =
        FlatUniqueSet::with_capacity(inventory.called_requirement_identities.len());
    let mut seen_plan_digests: FlatUniqueSet<[u8; 32]> =
        FlatUniqueSet::with_capacity(description.providers.len());
    let mut export_index: Option<CheckedExportIndex<'_>> = None;
    for provider in &description.providers {
        if !seen_plan_digests.insert(provider.plan_digest) {
            return Err(ComponentVerificationRejection::InconsistentProviderClosure(
                "two retained providers share one plan digest",
            ));
        }
        if provider.plan_digest == [0; 32] {
            return Err(ComponentVerificationRejection::InconsistentProviderClosure(
                "a retained provider carries a zero plan digest",
            ));
        }
        if provider.requirement_identities.is_empty() {
            return Err(ComponentVerificationRejection::InconsistentProviderClosure(
                "a retained provider seals no requirement",
            ));
        }
        let plan = ProviderPlanInput::read(&provider.plan_input, &provider.plan_digest)
            .map_err(ComponentVerificationRejection::InconsistentProviderClosure)?;
        let mut planned: Vec<&str> = plan.rows.iter().map(|row| row.requirement).collect();
        if planned.len() > 1 && !planned.is_sorted() {
            planned.sort_unstable();
        }
        planned.dedup();
        if provider
            .requirement_identities
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
            || provider
                .requirement_identities
                .iter()
                .any(|requirement| planned.binary_search(&requirement.as_ref()).is_err())
        {
            return Err(ComponentVerificationRejection::InconsistentProviderClosure(
                "retained requirement claims are not a canonical subset of the complete committed plan",
            ));
        }
        // The check above proved the claims strictly sorted, so a binary
        // search finds each plan row's claim.
        for row in plan.rows.iter().filter(|row| {
            provider
                .requirement_identities
                .binary_search_by(|claimed| claimed.as_ref().cmp(row.requirement))
                .is_ok()
        }) {
            let requirement = row.requirement;
            if called.contains(&requirement, AsRef::as_ref) {
                let sealed_digest = sealed
                    .binary_search_by(|(id, _)| id.as_ref().cmp(requirement))
                    .ok()
                    .map(|idx| sealed[idx].1);
                match sealed_digest {
                    Some(digest) if digest == provider.plan_digest => {}
                    _ => {
                        return Err(ComponentVerificationRejection::InconsistentProviderClosure(
                            "a called provider requirement is not sealed to that provider's plan",
                        ));
                    }
                }
            } else {
                let indexed = if module.interfaces.provider_candidates.len() > 8 {
                    Some(&*export_index.get_or_insert_with(|| CheckedExportIndex::build(module)))
                } else {
                    None
                };
                if !is_checked_export(module, &plan, row, indexed) {
                    return Err(ComponentVerificationRejection::SmuggledProviderRequirement(
                        std::sync::Arc::from(requirement),
                    ));
                }
            }
            if !claimed_requirements.insert(requirement) {
                return Err(ComponentVerificationRejection::InconsistentProviderClosure(
                    "two providers claim the same requirement",
                ));
            }
        }
    }
    if !description.providers.is_empty() && description.provider_closure_digest == [0; 32] {
        return Err(ComponentVerificationRejection::InconsistentProviderClosure(
            "a nonempty provider roster carries a zero closure digest",
        ));
    }
    Ok(())
}

struct FnvHasher(u64);

impl std::hash::Hasher for FnvHasher {
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 33)
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 ^= u64::from(byte);
            self.0 = self.0.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
}

// Tracks uniqueness without allocating hash buckets when elements arrive in
// strictly ascending order (the common case for canonical wire rosters);
// switches to an open-addressed FNV-1a table on the first out-of-order insert.
struct FlatUniqueSet<T> {
    entries: Vec<T>,
    buckets: Vec<usize>, // Empty in ascending fast-path mode; power-of-two indices into `entries` (with `EMPTY` sentinel) once unordered.
}

impl<T: Ord + Eq + std::hash::Hash> FlatUniqueSet<T> {
    const EMPTY: usize = usize::MAX;

    fn with_capacity(expected_len: usize) -> Self {
        Self {
            entries: Vec::with_capacity(expected_len),
            buckets: Vec::new(),
        }
    }

    fn hash_value(value: &T) -> usize {
        use std::hash::Hasher;
        let mut hasher = FnvHasher(0xcbf2_9ce4_8422_2325);
        value.hash(&mut hasher);
        hasher.finish() as usize
    }

    fn rebuild_buckets(&mut self, min_buckets: usize) {
        let bucket_count = min_buckets.next_power_of_two().max(16);
        let mask = bucket_count - 1;
        self.buckets.clear();
        self.buckets.resize(bucket_count, Self::EMPTY);
        for (entry_index, entry) in self.entries.iter().enumerate() {
            let mut slot = Self::hash_value(entry) & mask;
            while self.buckets[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = entry_index;
        }
    }

    fn insert(&mut self, value: T) -> bool {
        if self.buckets.is_empty() {
            match self.entries.last() {
                None => {
                    self.entries.push(value);
                    return true;
                }
                Some(last) if *last < value => {
                    self.entries.push(value);
                    return true;
                }
                Some(last) if *last == value => return false,
                Some(_) => {
                    let target_buckets = self
                        .entries
                        .capacity()
                        .max(self.entries.len() + 1)
                        .saturating_mul(2);
                    self.rebuild_buckets(target_buckets);
                }
            }
        } else if (self.entries.len() + 1).saturating_mul(2) > self.buckets.len() {
            self.rebuild_buckets(self.buckets.len().saturating_mul(2));
        }

        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_value(&value) & mask;
        loop {
            let existing_index = self.buckets[slot];
            if existing_index == Self::EMPTY {
                let entry_index = self.entries.len();
                self.entries.push(value);
                self.buckets[slot] = entry_index;
                return true;
            }
            if self.entries[existing_index] == value {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }
}

struct CheckedExportIndex<'module> {
    by_key: Vec<(
        (&'module str, &'module str, &'module str),
        &'module terminal_psi::ProviderCandidateConformance,
    )>,
}

impl<'module> CheckedExportIndex<'module> {
    fn build(module: &'module terminal_psi::TerminalModule) -> Self {
        let mut by_key = module
            .interfaces
            .provider_candidates
            .iter()
            .filter_map(|candidate| {
                let req = module
                    .identities
                    .text(candidate.source_requirement_identity)?;
                let provider = module.identities.text(candidate.provider_identity)?;
                let machine = module
                    .identities
                    .text(candidate.source_candidate_identity)?;
                Some(((req, provider, machine), candidate))
            })
            .collect::<Vec<_>>();
        if by_key.len() > 1 && !by_key.is_sorted_by_key(|&(key, _)| key) {
            by_key.sort_unstable_by_key(|&(key, _)| key);
        }
        Self { by_key }
    }

    fn candidates(
        &self,
        requirement: &str,
        provider: &str,
        machine: &str,
    ) -> &[(
        (&'module str, &'module str, &'module str),
        &'module terminal_psi::ProviderCandidateConformance,
    )] {
        let key = (requirement, provider, machine);
        let start = self.by_key.partition_point(|&(k, _)| k < key);
        let len = self.by_key[start..].partition_point(|&(k, _)| k == key);
        &self.by_key[start..start + len]
    }
}

fn candidate_matches_checked_export(
    module: &terminal_psi::TerminalModule,
    candidate: &terminal_psi::ProviderCandidateConformance,
    machine: &str,
    package: Option<[u8; 32]>,
) -> bool {
    candidate
        .source_candidate_package_identity
        .map(|identity| identity.digest())
        == package
        && module
            .identities
            .text(candidate.provider_declaration.identity())
            .is_some_and(|identity| !identity.is_empty())
        && module
            .machine(candidate.candidate)
            .and_then(|body| body.declaration.as_ref())
            .is_some_and(|declaration| {
                module.identities.text(declaration.callable)
                    == module.identities.text(candidate.candidate_identity)
                    && module.identities.text(
                        declaration
                            .specialization
                            .as_ref()
                            .map_or(declaration.callable, |specialization| {
                                specialization.template_callable
                            }),
                    ) == Some(machine)
            })
}

fn is_checked_export(
    module: &terminal_psi::TerminalModule,
    plan: &ProviderPlanInput<'_>,
    row: &ProviderPlanInputRow<'_>,
    index: Option<&CheckedExportIndex<'_>>,
) -> bool {
    let Some((machine, package)) = row.checked_adapter else {
        return false;
    };
    if plan.provider.is_empty()
        || plan.provider_package != package
        || plan.origin_package != package
    {
        return false;
    }
    if let Some(index) = index {
        let mut candidates = index
            .candidates(row.requirement, plan.provider, machine)
            .iter()
            .map(|&(_, candidate)| candidate)
            .filter(|candidate| {
                candidate_matches_checked_export(module, candidate, machine, package)
            });
        candidates.next().is_some() && candidates.next().is_none()
    } else {
        let mut candidates = module
            .interfaces
            .provider_candidates
            .iter()
            .filter(|candidate| {
                module
                    .identities
                    .text(candidate.source_requirement_identity)
                    == Some(row.requirement)
                    && module.identities.text(candidate.provider_identity) == Some(plan.provider)
                    && module.identities.text(candidate.source_candidate_identity) == Some(machine)
                    && candidate_matches_checked_export(module, candidate, machine, package)
            });
        candidates.next().is_some() && candidates.next().is_none()
    }
}

fn check_custody(
    description: &ComponentDescription,
    inventory: &DerivedInventory,
    assumptions: &AssumptionRoster<'_>,
) -> Result<(), ComponentVerificationRejection> {
    check_derived_roster!(
        description,
        inventory,
        assumptions,
        custody,
        CustodyEvidence,
        UnexpectedDerivedCustody,
        MissingCustodyConstraint
    )
}

fn check_service_bounds(
    description: &ComponentDescription,
    inventory: &DerivedInventory,
) -> Result<(), ComponentVerificationRejection> {
    if inventory.service_bounds.is_empty() && description.service_bounds.is_empty() {
        return Ok(());
    }
    let derived = SortedKeySet::from_slice(&inventory.service_bounds, |row| row);
    let declared = SortedKeySet::from_slice(&description.service_bounds, |row| row);
    match &derived {
        SortedKeySet::Direct(rows) => {
            for row in *rows {
                if !declared.contains(&row, |item| item) {
                    return Err(ComponentVerificationRejection::MissingServiceBound(
                        row.requirement_identity.clone(),
                    ));
                }
            }
        }
        SortedKeySet::Owned(rows) => {
            for row in rows {
                if !declared.contains(row, |item| item) {
                    return Err(ComponentVerificationRejection::MissingServiceBound(
                        row.requirement_identity.clone(),
                    ));
                }
            }
        }
    }
    match &declared {
        SortedKeySet::Direct(rows) => {
            for row in *rows {
                if !derived.contains(&row, |item| item) {
                    return Err(ComponentVerificationRejection::UnexpectedServiceBound(
                        row.requirement_identity.clone(),
                    ));
                }
            }
        }
        SortedKeySet::Owned(rows) => {
            for row in rows {
                if !derived.contains(row, |item| item) {
                    return Err(ComponentVerificationRejection::UnexpectedServiceBound(
                        row.requirement_identity.clone(),
                    ));
                }
            }
        }
    }
    Ok(())
}

fn check_imports(description: &ComponentDescription) -> Result<(), ComponentVerificationRejection> {
    let mut unsealed: Vec<&str> = description
        .outgoing
        .iter()
        .filter(|row| {
            row.class == OutgoingAuthorityClass::BoundaryRequirement
                && matches!(row.evidence, OutgoingEvidence::ModuleDerived)
        })
        .map(|row| row.identity.as_ref())
        .collect();
    if unsealed.is_empty() && description.imports.is_empty() {
        return Ok(());
    }
    if unsealed.len() > 1 && !unsealed.is_sorted() {
        unsealed.sort_unstable();
    }
    unsealed.dedup();
    let mut slotted: Vec<&str> = Vec::with_capacity(description.imports.len());
    for slot in &description.imports {
        if unsealed
            .binary_search(&slot.requirement_identity.as_ref())
            .is_err()
        {
            return Err(ComponentVerificationRejection::SmuggledImport(
                slot.requirement_identity.clone(),
            ));
        }
        if slot.contract_identity != requirement_contract_identity(&slot.requirement_identity) {
            return Err(ComponentVerificationRejection::ImportContractMismatch(
                slot.requirement_identity.clone(),
            ));
        }
        slotted.push(slot.requirement_identity.as_ref());
    }
    if slotted.len() > 1 && !slotted.is_sorted() {
        slotted.sort_unstable();
    }
    slotted.dedup();
    for requirement in unsealed {
        if slotted.binary_search(&requirement).is_err() {
            return Err(ComponentVerificationRejection::UnboundRequirement(
                std::sync::Arc::from(requirement),
            ));
        }
    }
    Ok(())
}

fn check_obligations(
    description: &ComponentDescription,
    inventory: &DerivedInventory,
) -> Result<(), ComponentVerificationRejection> {
    let has_root_introduction = inventory
        .custody
        .iter()
        .any(|row| row.kind == CustodyKind::ProgramLocalRootIntroduction);
    if description.imports.is_empty() && description.providers.is_empty() && !has_root_introduction
    {
        return Ok(());
    }
    let present = SortedKeySet::from_slice(&description.obligations, |obligation| {
        (obligation.kind.tag(), obligation.identity.as_ref())
    });
    let require = |kind: ObligationKind, identity: &str| {
        if !present.contains(&(kind.tag(), identity), |obligation| {
            (obligation.kind.tag(), obligation.identity.as_ref())
        }) {
            return Err(ComponentVerificationRejection::MissingObligation(
                std::sync::Arc::from(identity),
            ));
        }
        Ok(())
    };
    for slot in &description.imports {
        require(
            ObligationKind::ImportBinding,
            slot.requirement_identity.as_ref(),
        )?;
    }
    if !description.providers.is_empty() {
        const PROVIDER_OCCURRENCE_PREFIX: &str = "provider-occurrence:";
        let mut provider_occurrence = String::with_capacity(PROVIDER_OCCURRENCE_PREFIX.len() + 64);
        provider_occurrence.push_str(PROVIDER_OCCURRENCE_PREFIX);
        for provider in &description.providers {
            provider_occurrence.truncate(PROVIDER_OCCURRENCE_PREFIX.len());
            for byte in provider.plan_digest {
                const HEX_DIGITS: &[u8; 16] = b"0123456789abcdef";
                provider_occurrence.push(HEX_DIGITS[(byte >> 4) as usize] as char);
                provider_occurrence.push(HEX_DIGITS[(byte & 0x0f) as usize] as char);
            }
            require(
                ObligationKind::ProviderOccurrence,
                provider_occurrence.as_str(),
            )?;
        }
    }
    if has_root_introduction {
        for row in &inventory.custody {
            if row.kind == CustodyKind::ProgramLocalRootIntroduction {
                require(ObligationKind::ResourceAdmission, row.identity.as_ref())?;
            }
        }
    }
    Ok(())
}

enum AssumptionRoster<'a> {
    Linear(&'a [[u8; 32]]),         // <= 8 digests; avoids sorting/allocation.
    SortedBorrowed(&'a [[u8; 32]]), // > 8 digests already sorted; binary_search in place.
    SortedOwned(Vec<[u8; 32]>),     // > 8 unsorted digests; owned sorted copy for binary_search.
}

impl<'a> AssumptionRoster<'a> {
    fn new(roster: &'a [[u8; 32]]) -> Self {
        if roster.len() <= 8 {
            Self::Linear(roster)
        } else if roster.is_sorted() {
            Self::SortedBorrowed(roster)
        } else {
            let mut sorted = roster.to_vec();
            sorted.sort_unstable();
            Self::SortedOwned(sorted)
        }
    }

    fn contains(&self, digest: [u8; 32]) -> bool {
        match self {
            Self::Linear(slice) => slice.contains(&digest),
            Self::SortedBorrowed(slice) => slice.binary_search(&digest).is_ok(),
            Self::SortedOwned(vec) => vec.binary_search(&digest).is_ok(),
        }
    }

    fn require_bound(&self, digest: [u8; 32]) -> Result<(), ComponentVerificationRejection> {
        if !self.contains(digest) {
            return Err(ComponentVerificationRejection::UnboundAssumptionReference(
                digest,
            ));
        }
        Ok(())
    }
}

#[cfg(test)]
mod outgoing_premises {
    use super::*;

    #[test]
    fn a_port_mechanism_binds_its_exact_checked_operation() {
        let (mut description, artifact) =
            decode_component_description_with_artifact(&crate::tests::provider_free_component())
                .unwrap();
        let mut inventory = derive_component_inventory_for_artifact(&artifact).unwrap();
        let service = semantic_vocabulary::ServiceId::new(1).unwrap();
        inventory.port_writes.push((service, 7, 1));
        let exact = crate::inventory::port_mechanism_assumption(service, 7, 1);
        let other = crate::inventory::port_mechanism_assumption(service, 7, 2);
        description.assumptions.extend([exact, other]);
        let identity: std::sync::Arc<str> = format!("port-write:{}:7:1", service.get()).into();
        description.outgoing.push(OutgoingAuthority {
            class: OutgoingAuthorityClass::PortSpaceWrite,
            identity: identity.clone(),
            evidence: OutgoingEvidence::PhysicalMechanism(exact),
        });
        assert!(check_outgoing(&description, &inventory).is_ok());
        // Knowing which operation occurs does not establish what the device does.
        // Both a different premise and an omitted environmental premise must be refused.
        for evidence in [
            OutgoingEvidence::PhysicalMechanism(other),
            OutgoingEvidence::ModuleDerived,
        ] {
            description.outgoing.last_mut().unwrap().evidence = evidence;
            assert!(matches!(check_outgoing(&description, &inventory),
                Err(ComponentVerificationRejection::InvalidAuthorityEvidence(rejected)) if rejected == identity));
        }
    }

    #[test]
    fn duplicate_outgoing_boundary_rows_keep_first_evidence_and_last_sealed_digest() {
        let (mut description, artifact) =
            decode_component_description_with_artifact(&crate::tests::provider_free_component())
                .unwrap();
        let mut inventory = derive_component_inventory_for_artifact(&artifact).unwrap();
        let req_a: std::sync::Arc<str> = std::sync::Arc::from("req::alpha");
        let req_b: std::sync::Arc<str> = std::sync::Arc::from("req::beta");
        let digest_first = [0x11; 32];
        let digest_second = [0x22; 32];
        inventory
            .called_requirement_identities
            .extend([req_b.clone(), req_a.clone()]);
        description.providers.extend([
            RetainedProvider {
                report_identity: 1,
                plan_digest: digest_first,
                plan_input: Vec::new(),
                requirement_identities: vec![req_a.clone(), req_b.clone()],
            },
            RetainedProvider {
                report_identity: 2,
                plan_digest: digest_second,
                plan_input: Vec::new(),
                requirement_identities: vec![req_a.clone()],
            },
        ]);
        description.outgoing.extend([
            OutgoingAuthority {
                class: OutgoingAuthorityClass::BoundaryRequirement,
                identity: req_b.clone(),
                evidence: OutgoingEvidence::ProviderSealed(digest_first),
            },
            OutgoingAuthority {
                class: OutgoingAuthorityClass::BoundaryRequirement,
                identity: req_a.clone(),
                evidence: OutgoingEvidence::ProviderSealed(digest_first),
            },
            OutgoingAuthority {
                class: OutgoingAuthorityClass::BoundaryRequirement,
                identity: req_a.clone(),
                evidence: OutgoingEvidence::ProviderSealed(digest_second),
            },
        ]);

        let sealed = check_outgoing(&description, &inventory).expect("sealed outgoing passes");
        assert_eq!(sealed, vec![(req_a, digest_second), (req_b, digest_first)]);

        let mut seen = FlatUniqueSet::with_capacity(4);
        assert!(seen.insert(20u32));
        assert!(seen.insert(10u32));
        assert!(seen.insert(30u32));
        assert!(!seen.insert(20u32));
        assert!(!seen.insert(10u32));
        assert_eq!(seen.entries.len(), 3);

        // Verify sorted and unsorted assumption rosters agree across the threshold.
        let mut digests: Vec<[u8; 32]> = (1u8..=12).map(|b| [b; 32]).collect();
        let sorted_roster = AssumptionRoster::new(&digests);
        assert!(matches!(sorted_roster, AssumptionRoster::SortedBorrowed(_)));
        assert!(sorted_roster.contains([7; 32]));
        assert!(!sorted_roster.contains([99; 32]));
        digests.reverse();
        let unsorted_roster = AssumptionRoster::new(&digests);
        assert!(matches!(unsorted_roster, AssumptionRoster::SortedOwned(_)));
        assert!(unsorted_roster.contains([1; 32]));
        assert!(unsorted_roster.contains([12; 32]));
        assert!(!unsorted_roster.contains([99; 32]));
    }

    #[test]
    fn sorted_key_set_handles_direct_and_owned_modes() {
        let sorted = [(1u8, "a"), (1u8, "b"), (2u8, "a")];
        let direct = SortedKeySet::from_slice(&sorted, |row| *row);
        assert!(matches!(direct, SortedKeySet::Direct(_)));
        assert!(direct.contains(&(1u8, "b"), |row| *row));
        assert!(!direct.contains(&(2u8, "b"), |row| *row));

        let unsorted_dup = [(2u8, "a"), (1u8, "b"), (1u8, "a"), (1u8, "b")];
        let owned = SortedKeySet::from_slice(&unsorted_dup, |row| *row);
        assert!(matches!(owned, SortedKeySet::Owned(_)));
        assert!(owned.contains(&(1u8, "a"), |row| *row));
        assert!(owned.contains(&(2u8, "a"), |row| *row));
        assert!(!owned.contains(&(3u8, "a"), |row| *row));
    }
}
