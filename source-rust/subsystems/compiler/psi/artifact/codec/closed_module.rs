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

/// A module and its wire cells travel together. No caller can pair a
/// fingerprint computed from one module with another module's storage.
#[derive(Debug, Clone)]
pub(crate) struct SemanticImage {
    module: Arc<TerminalModule>,
    bytes: Arc<std::sync::OnceLock<Result<Vec<u8>, CodecError>>>,
    identity: Arc<std::sync::OnceLock<TerminalPsiIdentity>>,
}

impl SemanticImage {
    #[cfg(test)]
    pub(crate) fn wire_is_deferred(&self) -> bool {
        self.bytes.get().is_none()
    }
    fn bytes(&self) -> Result<&[u8], CodecError> {
        self.bytes
            .get_or_init(|| {
                terminal_wire::sealing::encode_closed_execution_module(&self.module)
                    .map(|(bytes, _)| bytes)
            })
            .as_deref()
            .map_err(Clone::clone)
    }

    pub(crate) fn identity(&self) -> TerminalPsiIdentity {
        *self.identity.get_or_init(|| TerminalPsiIdentity {
            vocabulary_marker: self.module.vocabulary_marker,
            program_fingerprint: terminal_wire::sealing::encoded_fingerprint(
                &self.module,
                self.bytes().expect("validated module must encode"),
            ),
        })
    }

    pub(crate) fn same_storage(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.module, &other.module)
    }
}

/// A checked issuer binds rows to immutable storage immediately. Only an
/// external reader needs the fingerprint of that exact storage.
#[derive(Debug)]
pub struct DeferredEvidence {
    origin: SemanticImage,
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

#[derive(Debug, Clone)]
pub struct ClosedTerminalModule {
    pub(crate) image: SemanticImage,
    types: ClosedTypeCatalog,
    synchronization: crate::synchronization::ClosedSynchronization,
    // A local package review can authorize only its closed, effect-free
    // policy entries. This evidence is never encoded or loaded from bytes.
    package_policies: Option<Arc<[semantic_vocabulary::MachineId]>>, // Sorted for binary search in `admits_package_policy`.
    // Local to the source-issued invocation. No bytes carry this review.
    build_waits: Option<Arc<[BuildTransfer]>>,
    /// The load account of a module decoded from bytes; `None` for a module
    /// this process produced.
    received: Option<terminal_wire::LoadAccount>,
    /// A received module the host admitted only for contained interpretation,
    /// without trusting its producer.
    contained: bool,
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
        Ok(Self::from_parts(module, None, types, None))
    }

    /// Portable publication consumes the image immediately. The encoder
    /// admits the same fields as close_execution_module and also returns the
    /// integer catalogue, so there is no separate throwaway traversal.
    pub fn for_publication(module: TerminalModule) -> Result<Self, CodecError> {
        let (bytes, types) = terminal_wire::sealing::encode_closed_execution_module(&module)?;
        Ok(Self::from_parts(module, Some(bytes), types, None))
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
        // Fingerprint the validated input directly. A borrowed caller can
        // release its bytes immediately. Only an explicit request for wire
        // output needs to materialize them again.
        let identity = TerminalPsiIdentity {
            vocabulary_marker: module.vocabulary_marker,
            program_fingerprint: terminal_wire::sealing::encoded_fingerprint(&module, bytes),
        };
        let closed = Self::from_parts(module, None, types, Some(*account));
        closed
            .image
            .identity
            .set(identity)
            .expect("empty identity cell");
        Ok(closed)
    }

    /// The work this module's load has used so far, for a module decoded from
    /// bytes.
    pub fn load_account(&self) -> Option<terminal_wire::LoadAccount> {
        self.received
    }

    fn from_parts(
        module: TerminalModule,
        bytes: Option<Vec<u8>>,
        types: ClosedTypeCatalog,
        received: Option<terminal_wire::LoadAccount>,
    ) -> Self {
        let synchronization = crate::synchronization::ClosedSynchronization::inspect(&module);
        let wire = std::sync::OnceLock::new();
        if let Some(bytes) = bytes {
            wire.set(Ok(bytes)).expect("empty wire cell");
        }
        Self {
            synchronization,
            package_policies: None,
            build_waits: None,
            image: SemanticImage {
                module: Arc::new(module),
                bytes: Arc::new(wire),
                identity: Arc::default(),
            },
            types,
            received,
            contained: false,
        }
    }

    /// Whether this module was decoded from bytes rather than closed from a
    /// module built in this process. Execution of a received module needs
    /// the host's authorization of its exact artifact and producer; inspection
    /// does not.
    pub const fn requires_host_trust(&self) -> bool {
        self.received.is_some() || self.contained
    }

    /// Whether the host admitted this received module for contained
    /// interpretation only. It still requires producer trust for every other
    /// use, native lowering and optimization included.
    pub const fn admitted_for_contained_interpretation(&self) -> bool {
        self.contained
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
        self.prepared(false)
    }

    /// The same program admitted for contained interpretation without
    /// producer trust. It passes the same execution-only checks; only the
    /// authorization crate may reach this.
    pub(crate) fn contained_admitted(&self) -> Result<Self, CodecError> {
        self.prepared(true)
    }

    // Run execution-only checks once when transitioning out of the received
    // state so inspection stays cheap while execution never sees unchecked code.
    fn prepared(&self, contained: bool) -> Result<Self, CodecError> {
        if let Some(mut account) = self.received {
            terminal_wire::sealing::prepare_received_execution_within(
                &self.image.module,
                &mut account,
            )?;
        }
        Ok(Self {
            received: None,
            contained,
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
            && self.image.module.entry.is_some()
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
        self.image.module.entry == Some(terminal_psi::TargetMachineCallable::Machine(entry))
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
        &self.image.module
    }

    pub fn module_arc(&self) -> Arc<TerminalModule> {
        Arc::clone(&self.image.module)
    }

    pub fn admit_psi_preparation(&self) -> Result<(), String> {
        self.synchronization.admit_preparation()
    }

    pub fn first_unreviewed_publication_row(
        &self,
        root: Option<terminal_psi::TargetMachineCallable>,
    ) -> Option<(u64, u8)> {
        if root == self.image.module.entry {
            self.synchronization.native
        } else {
            crate::synchronization::first_unreviewed_publication_row(&self.image.module, root)
        }
    }

    /// Unwraps the owned `TerminalModule` when this closed handle holds the
    /// final strong reference, enabling callers to drop large IR tables in parallel.
    pub fn into_unique_module(self) -> Option<TerminalModule> {
        Arc::into_inner(self.image.module)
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
                result_reference_regions: Vec::new(),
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
        assert!(closed.image.bytes.get().is_none());
        assert!(closed.image.identity.get().is_none());
        assert_eq!(closed.module().types.structural_types.as_ptr(), storage);
        assert_eq!(retained.module().types.structural_types.as_ptr(), storage);
        assert!(std::ptr::eq(
            closed.semantic_bytes(),
            retained.semantic_bytes()
        ));
        assert!(closed.image.identity.get().is_none());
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
    fn into_unique_module_returns_module_only_when_uniquely_owned() {
        let module = module(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let closed = ClosedTerminalModule::new(module).unwrap();
        let shared = closed.clone();
        assert!(closed.into_unique_module().is_none());
        assert!(shared.into_unique_module().is_some());
    }
}
