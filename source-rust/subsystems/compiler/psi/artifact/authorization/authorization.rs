//! Keep the receiving host's producer-trust decision beside the exact immutable
//! artifact it authorizes. Canonical decoding supplies neither decision.

#![forbid(unsafe_code)]

pub mod selection_questions;

use std::sync::Arc;

use terminal_codec::{CanonicalTerminalArtifact, TerminalArtifactIdentity};

/// A receiving host's explicit acceptance of one producing process.
///
/// This is a host capability, not an artifact field or a producer assertion.
/// Reuse a clone for the same accepted producer; separate acceptances remain
/// distinct even when their informational descriptions are identical.
#[derive(Debug, Clone)]
pub struct HostProducerTrust {
    identity: Arc<str>,
}

impl HostProducerTrust {
    /// Records the host's decision to trust this producer's checked judgments.
    ///
    /// The host must establish the actual producing process independently of
    /// untrusted artifact metadata. Calling this with an artifact's claimed
    /// producer name does not perform that admission.
    pub fn accept(producer_description: &str) -> Self {
        Self {
            identity: Arc::from(producer_description),
        }
    }
}

impl PartialEq for HostProducerTrust {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.identity, &other.identity)
    }
}

impl Eq for HostProducerTrust {}

/// An exact artifact authorized by the receiving host for checked execution.
///
/// This carrier cannot be decoded from bytes. It shares the immutable canonical
/// product, so later stages need neither another byte realization nor another
/// producer-trust decision. It does not expose the producer-wide capability:
/// possession of this artifact must not authorize a different artifact.
#[derive(Debug, Clone)]
pub struct AuthorizedTerminalArtifact {
    artifact: Arc<CanonicalTerminalArtifact>,
    producer_identity: Arc<str>,
}

impl AuthorizedTerminalArtifact {
    pub fn artifact(&self) -> &CanonicalTerminalArtifact {
        &self.artifact
    }

    pub fn shared_artifact(&self) -> &Arc<CanonicalTerminalArtifact> {
        &self.artifact
    }

    pub fn identity(&self) -> TerminalArtifactIdentity {
        self.artifact.manifest().identity()
    }

    pub fn producer_description(&self) -> &str {
        &self.producer_identity
    }

    pub fn authorized_by(&self, producer: &HostProducerTrust) -> bool {
        Arc::ptr_eq(&self.producer_identity, &producer.identity)
    }

    /// Checks a separate input without broadening this artifact's authority.
    pub fn require_artifact(
        &self,
        artifact: &CanonicalTerminalArtifact,
    ) -> Result<(), ArtifactTrustError> {
        let authorized = self.identity();
        let requested = artifact.manifest().identity();
        if authorized != requested {
            return Err(ArtifactTrustError::ArtifactMismatch {
                authorized,
                requested,
            });
        }
        Ok(())
    }

    /// Independently decodes a supplied `TerminalTraceV1` observation profile,
    /// reconstructs the canonical profile from this authorized artifact, and
    /// rejects any changed association or commitment mismatch.
    pub fn verify_observation_profile(
        &self,
        supplied: &[u8],
        expected_commitment: Option<terminal_codec::SemanticFingerprint>,
    ) -> Result<terminal_codec::ObservationProfile, terminal_codec::ObservationProfileError> {
        self.artifact
            .closed_module()
            .verify_observation_profile_with_commitment(supplied, expected_commitment)
    }
}

impl PartialEq for AuthorizedTerminalArtifact {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.producer_identity, &other.producer_identity)
            && self.identity() == other.identity()
    }
}

impl Eq for AuthorizedTerminalArtifact {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ArtifactTrustError {
    ProducerTrustRequired,
    /// The received artifact failed a check that execution relies on and
    /// decoding skips, such as a structural membership the checker refuses.
    ExecutionPreparation(terminal_codec::CodecError),
    /// Preparing the received artifact would exceed the work budget it was
    /// loaded under. A resource refusal, not a failed check.
    LoadWorkExhausted(terminal_codec::CodecError),
    ArtifactMismatch {
        authorized: TerminalArtifactIdentity,
        requested: TerminalArtifactIdentity,
    },
}

impl std::fmt::Display for ArtifactTrustError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ProducerTrustRequired => formatter
                .write_str("execution requires the host's acceptance of the actual producer"),
            Self::LoadWorkExhausted(reason) => {
                write!(
                    formatter,
                    "received Psi exceeds the host's load budget: {reason}"
                )
            }
            Self::ExecutionPreparation(reason) => {
                write!(
                    formatter,
                    "received Psi cannot be prepared for execution: {reason}"
                )
            }
            Self::ArtifactMismatch {
                authorized,
                requested,
            } => write!(
                formatter,
                "producer trust authorizes artifact {authorized}, not {requested}"
            ),
        }
    }
}

impl std::error::Error for ArtifactTrustError {}

/// Binds an existing host trust decision to the exact canonical product.
///
/// Absence of producer trust still permits inspection of `artifact`; it cannot
/// establish checked judgments for execution, optimization or native lowering.
pub fn authorize_terminal_artifact(
    artifact: Arc<CanonicalTerminalArtifact>,
    producer: Option<&HostProducerTrust>,
) -> Result<AuthorizedTerminalArtifact, ArtifactTrustError> {
    let producer = producer.ok_or(ArtifactTrustError::ProducerTrustRequired)?;
    Ok(AuthorizedTerminalArtifact {
        // Received bytes become executable only here, beside the host's
        // decision. The caller's own copy stays received.
        artifact: artifact.record_host_authorization().map_err(|error| {
            if error.is_resource_refusal() {
                ArtifactTrustError::LoadWorkExhausted(error)
            } else {
                ArtifactTrustError::ExecutionPreparation(error)
            }
        })?,
        producer_identity: Arc::clone(&producer.identity),
    })
}

/// An exact received artifact the host admitted for contained interpretation
/// without trusting its producer.
///
/// It runs only on the interpreter, under host bindings that enforce what they
/// rely on dynamically (`terminal_interpreter::TerminalProgram::admit_contained`).
/// Its checked judgments are not reused: native lowering and fact-driven
/// optimization take [`AuthorizedTerminalArtifact`] and refuse this one, and
/// its inner artifact still requires host trust everywhere else.
#[derive(Debug, Clone)]
pub struct ContainedTerminalArtifact {
    artifact: Arc<CanonicalTerminalArtifact>,
}

impl ContainedTerminalArtifact {
    pub fn artifact(&self) -> &CanonicalTerminalArtifact {
        &self.artifact
    }

    pub fn identity(&self) -> TerminalArtifactIdentity {
        self.artifact.manifest().identity()
    }

    /// Checks a separate input without broadening this admission.
    pub fn require_artifact(
        &self,
        artifact: &CanonicalTerminalArtifact,
    ) -> Result<(), ArtifactTrustError> {
        let authorized = self.identity();
        let requested = artifact.manifest().identity();
        if authorized != requested {
            return Err(ArtifactTrustError::ArtifactMismatch {
                authorized,
                requested,
            });
        }
        Ok(())
    }

    /// Independently decodes a supplied `TerminalTraceV1` observation profile,
    /// reconstructs the canonical profile from this contained artifact, and
    /// rejects any changed association or commitment mismatch.
    pub fn verify_observation_profile(
        &self,
        supplied: &[u8],
        expected_commitment: Option<terminal_codec::SemanticFingerprint>,
    ) -> Result<terminal_codec::ObservationProfile, terminal_codec::ObservationProfileError> {
        self.artifact
            .closed_module()
            .verify_observation_profile_with_commitment(supplied, expected_commitment)
    }
}

/// Admits an exact artifact for contained interpretation without producer
/// trust. The same execution-only checks run, under the load budget the
/// artifact was decoded with. The caller's own copy stays received.
pub fn admit_contained_interpretation(
    artifact: Arc<CanonicalTerminalArtifact>,
) -> Result<ContainedTerminalArtifact, ArtifactTrustError> {
    Ok(ContainedTerminalArtifact {
        artifact: artifact.record_contained_admission().map_err(|error| {
            if error.is_resource_refusal() {
                ArtifactTrustError::LoadWorkExhausted(error)
            } else {
                ArtifactTrustError::ExecutionPreparation(error)
            }
        })?,
    })
}

/// An artifact admitted to runtime admission: provider selection, target
/// binding, abstract-operation lowering and realization admission.
///
/// Either the host trusts its producer, or the host admitted it only for
/// contained interpretation. Every stage that runtime admission shares with
/// native compilation takes this. The optimizer, image emission, component
/// emission and foreign-adapter compilation take only the authorized form,
/// through [`Self::authorized`], so a contained artifact never reaches native
/// code or fact-driven optimization.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AdmittedTerminalArtifact {
    Authorized(AuthorizedTerminalArtifact),
    Contained(ContainedTerminalArtifact),
}

impl AdmittedTerminalArtifact {
    pub fn artifact(&self) -> &CanonicalTerminalArtifact {
        self.shared_artifact()
    }

    pub fn shared_artifact(&self) -> &Arc<CanonicalTerminalArtifact> {
        match self {
            Self::Authorized(artifact) => artifact.shared_artifact(),
            Self::Contained(artifact) => &artifact.artifact,
        }
    }

    pub fn identity(&self) -> TerminalArtifactIdentity {
        self.artifact().manifest().identity()
    }

    /// Checks a separate input without broadening this admission.
    pub fn require_artifact(
        &self,
        artifact: &CanonicalTerminalArtifact,
    ) -> Result<(), ArtifactTrustError> {
        match self {
            Self::Authorized(authorized) => authorized.require_artifact(artifact),
            Self::Contained(contained) => contained.require_artifact(artifact),
        }
    }

    /// Independently decodes a supplied `TerminalTraceV1` observation profile,
    /// reconstructs the canonical profile from this admitted artifact, and
    /// rejects any changed association or commitment mismatch.
    pub fn verify_observation_profile(
        &self,
        supplied: &[u8],
        expected_commitment: Option<terminal_codec::SemanticFingerprint>,
    ) -> Result<terminal_codec::ObservationProfile, terminal_codec::ObservationProfileError> {
        self.artifact()
            .closed_module()
            .verify_observation_profile_with_commitment(supplied, expected_commitment)
    }

    /// The host-authorized form, required by every stage past runtime
    /// admission.
    pub fn authorized(&self) -> Result<&AuthorizedTerminalArtifact, ArtifactTrustError> {
        match self {
            Self::Authorized(authorized) => Ok(authorized),
            Self::Contained(_) => Err(ArtifactTrustError::ProducerTrustRequired),
        }
    }

    pub fn into_authorized(self) -> Result<AuthorizedTerminalArtifact, ArtifactTrustError> {
        match self {
            Self::Authorized(authorized) => Ok(authorized),
            Self::Contained(_) => Err(ArtifactTrustError::ProducerTrustRequired),
        }
    }

    /// The contained form, for a host that runs this artifact only on the
    /// contained interpreter route.
    pub fn contained(&self) -> Option<&ContainedTerminalArtifact> {
        match self {
            Self::Authorized(_) => None,
            Self::Contained(contained) => Some(contained),
        }
    }

    pub const fn is_contained(&self) -> bool {
        matches!(self, Self::Contained(_))
    }
}

impl From<AuthorizedTerminalArtifact> for AdmittedTerminalArtifact {
    fn from(artifact: AuthorizedTerminalArtifact) -> Self {
        Self::Authorized(artifact)
    }
}

impl From<ContainedTerminalArtifact> for AdmittedTerminalArtifact {
    fn from(artifact: ContainedTerminalArtifact) -> Self {
        Self::Contained(artifact)
    }
}

impl PartialEq for ContainedTerminalArtifact {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.artifact, &other.artifact) || self.identity() == other.identity()
    }
}

impl Eq for ContainedTerminalArtifact {}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_codec::{TerminalDebugMap, build_identity_optimization_execution_record};
    use terminal_psi::TerminalModule;

    fn artifact(debug: bool) -> Arc<CanonicalTerminalArtifact> {
        let module = TerminalModule::declarations();
        let optimization = build_identity_optimization_execution_record(&module).unwrap();
        let plain =
            CanonicalTerminalArtifact::from_parts(module.clone(), optimization.clone(), None)
                .unwrap();
        let debug = debug.then(|| TerminalDebugMap {
            semantic: plain.view().identity(),
            files: Vec::new(),
            sites: Vec::new(),
        });
        Arc::new(
            CanonicalTerminalArtifact::from_parts(module, optimization, debug.as_ref()).unwrap(),
        )
    }

    #[test]
    fn decoded_artifact_identity_does_not_supply_host_trust() {
        let original = artifact(false);
        let decoded =
            Arc::new(CanonicalTerminalArtifact::from_bytes(&original.to_bytes()).unwrap());
        assert_eq!(
            decoded.manifest().identity(),
            original.manifest().identity()
        );
        assert!(decoded.requires_host_trust());
        assert!(matches!(
            authorize_terminal_artifact(Arc::clone(&decoded), None),
            Err(ArtifactTrustError::ProducerTrustRequired)
        ));

        // The host's decision makes its own copy executable. The received
        // original stays received, so holding it authorizes nothing.
        let producer = HostProducerTrust::accept("host-pinned producer");
        let authorized =
            authorize_terminal_artifact(Arc::clone(&decoded), Some(&producer)).unwrap();
        assert!(!authorized.artifact().requires_host_trust());
        assert_eq!(authorized.artifact(), decoded.as_ref());
        assert!(decoded.requires_host_trust());
    }

    /// Decoding checks canonical form and structure, so a host can inspect an
    /// artifact whose dynamic table disagrees with its interface. Execution
    /// relies on the lowered-form checker's judgment of that table, so the
    /// host's authorization replays it once and refuses the artifact.
    #[test]
    fn authorization_replays_execution_judgments_that_inspection_skips() {
        use terminal_psi::{
            TerminalDynamicInterface, TerminalDynamicSlot, TerminalDynamicTable,
            TerminalIdentityTableBuilder,
        };
        let mut module = TerminalModule::declarations();
        let mut identities = TerminalIdentityTableBuilder::default();
        let interface = identities.intern("dispatched_interface");
        let declaring = identities.intern("dispatched_trait");
        let requirement = identities.intern("dispatched_requirement");
        let implementation = identities.intern("dispatched_implementation");
        module.identities = identities.build();
        module
            .execution
            .dynamic_dispatch
            .interfaces
            .push(TerminalDynamicInterface {
                id: 0,
                identity: interface,
                slots: vec![TerminalDynamicSlot {
                    slot: 0,
                    declaring_trait_identity: declaring,
                    requirement_identity: requirement,
                    family_tuple: Vec::new(),
                    scalar_parameters: Vec::new(),
                    structural_parameters: Vec::new(),
                    entry_claim_paths: Vec::new(),
                    result: terminal_psi::BoundaryMachineResult::Unit,
                    result_claim_paths: Vec::new(),
                    result_reference_regions: Vec::new(),
                }],
            });
        // One slot, but the table names no row for it.
        module
            .execution
            .dynamic_dispatch
            .tables
            .push(TerminalDynamicTable {
                id: 0,
                interface: 0,
                implementation_identity: implementation,
                rows: Vec::new(),
            });
        let optimization = build_identity_optimization_execution_record(&module).unwrap();
        let produced = CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap();
        let received =
            Arc::new(CanonicalTerminalArtifact::from_bytes(&produced.to_bytes()).unwrap());
        assert_eq!(
            received
                .semantic_module()
                .execution
                .dynamic_dispatch
                .tables
                .len(),
            1
        );
        assert!(matches!(
            admit_contained_interpretation(Arc::clone(&received)),
            Err(ArtifactTrustError::ExecutionPreparation(_))
        ));
        let producer = HostProducerTrust::accept("inspection test host");
        assert!(matches!(
            authorize_terminal_artifact(received, Some(&producer)),
            Err(ArtifactTrustError::ExecutionPreparation(_))
        ));
    }

    /// Execution preparation draws on the budget the artifact was loaded
    /// under. A budget that pays for decoding but not for the replayed
    /// judgments refuses authorization as exhausted work, not as a failed
    /// check.
    #[test]
    fn preparation_shares_the_load_budget_with_decoding() {
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let load = |work_units| {
            Arc::new(
                CanonicalTerminalArtifact::from_bytes_within(
                    bytes,
                    terminal_codec::PsiLoadLimits {
                        max_input_bytes: None,
                        work_units,
                    },
                )
                .unwrap(),
            )
        };
        let producer = HostProducerTrust::accept("budget test host");
        let decoded = load(terminal_codec::DEFAULT_LOAD_WORK_UNITS);
        let decode_used = decoded.closed_module().load_account().unwrap().used();
        authorize_terminal_artifact(decoded, Some(&producer)).unwrap();
        let tight = load(decode_used);
        assert!(matches!(
            admit_contained_interpretation(Arc::clone(&tight)),
            Err(ArtifactTrustError::LoadWorkExhausted(error)) if error.is_resource_refusal()
        ));
        assert!(matches!(
            authorize_terminal_artifact(tight, Some(&producer)),
            Err(ArtifactTrustError::LoadWorkExhausted(error)) if error.is_resource_refusal()
        ));
    }

    /// Only this crate may turn received bytes into executable code. Walk the
    /// Rust workspace and refuse any other caller of the codec's hook.
    #[test]
    fn only_authorization_records_host_acceptance() {
        fn visit(directory: &std::path::Path, callers: &mut Vec<std::path::PathBuf>) {
            for entry in std::fs::read_dir(directory).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    if path.file_name().is_some_and(|name| name == "target") {
                        continue;
                    }
                    visit(&path, callers);
                } else if path.extension().is_some_and(|extension| extension == "rs") {
                    let text = std::fs::read_to_string(&path).unwrap();
                    if text.contains(".record_host_authorization(")
                        || text.contains(".record_contained_admission(")
                    {
                        callers.push(path);
                    }
                }
            }
        }
        let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let workspace = manifest.join("../../../../..");
        let mut callers = Vec::new();
        visit(&workspace, &mut callers);
        let callers = callers
            .iter()
            .map(|path| path.canonicalize().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(
            callers,
            [manifest.join("authorization.rs").canonicalize().unwrap()],
            "received Psi must become executable only through authorize_terminal_artifact"
        );
    }

    /// Contained admission makes a copy the interpreter may run without
    /// producer trust. It passes the same execution-only checks, and every
    /// trusted route still refuses it.
    #[test]
    fn contained_admission_grants_interpretation_without_producer_trust() {
        let original = artifact(false);
        let decoded =
            Arc::new(CanonicalTerminalArtifact::from_bytes(&original.to_bytes()).unwrap());
        let contained = admit_contained_interpretation(Arc::clone(&decoded)).unwrap();
        assert!(contained.artifact().admitted_for_contained_interpretation());
        assert!(contained.artifact().requires_host_trust());
        assert!(!decoded.admitted_for_contained_interpretation());
        assert!(decoded.requires_host_trust());
        assert_eq!(contained.identity(), decoded.manifest().identity());
        contained.require_artifact(&decoded).unwrap();
        assert!(matches!(
            contained.require_artifact(&artifact(true)),
            Err(ArtifactTrustError::ArtifactMismatch { .. })
        ));
    }

    #[test]
    fn authorization_shares_the_exact_product_and_keeps_producer_identity() {
        let original = artifact(false);
        let producer = HostProducerTrust::accept("host's admitted compiler");
        let authorized =
            authorize_terminal_artifact(Arc::clone(&original), Some(&producer)).unwrap();
        assert!(Arc::ptr_eq(authorized.shared_artifact(), &original));
        assert!(authorized.authorized_by(&producer.clone()));
        assert!(!authorized.authorized_by(&HostProducerTrust::accept("host's admitted compiler")));
        assert_eq!(
            authorized.producer_description(),
            "host's admitted compiler"
        );
        authorized.require_artifact(&original).unwrap();
    }

    #[test]
    fn equal_semantics_do_not_authorize_a_changed_artifact() {
        let original = artifact(false);
        let changed = artifact(true);
        assert_eq!(original.view().identity(), changed.view().identity());
        assert_ne!(
            original.manifest().identity(),
            changed.manifest().identity()
        );
        let producer = HostProducerTrust::accept("accepted producer");
        let authorized = authorize_terminal_artifact(original, Some(&producer)).unwrap();
        assert!(matches!(
            authorized.require_artifact(&changed),
            Err(ArtifactTrustError::ArtifactMismatch { .. })
        ));
    }

    #[test]
    fn independent_consumer_verifies_decoded_observation_profile_and_rejects_changed_associations()
    {
        use semantic_vocabulary::{
            BlockId, BoundaryCompletion, BoundaryMachineId, ContractId, CrashCause, EdgeId,
            ExternalCompletionKind, IntegerSign, IntegerType, MachineId, OperationId,
            ScalarQualificationSetId, ScalarType, ValueId,
        };
        use terminal_codec::{
            ObservationProfileError, ObservationProfileMismatch, decode_observation_profile,
            encode_observation_profile,
        };
        use terminal_psi::{
            Block, BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
            BoundaryParameterKind, BoundaryRequirementKind, CrashRouteBucket, CrashRouteGuard,
            MachineContract, NominalDeclarationIdentity, Operation, OperationKind, OperationResult,
            RegisterTargetApplicability, TerminalIdentityTableBuilder, TerminalMachine, Terminator,
            ValueDeclaration,
        };

        let mut identities = TerminalIdentityTableBuilder::default();
        let log_id = identities.intern("host::log");
        let exit_id = identities.intern("core::ProcessExit::exit_process");
        let i32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
        let flag = ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::Boolean,
            qualifications: ScalarQualificationSetId::ZERO,
        };
        let status = ValueDeclaration {
            id: ValueId::new(2).unwrap(),
            scalar_type: i32_ty,
            qualifications: ScalarQualificationSetId::ZERO,
        };
        let boundary =
            |id, identity, completion, scalar, crash_routes| BoundaryMachineDeclaration {
                id: BoundaryMachineId::new(id).unwrap(),
                identity,
                owner: NominalDeclarationIdentity::new(identity),
                role: BoundaryDeclarationRole::Callable,
                kind: BoundaryRequirementKind::Machine,
                completion,
                declaration: None,
                numeric_intrinsic: None,
                attachment: None,
                unconditional_termination: false,
                parameter_order: vec![BoundaryParameterKind::Scalar],
                scalar_parameters: vec![scalar],
                result: BoundaryMachineResult::Unit,
                result_lifetimes: None,
                owning_service: None,
                service_reach_is_installation_bound: false,
                structural_parameters: vec![],
                crash_routes,
                result_reference_regions: vec![],
                requires: vec![],
                normal_qualifications: vec![],
                scalar_domain_requirements: vec![],
                membership_requires: vec![],
                membership_ensures: vec![],
                scalar_requires: vec![],
                scalar_ensures: vec![],
                reference_outputs: vec![],
                program_local_root_introductions: vec![],
                content_guarantees: vec![],
                fixed_service_reach: vec![],
                published_service_ceiling: vec![],
                published_synchronous_entries: vec![],
            };
        let log_boundary = boundary(
            1,
            log_id,
            BoundaryCompletion::NormalReturn,
            ScalarType::Boolean,
            vec![CrashRouteBucket {
                cause: CrashCause::Abort,
                alternatives: vec![CrashRouteGuard::Truth],
            }],
        );
        let exit_boundary = boundary(
            2,
            exit_id,
            BoundaryCompletion::External(ExternalCompletionKind::ProcessExit),
            i32_ty,
            vec![],
        );

        let entry_id = MachineId::new(1).unwrap();
        let mut entry_block = Block::plain(
            BlockId::new(1).unwrap(),
            vec![],
            Terminator::ExternalCompletion {
                edge: EdgeId::new(1).unwrap(),
                boundary: exit_boundary.id,
                kind: ExternalCompletionKind::ProcessExit,
                arguments: vec![status.id],
                structural_arguments: vec![],
                requirement_obligations: vec![],
                frontier_lower_bound: vec![],
            },
        );
        entry_block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary: log_boundary.id,
                arguments: vec![flag.id],
                structural_arguments: vec![],
                completion_receipts: vec![],
                requirement_obligations: vec![],
            },
        ));
        let mut module = TerminalModule::for_entry(entry_id);
        module.identities = identities.build();
        module
            .interfaces
            .boundary_machines
            .extend([log_boundary, exit_boundary]);
        module.machines.push(TerminalMachine {
            id: entry_id,
            entry: BlockId::new(1).unwrap(),
            blocks: vec![entry_block],
            contract: MachineContract {
                parameters: vec![flag, status],
                parameter_order: vec![BoundaryParameterKind::Scalar; 2],
                ..MachineContract::empty(ContractId::new(1).unwrap())
            },
            assembly_target_requirement: RegisterTargetApplicability::Any,
            attachment: None,
            ranked_scc: None,
            call_formations: vec![],
            structural_places: vec![],
            block_entry_claims: vec![],
            loan_completions: vec![],
            content_identity_reshuffles: vec![],
            content_partition_compositions: vec![],
        });
        let optimization = build_identity_optimization_execution_record(&module).unwrap();
        let produced = CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap();
        let received =
            Arc::new(CanonicalTerminalArtifact::from_bytes(&produced.to_bytes()).unwrap());
        let producer = HostProducerTrust::accept("observation profile consumer test");
        let authorized =
            authorize_terminal_artifact(Arc::clone(&received), Some(&producer)).unwrap();
        let contained = admit_contained_interpretation(received).unwrap();
        let admitted = AdmittedTerminalArtifact::from(authorized.clone());

        let commitment = authorized.artifact().view().identity().program_fingerprint;
        let profile_bytes = authorized
            .artifact()
            .closed_module()
            .observation_profile()
            .unwrap();
        let decoded = decode_observation_profile(&profile_bytes).unwrap();
        assert_eq!(decoded.identity.program_fingerprint, commitment);
        assert_eq!(decoded.boundary_crash_sites.len(), 1);
        assert_eq!(decoded.external_event_sites.len(), 1);
        assert_eq!(decoded.terminal_external_sites.len(), 1);

        // Authorized, contained, and admitted consumers all accept the genuine profile.
        assert_eq!(
            authorized
                .verify_observation_profile(&profile_bytes, Some(commitment))
                .unwrap(),
            decoded
        );
        assert_eq!(
            contained
                .verify_observation_profile(&profile_bytes, Some(commitment))
                .unwrap(),
            decoded
        );
        assert_eq!(
            admitted
                .verify_observation_profile(&profile_bytes, None)
                .unwrap(),
            decoded
        );

        // Expected commitment mismatch rejects before accepting a foreign commitment.
        let wrong_commitment = terminal_codec::SemanticFingerprint::from_bytes([0xab; 32]);
        assert_eq!(
            authorized.verify_observation_profile(&profile_bytes, Some(wrong_commitment)),
            Err(ObservationProfileError::ExpectedCommitmentMismatch {
                expected: wrong_commitment,
                actual: commitment,
            })
        );

        // Changed module commitment inside the profile rejects.
        let mut altered_commitment = decoded.clone();
        altered_commitment.identity.program_fingerprint = wrong_commitment;
        let altered_commitment_bytes = encode_observation_profile(&altered_commitment).unwrap();
        assert_eq!(
            authorized.verify_observation_profile(&altered_commitment_bytes, None),
            Err(ObservationProfileError::ProfileMismatch(
                ObservationProfileMismatch::ModuleCommitment
            ))
        );

        // Swapped boundary identity rejects.
        let mut swapped_boundary = decoded.clone();
        swapped_boundary.boundary_crash_sites[0].identity = "host::other".into();
        let swapped_boundary_bytes = encode_observation_profile(&swapped_boundary).unwrap();
        assert_eq!(
            authorized.verify_observation_profile(&swapped_boundary_bytes, Some(commitment)),
            Err(ObservationProfileError::ProfileMismatch(
                ObservationProfileMismatch::BoundaryCrashSites
            ))
        );

        // Dropped terminal-external site rejects.
        let mut dropped_exit = decoded.clone();
        dropped_exit.terminal_external_sites.clear();
        let dropped_exit_bytes = encode_observation_profile(&dropped_exit).unwrap();
        assert_eq!(
            authorized.verify_observation_profile(&dropped_exit_bytes, Some(commitment)),
            Err(ObservationProfileError::ProfileMismatch(
                ObservationProfileMismatch::TerminalExternalSites
            ))
        );

        // Altered root result schema rejects.
        let mut altered_root = decoded;
        altered_root.root.result = terminal_codec::ObservationResultSchema::Scalar(
            terminal_codec::ObservationScalarSchema {
                comparison: terminal_codec::ObservationComparisonRule::Exact,
                scalar_type: ScalarType::Boolean,
            },
        );
        let altered_root_bytes = encode_observation_profile(&altered_root).unwrap();
        assert_eq!(
            authorized.verify_observation_profile(&altered_root_bytes, Some(commitment)),
            Err(ObservationProfileError::ProfileMismatch(
                ObservationProfileMismatch::RootRow
            ))
        );

        // Revision-1 domain tag rejects.
        let mut v1 = profile_bytes.clone();
        v1[terminal_codec::OBSERVATION_PROFILE_DOMAIN.len() - 1] = b'1';
        assert_eq!(
            authorized.verify_observation_profile(&v1, Some(commitment)),
            Err(ObservationProfileError::InvalidDomainTag)
        );

        // Trailing bytes reject.
        let mut trailing = profile_bytes;
        trailing.push(0);
        assert_eq!(
            authorized.verify_observation_profile(&trailing, Some(commitment)),
            Err(ObservationProfileError::TrailingBytes(1))
        );
    }
}
