/*
    Resumable Terminal Psi execution state, step dispatch loop, capability
    preflight, atomic and scalar operations, and content transformations.

    We step through verified blocks and operations under the sponsor's work
    meter, enforce admitted projection capabilities, and evaluate integer,
    boolean, IEEE floating-point, and atomic operations.
*/

pub(crate) mod atomic_operations;
pub(crate) mod capabilities;
pub(crate) mod content_transformations;
pub(crate) mod native_code_layouts;
pub(crate) mod scalar_operations;

pub(crate) mod stepping {
    mod dispatch;
    mod processor_state;
    mod startup;

    use crate::boundary::effects::original_storage::{OriginalByteCell, OriginalStorageAllocation};
    use crate::boundary::effects::{
        TerminalEffect, TerminalEffectHandler, TerminalRuntimeSupplies,
    };
    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::boundary::results::meter_status;
    use crate::boundary::results::{
        TerminalCrash, TerminalExecutionResult, TerminalExecutionStatus,
    };
    use crate::boundary::structural_inputs::access_views::{
        AccessViewOccurrence, establish_access_view_inputs,
    };
    use crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage;
    use crate::boundary::structural_inputs::case_membership::StructuralCaseContents;
    use crate::boundary::structural_inputs::{TerminalEstablishedErasedField, scalar_fields};
    use crate::boundary::values::{
        StructuralByteSequenceRuntimeField, StructuralRuntimePlace, StructuralScalarRuntimeField,
    };
    use crate::boundary::values::{TerminalScalarValue, TerminalStructuralValue};
    use crate::embedding::instance::{ComponentBindings, TerminalProcessExitAdmission};
    use crate::embedding::program::ProgramDeclarations;
    use crate::engine::custody::{
        bind_affine_frontier, bind_arguments, bind_entry_claims, bind_structural_arguments,
        bind_structural_primitive_values, verified_structural_place,
    };
    use crate::storage::activation_storage::RuntimeActivationStorage;
    use crate::storage::byte_sequences::binding::ByteSequenceBinding;
    use crate::storage::provider_storage::RuntimeProviderStorage;
    use crate::storage::reference::{AggregateBacking, ReferenceReferent};
    use crate::storage::runtime_rows::RuntimeRows;
    use crate::storage::scalar_array::initialization::ArrayInitialization;
    use crate::storage::scalar_storage::ScalarStorageRows;
    use crate::storage::structural_identities::LocalStructuralIdentities;
    use crate::storage::structural_storage::HostStructuralPayload;
    use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
    use semantic_vocabulary::{
        BlockId, BoundaryMachineId, ClaimId, EdgeId, IntegerType, IntegerValue, MachineId, PlaceId,
        StructuralTypeId, ValueId,
    };
    use std::collections::{BTreeMap, BTreeSet};
    use terminal_psi::{
        StructuralAffineDiscard, StructuralMultiplicity, StructuralOperationResult,
        StructuralPathSegment, StructuralTypeDeclaration, TerminalAccessViewInput, Terminator,
    };
    use terminal_semantics::validate_empty_erased_invocation_inputs;
    use terminal_work::ExecutionMeter;

    pub(crate) enum TerminatorFlow {
        Continue,
        Yield(TerminalExecutionStatus),
    }

    pub(crate) enum OperationFlow {
        Advance,
        Redispatch,
        Yield(TerminalExecutionStatus),
    }

    pub struct TerminalExecution<'artifact> {
        pub(crate) float_evaluation: crate::float_result_policy::FloatEvaluation,
        pub(crate) issued_layout_target: Option<Box<crate::layout_target::IssuedLayoutTarget>>,
        /// Concrete reference types at the checked call's exact argument storage homes.
        /// Used only while preparing that call, before the callee starts.
        pub(crate) opened_call_references: RuntimeRows<StructuralRuntimePlace, StructuralTypeId>,
        pub(crate) call_observations: Option<Box<crate::call_observations::CallObservations>>,
        pub(crate) scalar_applications: Option<psi_scalar_applications::ScalarApplicationValues>,
        pub(crate) scalar_entry_checks: Option<psi_scalar_applications::ScalarEntryChecks>,
        pub(crate) entry_results: Option<crate::boundary::entry_results::EntryResults>,
        pub(crate) account: Option<EvaluationInvocationAccount>,
        pub(crate) failure: Option<TerminalInterpretError>,
        pub(crate) provider_storage: RuntimeProviderStorage,
        pub(crate) entry_storage_open: bool,
        pub(crate) entry_reference_backings:
            Option<crate::storage::reference::EntryReferenceBackings>,
        pub(crate) activation_storage: RuntimeActivationStorage,
        pub(crate) program:
            std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram<'artifact>>,
        pub(crate) x86_flags: Option<crate::boundary::effects::TerminalX86FlagsEnvironment>,
        pub(crate) memory_ordering: Option<crate::TerminalMemoryOrderingEnvironment>,
        pub(crate) processor_state: Option<crate::TerminalProcessorStateEnvironment>,
        pub(crate) boundary_supplies:
            BTreeMap<BoundaryMachineId, crate::boundary::effects::AdmittedBoundarySupply>,
        pub(crate) native_code_layouts:
            Option<std::sync::Arc<crate::TerminalNativeCodeLayoutEnvironment>>,
        pub(crate) values: RuntimeRows<ValueId, TerminalScalarValue>,
        pub(crate) structural_values: RuntimeRows<PlaceId, TerminalStructuralValue>,
        pub(crate) linear_homes: RuntimeRows<PlaceId, TerminalStructuralValue>,
        pub(crate) borrowed_entry_storage: Vec<(u32, PlaceId, TerminalStructuralValue)>,
        pub(crate) private_entry_ram:
            Vec<crate::storage::reference::placed::PrivateEntryRamAllocation>,
        pub(crate) aggregate_argument_backings: RuntimeRows<PlaceId, AggregateBacking>,
        pub(crate) original_storage_roots:
            RuntimeRows<StructuralRuntimePlace, OriginalStorageAllocation>,
        pub(crate) original_byte_cells: RuntimeRows<(u64, usize), OriginalByteCell>,
        pub(crate) reference_referents: RuntimeRows<StructuralRuntimePlace, ReferenceReferent>,
        pub(crate) retired_descriptor_homes: Vec<StructuralRuntimePlace>,
        pub(crate) retired_on_block_entry:
            BTreeMap<(MachineId, BlockId), std::sync::Arc<[PlaceId]>>,
        pub(crate) retired_structural_homes:
            Vec<(PlaceId, TerminalStructuralValue, Option<ReferenceReferent>)>,
        pub(crate) structural_primitive_storage: ScalarStorageRows<StructuralRuntimePlace>,
        pub(crate) structural_primitive_entry_places: RuntimeRows<u32, StructuralRuntimePlace>,
        pub(crate) local_structural_identities: LocalStructuralIdentities,
        pub(crate) next_scalar_collection_identity: u64,
        pub(crate) structural_scalar_fields: ScalarStorageRows<StructuralScalarRuntimeField>,
        pub(crate) structural_byte_sequence_fields:
            RuntimeRows<StructuralByteSequenceRuntimeField, ByteSequenceBinding>,
        pub(crate) structural_element_view_fields:
            RuntimeRows<StructuralRuntimePlace, crate::storage::element_views::ElementView>,
        pub(crate) structural_byte_descriptors:
            RuntimeRows<StructuralRuntimePlace, ByteSequenceBinding>,
        pub(crate) structural_byte_storage:
            RuntimeRows<StructuralRuntimePlace, StructuralByteArrayStorage>,
        pub(crate) array_initialization: ArrayInitialization,
        pub(crate) structural_cases: RuntimeRows<StructuralRuntimePlace, StructuralCaseContents>,
        /// Concrete record storage installed at an authenticated package field.
        pub(crate) package_owner_storage:
            RuntimeRows<StructuralRuntimePlace, semantic_vocabulary::StructuralTypeId>,
        pub(crate) structural_host_atoms:
            RuntimeRows<StructuralRuntimePlace, HostStructuralPayload>,
        pub(crate) component_byte_arrays:
            RuntimeRows<StructuralRuntimePlace, crate::component_byte_loans::ComponentByteArray>,
        pub(crate) component_lent_host_atoms: RuntimeRows<StructuralRuntimePlace, ()>,
        pub(crate) component_borrowed_addresses: RuntimeRows<
            crate::storage::storage_addresses::ScalarStorageAddressKey,
            crate::storage::storage_addresses::ScalarStorageAddress,
        >,
        pub(crate) next_host_atom_collection_size: usize,
        pub(crate) scalar_array_values: crate::storage::scalar_array::ScalarArrayBindings,
        pub(crate) byte_sequence_values: RuntimeRows<PlaceId, ByteSequenceBinding>,
        pub(crate) primitive_loan_values:
            RuntimeRows<PlaceId, crate::storage::primitive_storage::PrimitiveLoan>,
        pub(crate) element_view_values:
            RuntimeRows<PlaceId, crate::storage::element_views::ElementView>,
        pub(crate) live_affine_frontier: BTreeSet<StructuralAffineDiscard>,
        pub(crate) access_view_occurrences: BTreeMap<TerminalAccessViewInput, AccessViewOccurrence>,
        pub(crate) live_claims: BTreeMap<ClaimId, LiveClaim>,
        pub(crate) current_machine: MachineId,
        pub(crate) current: BlockId,
        pub(crate) next_operation: usize,
        pub(crate) call_stack: crate::frame_store::Frames<SuspendedCall>,
        pub(crate) awaiting_effect: Option<Box<crate::engine::calls::PendingBoundaryCall>>,
        pub(crate) last_park: u64,
        // A prepared child keeps its own control across steps. A caller cannot
        // supply another producer's pending answer at the same instruction.
        pub(crate) owned_activations: crate::activation::OwnedActivations,
        pub(crate) owned_step: Option<crate::activation::StepControl>,
        pub(crate) result: Option<TerminalExecutionResult>,
        pub(crate) returned_byte_sequence: Option<ByteSequenceBinding>,
        pub(crate) returned_element_view: Option<crate::storage::element_views::ElementView>,
        pub(crate) returned_claims: Vec<terminal_psi::StructuralResultClaimBinding>,
        pub(crate) crash: Option<TerminalCrash>,
        pub(crate) external_completion:
            Option<crate::boundary::results::TerminalExternalCompletion>,
        pub(crate) external_demands:
            Vec<crate::engine::capabilities::TerminalExternalCompletionDemand>,
        pub(crate) external_bindings: BTreeMap<BoundaryMachineId, TerminalProcessExitAdmission>,
        pub(crate) process_domain:
            Option<std::sync::Arc<crate::embedding::instance::SimulatedProcessDomain>>,
        pub(crate) established_erased_fields: Vec<TerminalEstablishedErasedField>,
        pub(crate) effects: Vec<TerminalEffect>,
        pub(crate) failed_call_result: Option<SuspendedCallResult>,
        pub(crate) failed_return: Option<FailedReturn>,
        _frame_storage: Option<EvaluationStorageLease>,
    }

    pub(crate) struct SuspendedCall {
        // A retired producer only witnesses a return made by this call.
        pub(crate) retired_structural_homes:
            Vec<(PlaceId, TerminalStructuralValue, Option<ReferenceReferent>)>,
        pub(crate) access_view_occurrences: BTreeMap<TerminalAccessViewInput, AccessViewOccurrence>,
        pub(crate) loan_completions: Vec<terminal_psi::LoanCompletion>,
        pub(crate) values: RuntimeRows<ValueId, TerminalScalarValue>,
        pub(crate) structural_values: RuntimeRows<PlaceId, TerminalStructuralValue>,
        pub(crate) linear_homes: RuntimeRows<PlaceId, TerminalStructuralValue>,
        pub(crate) aggregate_argument_backings: RuntimeRows<PlaceId, AggregateBacking>,
        pub(crate) scalar_array_values: crate::storage::scalar_array::ScalarArrayBindings,
        pub(crate) byte_sequence_values: RuntimeRows<PlaceId, ByteSequenceBinding>,
        pub(crate) primitive_loan_values:
            RuntimeRows<PlaceId, crate::storage::primitive_storage::PrimitiveLoan>,
        pub(crate) element_view_values:
            RuntimeRows<PlaceId, crate::storage::element_views::ElementView>,
        pub(crate) live_affine_frontier: BTreeSet<StructuralAffineDiscard>,
        pub(crate) live_claims: BTreeMap<ClaimId, LiveClaim>,
        pub(crate) current_machine: MachineId,
        pub(crate) current: BlockId,
        pub(crate) next_operation: usize,
        pub(crate) result: SuspendedCallResult,
        pub(crate) _frame_storage: Option<EvaluationStorageLease>,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub(crate) struct LiveClaim {
        pub(crate) place: Option<PlaceId>,
        pub(crate) path: Vec<StructuralPathSegment>,
        pub(crate) multiplicity: Option<StructuralMultiplicity>,
    }

    impl LiveClaim {
        pub(crate) fn path_multiplicity(
            path: &[StructuralPathSegment],
            declared: StructuralMultiplicity,
        ) -> StructuralMultiplicity {
            if path.is_empty() {
                declared
            } else {
                StructuralMultiplicity::Linear
            }
        }

        pub(crate) fn at(
            place: PlaceId,
            path: Vec<StructuralPathSegment>,
            declared: StructuralMultiplicity,
        ) -> Self {
            let multiplicity = Self::path_multiplicity(&path, declared);
            Self {
                place: Some(place),
                path,
                multiplicity: Some(multiplicity),
            }
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub(crate) enum ResultClaimOrigin {
        CalleeReturn,
        CheckedProvider,
    }

    impl ResultClaimOrigin {
        pub(crate) fn result_qualifications_match(
            self,
            result: &terminal_psi::StructuralOperationResult,
            declared: &[semantic_vocabulary::StructuralDomainId],
        ) -> bool {
            let mut expected = declared.to_vec();
            if self == Self::CheckedProvider {
                for establishment in &result.qualification_establishments {
                    if !expected.contains(&establishment.domain) {
                        expected.push(establishment.domain);
                    }
                }
                expected.sort();
            }
            result.qualifications == expected
        }

        pub(crate) fn result_projected_qualifications_match(
            self,
            result: &terminal_psi::StructuralOperationResult,
            declared: &[terminal_psi::StructuralPathQualification],
            preserved: &[terminal_psi::StructuralPathQualification],
        ) -> bool {
            if self != Self::CalleeReturn && !preserved.is_empty() {
                return false;
            }
            if self == Self::CheckedProvider {
                result
                    .projected_qualifications
                    .iter()
                    .all(|row| declared.contains(row))
            } else {
                let mut expected = declared.to_vec();
                expected.extend_from_slice(preserved);
                expected.sort();
                expected.dedup();
                result.projected_qualifications == expected
            }
        }
    }

    pub(crate) enum SuspendedCallResult {
        Scalar(ValueId),
        Unit,
        NoNormal {
            callee: MachineId,
            edge: EdgeId,
        },
        ExternalCompletion {
            boundary: semantic_vocabulary::BoundaryMachineId,
            edge: EdgeId,
        },
        Structural {
            result: StructuralOperationResult,
            opened_owner: Option<semantic_vocabulary::CallableContractId>,
            claim_origin: ResultClaimOrigin,
            expected_reference_backings: Vec<Vec<crate::storage::reference::ReferenceBacking>>,
            preserved_projected_qualifications: Vec<terminal_psi::StructuralPathQualification>,
            profile_completion:
                Option<crate::storage::provider_storage::profiles::PendingResourceProfile>,
        },
        OwnedCleanups {
            remaining: std::vec::IntoIter<terminal_psi::TerminalAffineCleanupAction>,
            continuation: CleanupContinuation,
        },
    }

    pub(crate) enum CleanupContinuation {
        Return(CompletedReturn),
        Successor {
            target: BlockId,
            bindings: crate::engine::terminators::block_bindings::BlockBindings,
        },
    }

    pub(crate) struct CompletedReturn {
        pub(crate) value: TerminalExecutionResult,
        pub(crate) returned_claims: Vec<terminal_psi::StructuralResultClaimBinding>,
        pub(crate) destination: Option<StructuralOperationResult>,
        pub(crate) rebound_claims: Option<BTreeMap<ClaimId, LiveClaim>>,
        pub(crate) byte_sequence: Option<ByteSequenceBinding>,
        pub(crate) element_view: Option<crate::storage::element_views::ElementView>,
    }

    impl CompletedReturn {
        pub(crate) fn plain(value: TerminalExecutionResult) -> Self {
            Self {
                value,
                returned_claims: Vec::new(),
                destination: None,
                rebound_claims: None,
                byte_sequence: None,
                element_view: None,
            }
        }
    }

    pub(crate) struct FailedReturn {
        pub(crate) _completed: CompletedReturn,
        pub(crate) _expected: Option<SuspendedCallResult>,
        pub(crate) _loan_completions: Vec<terminal_psi::LoanCompletion>,
    }

    macro_rules! operation_kind {
    ($operation:expr => $variant:ident $($fields:tt)*) => {
        let OperationKind::$variant $($fields)* = &$operation.kind else {
            return Err($crate::boundary::errors::malformed());
        };
    };
}

    pub(crate) use operation_kind;

    macro_rules! dispatched_operation {
    ($operation:expr => $variant:ident $($fields:tt)*) => {
        let OperationKind::$variant $($fields)* = $operation.kind else {
            unreachable!(
                "dispatched operation kind mismatch: {}",
                stringify!($variant)
            )
        };
    };
}

    pub(crate) use dispatched_operation;

    macro_rules! frame_field_mut {
        ($execution:ident, $depth:expr, $field:ident) => {
            if $depth == $execution.call_stack.current() {
                &mut $execution.$field
            } else {
                &mut $execution
                    .call_stack
                    .get_mut($depth)
                    .ok_or($crate::boundary::errors::malformed())?
                    .$field
            }
        };
    }

    pub(crate) use frame_field_mut;
}
