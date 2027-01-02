// Defines `TerminalExecution`, `SuspendedCall`, `LiveClaim`, return continuations, and operation/frame dispatch macros.

use super::*;

pub(crate) enum TerminatorFlow {
    Continue,
    ContinueNoSettle,
    Yield(TerminalExecutionStatus),
}

pub(crate) enum OperationFlow {
    Advance,
    Redispatch,
    Yield(TerminalExecutionStatus),
}

/// Host dispatch and custody checks always run. Only the optional history
/// of completed effects can be omitted for output-only execution.
#[derive(Default)]
pub(crate) struct EffectHistory {
    events: Vec<TerminalEffect>,
    stopped: bool,
}

impl EffectHistory {
    pub(crate) fn push(&mut self, effect: TerminalEffect) {
        if !self.stopped {
            self.events.push(effect);
        }
    }

    pub(crate) fn stop(&mut self) {
        self.stopped = true;
    }

    pub(crate) fn take(&mut self) -> Vec<TerminalEffect> {
        std::mem::take(&mut self.events)
    }

    pub(super) fn recorded(&self) -> &[TerminalEffect] {
        &self.events
    }
}

pub struct TerminalExecution<'artifact> {
    // Evaluation policy, compilation-time helpers, and host environments.
    pub(crate) float_evaluation: crate::float_result_policy::FloatEvaluation,
    pub(crate) issued_layout_target: Option<Box<crate::layout_target::IssuedLayoutTarget>>,
    /// Concrete reference types at the checked call's exact argument storage homes.
    /// Used only while preparing that call, before the callee starts.
    pub(crate) opened_call_references: RuntimeRows<StructuralRuntimePlace, StructuralTypeId>,
    pub(crate) call_observations: Option<Box<crate::call_observations::CallObservations>>,
    pub(crate) scalar_applications: Option<psi_scalar_applications::ScalarApplicationValues>,
    pub(crate) scalar_entry_checks: Option<psi_scalar_applications::ScalarEntryChecks>,
    pub(crate) entry_results: Option<crate::boundary::entry_results::EntryResults>,
    pub(crate) account: Option<EvaluationInvocationAccount>, // Sponsor storage/budget lease; `None` enables the un-accounted fast path.
    pub(crate) local_account: Option<LocalAccount>, // Single-threaded Rc share of `account` eliminating per-table/per-frame atomic RMWs.
    pub(crate) failure: Option<TerminalInterpretError>, // Latched fatal error; once set, every subsequent resume returns this error.
    pub(crate) provider_storage: RuntimeProviderStorage,
    pub(crate) entry_storage_open: bool, // Cleared on the first resume right after `capture_entry_reference_backings`.
    pub(crate) entry_reference_backings: Option<crate::storage::reference::EntryReferenceBackings>,
    pub(crate) activation_storage: RuntimeActivationStorage,
    pub(crate) program:
        std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram<'artifact>>,
    pub(crate) x86_flags: Option<crate::boundary::effects::TerminalX86FlagsEnvironment>,
    /// Modeled architectural AArch64 `PSTATE.DIT` register image (bit 24 = `1 << 24`).
    pub(crate) aarch64_dit_state: u64,
    /// Depth of currently open authored AArch64 DIT intervals on this execution context.
    pub(crate) aarch64_dit_owned_depth: u32,
    pub(crate) memory_ordering: Option<crate::TerminalMemoryOrderingEnvironment>,
    pub(crate) processor_state: Option<crate::TerminalProcessorStateEnvironment>,
    pub(crate) boundary_supplies:
        crate::SortedIdMap<BoundaryMachineId, crate::boundary::effects::AdmittedBoundarySupply>,
    pub(crate) native_code_layouts:
        Option<std::sync::Arc<crate::TerminalNativeCodeLayoutEnvironment>>,

    // Active frame registers and per-frame value bindings (swapped with `SuspendedCall` across calls).
    pub(crate) values: crate::storage::scalar_slots::ScalarSlots,
    pub(crate) free_scalar_slabs: crate::storage::scalar_slots::ScalarPool,
    pub(crate) scratch: crate::instructions::vm::DispatchScratch,
    pub(super) free_bindings: arena::IdTable<PlaceId, BorrowedBindings>,
    pub(crate) structural_values: DensePlaceRows<TerminalStructuralValue>,
    pub(crate) linear_homes: DensePlaceRows<TerminalStructuralValue>,
    /// Strictly increasing entry argument indices. Owned arguments have no row.
    pub(crate) borrowed_entry_storage: std::sync::Arc<[(u32, PlaceId, TerminalStructuralValue)]>,
    pub(crate) private_entry_ram: Vec<crate::storage::reference::placed::PrivateEntryRamAllocation>,
    pub(crate) aggregate_argument_backings: DensePlaceRows<AggregateBacking>,

    // Execution-wide storage, reference, and component-borrowing tables.
    pub(crate) original_storage_roots:
        RuntimeRows<StructuralRuntimePlace, OriginalStorageAllocation>,
    pub(crate) original_byte_cells: RuntimeRows<(u64, usize), OriginalByteCell>,
    pub(crate) reference_referents: RuntimeRows<StructuralRuntimePlace, ReferenceReferent>,
    pub(crate) retired_storage_dirty: bool, // Set when binding transfers need to be published before the next operation.
    pub(crate) retired_on_block_entry:
        crate::SortedIdMap<(MachineId, BlockId), std::sync::Arc<[PlaceId]>>,
    pub(crate) retired_structural_homes: Vec<(
        PlaceId,
        TerminalStructuralValue,
        Option<Box<ReferenceReferent>>,
    )>,
    pub(crate) structural_primitive_storage: ScalarStorageRows<StructuralRuntimePlace>,
    pub(crate) scratch_array_place: StructuralRuntimePlace, // Reusable key buffer for array-element lookups to avoid allocating a `Vec` per index.
    pub(crate) fast_field_table: crate::instructions::vm::FastFieldTable,
    pub(crate) fast_array_table: crate::instructions::vm::FastArrayTable,
    pub(crate) structural_primitive_entry_places: RuntimeRows<u32, StructuralRuntimePlace>,
    pub(crate) local_structural_identities: LocalStructuralIdentities,
    pub(crate) storage_lifetimes: crate::storage::structural_storage::StorageLifetimes,
    pub(crate) structural_scalar_fields: ScalarStorageRows<StructuralScalarRuntimeField>,
    pub(crate) structural_byte_sequence_fields:
        RuntimeRows<StructuralByteSequenceRuntimeField, ByteSequenceBinding>,
    pub(crate) structural_element_view_fields:
        RuntimeRows<StructuralRuntimePlace, crate::storage::element_views::ElementView>,
    pub(crate) structural_byte_descriptors:
        RuntimeRows<StructuralRuntimePlace, ByteSequenceBinding>,
    pub(crate) structural_byte_storage:
        RuntimeRows<StructuralRuntimePlace, StructuralByteArrayStorage>,
    pub(crate) byte_storage_may_have_residents: bool,
    pub(crate) array_initialization: ArrayInitialization,
    pub(crate) structural_cases: RuntimeRows<StructuralRuntimePlace, StructuralCaseContents>,
    /// Concrete record storage installed at an authenticated package field.
    pub(crate) package_owner_storage:
        RuntimeRows<StructuralRuntimePlace, semantic_vocabulary::StructuralTypeId>,
    pub(crate) structural_host_atoms: RuntimeRows<StructuralRuntimePlace, HostStructuralPayload>,
    pub(crate) component_byte_arrays:
        RuntimeRows<StructuralRuntimePlace, crate::component_byte_loans::ComponentByteArray>,
    pub(crate) component_lent_host_atoms: RuntimeRows<StructuralRuntimePlace, ()>,
    pub(crate) component_borrowed_addresses: RuntimeRows<
        crate::storage::storage_addresses::ScalarStorageAddressKey,
        crate::storage::storage_addresses::ScalarStorageAddress,
    >,
    pub(crate) guest_address_table: crate::storage_primitives::guest_memory::GuestAddressTable,
    pub(crate) core_residents: crate::storage::provider_storage::core_resident::CoreResidentStorage,
    pub(crate) mem_arena: crate::memory::mem_arena::LeafPsiMemArena,

    pub(crate) scalar_array_values: crate::storage::scalar_array::ScalarArrayBindings,
    pub(crate) byte_sequence_values: DensePlaceRows<ByteSequenceBinding>,
    pub(crate) primitive_loan_values:
        DensePlaceRows<crate::storage::primitive_storage::PrimitiveLoan>,
    pub(crate) element_view_values: DensePlaceRows<crate::storage::element_views::ElementView>,

    // Custody, control cursor, call stack, and terminal outcomes.
    pub(crate) live_affine_frontier: crate::SortedIdSet<StructuralAffineDiscard>,
    pub(crate) access_view_occurrences:
        crate::SortedIdMap<TerminalAccessViewInput, AccessViewOccurrence>,
    pub(crate) live_claims: crate::SortedIdMap<ClaimId, LiveClaim>,
    pub(crate) current_machine: MachineId,
    pub(crate) current: BlockId,
    pub(crate) next_operation: usize, // `0..ops.len()` indexes an operation; `ops.len()` points at the block terminator.
    pub(crate) call_stack: crate::frame_store::Frames<SuspendedCall>,
    // Deferred `(frame_slot, return_edge, return_units)` entries recorded by
    // in-place tail-call reuse (`FastBorrowedCall` -> `FastReturnUnit`) so exact
    // return-edge metering and attribution are preserved without pushing frames.
    pub(crate) tail_return_edges: arena::IdTable<EdgeId, (u32, EdgeId, u64)>,
    pub(crate) draining_tail_returns: Option<u32>,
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
    pub(crate) external_completion: Option<crate::boundary::results::TerminalExternalCompletion>,
    pub(crate) external_demands: Vec<crate::engine::capabilities::TerminalExternalCompletionDemand>,
    pub(crate) external_bindings:
        crate::SortedIdMap<BoundaryMachineId, TerminalProcessExitAdmission>,
    pub(crate) runtime_provider_callables: crate::SortedIdMap<
        semantic_vocabulary::MachineDescriptorId,
        semantic_vocabulary::CallableContractId,
    >,
    pub(crate) process_domain:
        Option<std::sync::Arc<crate::embedding::instance::SimulatedProcessDomain>>,
    pub(crate) established_erased_fields: Vec<TerminalEstablishedErasedField>,
    pub(crate) effects: EffectHistory,
    pub(crate) failed_call_result: Option<SuspendedCallResult>, // Retains outgoing backing when a frame allocation hits the storage budget.
    pub(crate) failed_return: Option<FailedReturn>,
    pub(super) _frame_storage: Option<EvaluationStorageLease>,
}

impl TerminalExecution<'_> {
    /// Returns the leaf-allocated byte memory arena if this execution has
    /// touched byte memory (`None` for pure scalar runs).
    #[inline]
    pub fn mem_arena(&self) -> Option<&crate::memory::mem_arena::PsiMemArena> {
        self.mem_arena.get()
    }

    /// Lazily allocates and returns the leaf-allocated byte memory arena.
    #[inline]
    pub fn mem_arena_mut(&mut self) -> &mut crate::memory::mem_arena::PsiMemArena {
        self.mem_arena.get_or_init()
    }

    /// Resets only the dirty prefix of the byte memory arena (O(1) no-op if
    /// never allocated).
    #[inline]
    pub fn reset_mem_arena(&mut self) {
        self.mem_arena.reset();
    }
}

// These three tables are populated directly by compiled borrowed calls.
// Keep cleared rows per outstanding call so nested calls never alias them.
pub(super) struct BorrowedBindings {
    values: DensePlaceRows<TerminalStructuralValue>,
    bytes: DensePlaceRows<ByteSequenceBinding>,
    views: DensePlaceRows<crate::storage::element_views::ElementView>,
}

impl TerminalExecution<'_> {
    pub(crate) fn acquire_borrowed_bindings(&mut self) {
        if let Some(bindings) = self.free_bindings.pop() {
            self.structural_values = bindings.values;
            self.byte_sequence_values = bindings.bytes;
            self.element_view_values = bindings.views;
        }
    }

    pub(crate) fn recycle_borrowed_bindings(&mut self) {
        self.structural_values.clear();
        self.byte_sequence_values.clear();
        self.element_view_values.clear();
        self.free_bindings.push(BorrowedBindings {
            values: self.structural_values.take(),
            bytes: self.byte_sequence_values.take(),
            views: self.element_view_values.take(),
        });
    }
}

pub(crate) struct SuspendedCall {
    pub(crate) recycle_bindings: bool,
    // A retired producer only witnesses a return made by this call.
    pub(crate) retired_structural_homes: Vec<(
        PlaceId,
        TerminalStructuralValue,
        Option<Box<ReferenceReferent>>,
    )>,
    pub(crate) access_view_occurrences:
        crate::SortedIdMap<TerminalAccessViewInput, AccessViewOccurrence>,
    pub(crate) loan_completions: Vec<terminal_psi::LoanCompletion>,
    pub(crate) values: crate::storage::scalar_slots::ScalarSlots,
    pub(crate) structural_values: DensePlaceRows<TerminalStructuralValue>,
    pub(crate) linear_homes: DensePlaceRows<TerminalStructuralValue>,
    pub(crate) aggregate_argument_backings: DensePlaceRows<AggregateBacking>,
    pub(crate) scalar_array_values: crate::storage::scalar_array::ScalarArrayBindings,
    pub(crate) byte_sequence_values: DensePlaceRows<ByteSequenceBinding>,
    pub(crate) primitive_loan_values:
        DensePlaceRows<crate::storage::primitive_storage::PrimitiveLoan>,
    pub(crate) element_view_values: DensePlaceRows<crate::storage::element_views::ElementView>,
    pub(crate) live_affine_frontier: crate::SortedIdSet<StructuralAffineDiscard>,
    pub(crate) live_claims: crate::SortedIdMap<ClaimId, LiveClaim>,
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
        if self != Self::CheckedProvider {
            return result.qualifications == declared;
        }
        if result.qualification_establishments.is_empty() && declared.is_sorted() {
            return result.qualifications == declared;
        }
        let mut expected =
            Vec::with_capacity(declared.len() + result.qualification_establishments.len());
        expected.extend_from_slice(declared);
        for establishment in &result.qualification_establishments {
            if !expected.contains(&establishment.domain) {
                expected.push(establishment.domain);
            }
        }
        if !expected.is_sorted() {
            expected.sort_unstable();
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
        } else if preserved.is_empty() && declared.windows(2).all(|pair| pair[0] < pair[1]) {
            result.projected_qualifications == declared
        } else {
            let mut expected = Vec::with_capacity(declared.len() + preserved.len());
            expected.extend_from_slice(declared);
            expected.extend_from_slice(preserved);
            if !expected.is_sorted() {
                expected.sort_unstable();
            }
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
        expected_reference_backings: crate::storage::reference::ReferenceBackingRows,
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
    pub(crate) secrecy: semantic_vocabulary::ScalarSecrecy,
    pub(crate) returned_claims: Vec<terminal_psi::StructuralResultClaimBinding>,
    pub(crate) destination: Option<StructuralOperationResult>,
    pub(crate) rebound_claims: Option<crate::SortedIdMap<ClaimId, LiveClaim>>,
    pub(crate) byte_sequence: Option<ByteSequenceBinding>,
    pub(crate) element_view: Option<crate::storage::element_views::ElementView>,
}

impl CompletedReturn {
    pub(crate) fn plain(value: TerminalExecutionResult) -> Self {
        Self {
            value,
            secrecy: semantic_vocabulary::ScalarSecrecy::Public,
            returned_claims: Vec::new(),
            destination: None,
            rebound_claims: None,
            byte_sequence: None,
            element_view: None,
        }
    }

    pub(crate) fn scalar(
        value: TerminalExecutionResult,
        secrecy: semantic_vocabulary::ScalarSecrecy,
    ) -> Self {
        Self {
            value,
            secrecy,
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
