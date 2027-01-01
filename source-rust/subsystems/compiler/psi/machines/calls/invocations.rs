// Support module providing borrowed invocation iterators and the `ExternalReach` classifier across operations, terminators, and edge cleanups.

use super::super::{OperationKind, Terminator};
use crate::{ClaimTransfer, CrashRouteBucket, StructuralArgument};
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, ExternalCompletionKind, InvocationSite, MachineId, ObligationId,
    ProofTerm, ScalarTerm, ValueId,
};

#[derive(Clone, Copy)]
pub struct BoundaryInvocation<'a> {
    pub block: BlockId,
    pub site: InvocationSite,
    pub boundary: BoundaryMachineId,
    pub arguments: &'a [ValueId],
    pub structural_arguments: &'a [StructuralArgument],
    pub requirement_obligations: &'a [ObligationId],
    pub completion: BoundaryInvocationCompletion<'a>,
}

#[derive(Clone, Copy)]
pub enum BoundaryInvocationCompletion<'a> {
    Normal {
        result: &'a super::super::OperationResult,
        receipts: &'a [crate::CompletionReceipt],
    },
    External(ExternalCompletionKind),
}

impl super::super::Block {
    pub fn boundary_invocations(&self) -> impl Iterator<Item = BoundaryInvocation<'_>> {
        self.operations
            .iter()
            .filter_map(|operation| {
                let OperationKind::BoundaryCall {
                    boundary,
                    arguments,
                    structural_arguments,
                    completion_receipts,
                    requirement_obligations,
                } = &operation.kind
                else {
                    return None;
                };
                Some(BoundaryInvocation {
                    block: self.id,
                    site: InvocationSite::Operation(operation.id),
                    boundary: *boundary,
                    arguments,
                    structural_arguments,
                    requirement_obligations,
                    completion: BoundaryInvocationCompletion::Normal {
                        result: &operation.result,
                        receipts: completion_receipts,
                    },
                })
            })
            .chain(
                if let Terminator::ExternalCompletion {
                    edge,
                    boundary,
                    kind,
                    arguments,
                    structural_arguments,
                    requirement_obligations,
                    ..
                } = &self.terminator
                {
                    Some(BoundaryInvocation {
                        block: self.id,
                        site: InvocationSite::ExternalCompletion(*edge),
                        boundary: *boundary,
                        arguments,
                        structural_arguments,
                        requirement_obligations,
                        completion: BoundaryInvocationCompletion::External(*kind),
                    })
                } else {
                    None
                },
            )
    }
}

impl super::super::TerminalMachine {
    pub fn boundary_invocations(&self) -> impl Iterator<Item = BoundaryInvocation<'_>> {
        self.blocks
            .iter()
            .flat_map(super::super::Block::boundary_invocations)
    }
}

#[derive(Clone, Copy)]
pub struct CallableInvocationInputs<'a> {
    pub callee: ValueId,
    pub contract: semantic_vocabulary::CallableContractId,
    pub arguments: &'a [ValueId],
    pub erased_arguments: &'a [ScalarTerm],
    pub erased_proof_arguments: &'a [ProofTerm],
    pub structural_arguments: &'a [StructuralArgument],
    pub claim_transfers: &'a [ClaimTransfer],
    pub requirement_obligations: &'a [ObligationId],
    pub crash_continuations: &'a [CrashRouteBucket],
}

#[derive(Clone, Copy)]
pub struct CallableInvocation<'a> {
    pub site: semantic_vocabulary::InvocationSite,
    pub inputs: CallableInvocationInputs<'a>,
}

impl OperationKind {
    pub fn callable_invocation(&self) -> Option<CallableInvocationInputs<'_>> {
        let Self::CallMachine {
            callee,
            contract,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
        } = self
        else {
            return None;
        };
        Some(CallableInvocationInputs {
            callee: *callee,
            contract: *contract,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
        })
    }
}

impl super::super::TerminalMachine {
    pub fn callable_invocations(&self) -> impl Iterator<Item = CallableInvocation<'_>> {
        self.operations().filter_map(|operation| {
            operation
                .kind
                .callable_invocation()
                .map(|inputs| CallableInvocation {
                    site: semantic_vocabulary::InvocationSite::Operation(operation.id),
                    inputs,
                })
        })
    }
}

#[derive(Clone, Copy)]
pub struct ModuleInvocationInputs<'a, Callable = MachineId> {
    pub callee: Callable,
    /// A selected call uses this public contract while executing `callee`.
    /// A direct call leaves it absent and uses the body's own contract.
    pub required_contract: Option<semantic_vocabulary::ContractId>,
    pub arguments: &'a [ValueId],
    pub erased_arguments: &'a [ScalarTerm],
    pub erased_proof_arguments: &'a [ProofTerm],
    pub structural_arguments: &'a [StructuralArgument],
    pub claim_transfers: &'a [ClaimTransfer],
    pub completion_receipts: &'a [crate::CompletionReceipt],
    pub requirement_obligations: &'a [ObligationId],
    pub crash_continuations: &'a [CrashRouteBucket],
}

impl<'a> ModuleInvocationInputs<'a> {
    pub const fn declared(self) -> ModuleInvocationInputs<'a, super::super::TargetMachineCallable> {
        ModuleInvocationInputs {
            callee: super::super::TargetMachineCallable::Machine(self.callee),
            required_contract: self.required_contract,
            arguments: self.arguments,
            erased_arguments: self.erased_arguments,
            erased_proof_arguments: self.erased_proof_arguments,
            structural_arguments: self.structural_arguments,
            claim_transfers: self.claim_transfers,
            completion_receipts: self.completion_receipts,
            requirement_obligations: self.requirement_obligations,
            crash_continuations: self.crash_continuations,
        }
    }
}

impl OperationKind {
    /// The two declaration namespaces share call operands and obligation
    /// custody. Machine-only consumers keep `module_invocation`; callers
    /// judging interface contracts use the exact declared target here.
    pub fn declared_invocation(
        &self,
    ) -> Option<ModuleInvocationInputs<'_, super::super::TargetMachineCallable>> {
        if let Self::BoundaryCall {
            boundary,
            arguments,
            structural_arguments,
            completion_receipts,
            requirement_obligations,
        } = self
        {
            return Some(ModuleInvocationInputs {
                callee: super::super::TargetMachineCallable::Boundary(*boundary),
                required_contract: None,
                arguments,
                erased_arguments: &[],
                erased_proof_arguments: &[],
                structural_arguments,
                claim_transfers: &[],
                completion_receipts,
                requirement_obligations,
                crash_continuations: &[],
            });
        }
        self.module_invocation()
            .map(ModuleInvocationInputs::declared)
    }

    pub fn module_invocation(&self) -> Option<ModuleInvocationInputs<'_>> {
        let (
            callee,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
        ) = if let Self::Call {
            callee,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            requirement_obligations,
            crash_continuations,
        } = self
        {
            (
                *callee,
                arguments.as_slice(),
                erased_arguments.as_slice(),
                erased_proof_arguments.as_slice(),
                &[][..],
                &[][..],
                requirement_obligations.as_slice(),
                crash_continuations.as_slice(),
            )
        } else if let Self::CallUnit {
            callee,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
        }
        | Self::CallStructuralScalar {
            callee,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
        }
        | Self::CallStructuralWithScalarArguments {
            callee,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            ..
        } = self
        {
            (
                *callee,
                arguments.as_slice(),
                erased_arguments.as_slice(),
                erased_proof_arguments.as_slice(),
                structural_arguments.as_slice(),
                claim_transfers.as_slice(),
                requirement_obligations.as_slice(),
                crash_continuations.as_slice(),
            )
        } else if let Self::CallStructural {
            callee,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            ..
        } = self
        {
            (
                *callee,
                &[][..],
                &[][..],
                &[][..],
                structural_arguments.as_slice(),
                claim_transfers.as_slice(),
                requirement_obligations.as_slice(),
                crash_continuations.as_slice(),
            )
        } else {
            return None;
        };
        Some(ModuleInvocationInputs {
            callee,
            required_contract: None,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            completion_receipts: &[],
            requirement_obligations,
            crash_continuations,
        })
    }
}

impl Terminator {
    /// A terminator that is a call, with its invocation site: a machine
    /// call with no normal return, or a boundary requirement that
    /// completes externally. The two declaration namespaces share call
    /// operands and obligation custody here as they do for calls that
    /// return (`OperationKind::declared_invocation`).
    pub fn declared_invocation(
        &self,
    ) -> Option<(
        InvocationSite,
        ModuleInvocationInputs<'_, super::super::TargetMachineCallable>,
    )> {
        if let Self::ExternalCompletion {
            edge,
            boundary,
            arguments,
            structural_arguments,
            requirement_obligations,
            ..
        } = self
        {
            Some((
                InvocationSite::ExternalCompletion(*edge),
                ModuleInvocationInputs {
                    callee: super::super::TargetMachineCallable::Boundary(*boundary),
                    required_contract: None,
                    arguments,
                    erased_arguments: &[],
                    erased_proof_arguments: &[],
                    structural_arguments,
                    claim_transfers: &[],
                    completion_receipts: &[],
                    requirement_obligations,
                    crash_continuations: &[],
                },
            ))
        } else {
            self.module_invocation_record()
                .map(|call| (call.site, call.inputs.declared()))
        }
    }

    pub fn module_invocation(&self) -> Option<ModuleInvocationInputs<'_>> {
        self.module_invocation_record().map(|call| call.inputs)
    }

    fn module_invocation_record(&self) -> Option<ModuleInvocation<'_>> {
        let Self::InvokeNoNormal {
            edge,
            static_reach_binding,
            callee,
            required_contract,
            arguments,
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
        } = self
        else {
            return None;
        };
        Some(ModuleInvocation {
            site: InvocationSite::InvokeNoNormal(*edge),
            static_reach_binding: *static_reach_binding,
            inputs: ModuleInvocationInputs {
                callee: *callee,
                required_contract: *required_contract,
                arguments,
                erased_arguments,
                erased_proof_arguments,
                structural_arguments,
                claim_transfers,
                completion_receipts: &[],
                requirement_obligations,
                crash_continuations,
            },
        })
    }
}

#[derive(Clone, Copy)]
pub struct ModuleInvocation<'a> {
    pub site: semantic_vocabulary::InvocationSite,
    pub static_reach_binding: Option<u32>,
    pub inputs: ModuleInvocationInputs<'a>,
}

impl super::super::Block {
    // Emit invocations in execution order: ordinary operations first, then a
    // non-returning terminator call, then owned cleanup calls on outgoing edges
    // where each edge's `action_ordinal` restarts at 0 (matching raw cleanup
    // roster positions, including non-invoking cleanup actions).
    pub fn module_invocations(&self) -> impl Iterator<Item = ModuleInvocation<'_>> {
        self.operations
            .iter()
            .filter_map(|operation| {
                operation
                    .module_invocation()
                    .map(|inputs| ModuleInvocation {
                        site: semantic_vocabulary::InvocationSite::Operation(operation.id),
                        static_reach_binding: operation.static_reach_binding,
                        inputs,
                    })
            })
            .chain(self.terminator.module_invocation_record())
            .chain(
                self.terminator
                    .cleanup_rosters()
                    .flat_map(|(edge, actions)| {
                        actions
                            .iter()
                            .enumerate()
                            .filter_map(move |(ordinal, action)| {
                                let crate::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                                    action
                                else {
                                    return None;
                                };
                                Some(ModuleInvocation {
                                    site: semantic_vocabulary::InvocationSite::Cleanup {
                                        edge,
                                        action_ordinal: u32::try_from(ordinal).expect(
                                            "cleanup action ordinal exceeds its portable identity",
                                        ),
                                    },
                                    static_reach_binding: None,
                                    inputs: cleanup.module_invocation(),
                                })
                            })
                    }),
            )
    }
}

impl super::super::TerminalMachine {
    pub fn module_invocations(&self) -> impl Iterator<Item = ModuleInvocation<'_>> {
        self.blocks
            .iter()
            .flat_map(super::super::Block::module_invocations)
    }
}

/// Code outside the machine's own storage that one operation or terminator
/// runs. `UnoptimizedMachineBehavior::capture` inventories these, and the
/// ownership walk fences them while borrowed storage is vacant, so a new
/// call or service instruction reaches both through this one classifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternalReach {
    /// A call into a machine of the module.
    Machine(MachineId),
    /// A call into a boundary machine.
    Boundary(BoundaryMachineId),
    /// An instruction that touches machine state outside the program's
    /// storage, with the service that authorizes it when it names one.
    InstructionService(Option<semantic_vocabulary::ServiceId>),
    /// A call through a computed machine value or a dynamic interface slot,
    /// whose callee the operation does not name.
    ComputedCall,
}

impl OperationKind {
    pub const fn external_reach(&self) -> Option<ExternalReach> {
        Some(match self {
            Self::Call { callee, .. }
            | Self::CallUnit { callee, .. }
            | Self::CallStructuralScalar { callee, .. }
            | Self::CallStructural { callee, .. }
            | Self::CallStructuralWithScalarArguments { callee, .. } => {
                ExternalReach::Machine(*callee)
            }
            Self::BoundaryCall { boundary, .. } => ExternalReach::Boundary(*boundary),
            Self::CallMachine { .. } => ExternalReach::ComputedCall,
            Self::ActivateTaskRegister { service, .. }
            | Self::ReadTaskRegister { service, .. }
            | Self::ReloadSegmentDescriptors { service, .. }
            | Self::ReadSegmentSelector { service, .. }
            | Self::GlobalDescriptorTable { service, .. }
            | Self::PortWrite { service, .. } => ExternalReach::InstructionService(Some(*service)),
            Self::RegisterAccess { service, .. } | Self::ScalarDeclassify { service, .. } => {
                ExternalReach::InstructionService(*service)
            }
            Self::CpuSupports { .. }
            | Self::PackedIntegerUnary { .. }
            | Self::PackedIntegerBinary { .. }
            | Self::PackedIntegerTernary { .. }
            | Self::PackedFloatUnary { .. }
            | Self::PackedFloatBinary { .. }
            | Self::PackedFloatTernary { .. }
            | Self::ReadScalarApplication { .. }
            | Self::EstablishNativeCodeLayout { .. }
            | Self::MachineAddress { .. }
            | Self::BorrowAt { .. }
            | Self::UpgradeMutability { .. }
            | Self::StorageAddress { .. }
            | Self::StorageAlignment { .. }
            | Self::FixedArrayLength { .. }
            | Self::FxState { .. }
            | Self::EstablishAccessReference { .. }
            | Self::EstablishReference { .. }
            | Self::ReleaseReference { .. }
            | Self::EstablishScalarArray { .. }
            | Self::EstablishActivationClaim { .. }
            | Self::ReleaseActivationClaim { .. }
            | Self::SplitActivationClaim { .. }
            | Self::MergeActivationClaim { .. }
            | Self::EstablishStructuralArray { .. }
            | Self::EstablishZeroedStructural { .. }
            | Self::EstablishStructuralLocal { .. }
            | Self::EstablishPrimitiveLocal { .. }
            | Self::PrimitiveScalarRead { .. }
            | Self::StructuralByteSequenceFieldLength { .. }
            | Self::StructuralByteSequenceFieldByteStore { .. }
            | Self::WriteOnlyPrimitiveStore { .. }
            | Self::ByteSequenceStore { .. }
            | Self::StructuralByteSequenceFieldStore { .. }
            | Self::StructuralByteViewFieldStore { .. }
            | Self::StructuralByteSequenceFieldRead { .. }
            | Self::StructuralScalarFieldStore { .. }
            | Self::MoveStructuralField { .. }
            | Self::StoreStructuralField { .. }
            | Self::EstablishScalarCase { .. }
            | Self::EstablishStructuralCase { .. }
            | Self::StructuralCaseMembership { .. }
            | Self::MoveStructuralValue { .. }
            | Self::DecomposeStructuralValue { .. }
            | Self::TransformContent { .. }
            | Self::StructuralLeafCopy { .. }
            | Self::StructuralCaseLeafCopy { .. }
            | Self::EstablishByteSequenceConcatenation { .. }
            | Self::EstablishByteSequenceLiteral { .. }
            | Self::ByteSequenceLength { .. }
            | Self::ByteSequenceRead { .. }
            | Self::ByteSequenceWrite { .. }
            | Self::ByteSequenceSubslice { .. }
            | Self::ByteSequencePredicate { .. }
            | Self::ByteSequenceEqual { .. }
            | Self::EstablishElementView { .. }
            | Self::EstablishMutableElementView { .. }
            | Self::ElementViewLength { .. }
            | Self::ElementViewRead { .. }
            | Self::ElementViewSubslice { .. }
            | Self::ElementViewFixedArray { .. }
            | Self::ElementViewWrite { .. }
            | Self::EstablishTrivialAffineLocal { .. }
            | Self::EstablishRecord { .. }
            | Self::SelectMachine { .. }
            | Self::IntegerConstant { .. }
            | Self::BooleanConstant { .. }
            | Self::IeeeFloatConstant { .. }
            | Self::FloatResultPolicy { .. }
            | Self::IeeeFloatCompare { .. }
            | Self::ScalarRepresentationView { .. }
            | Self::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Self::ScalarStructuralField { .. }
            | Self::BooleanNot { .. }
            | Self::BooleanEqual { .. }
            | Self::IntegerEqual { .. }
            | Self::IntegerLessThan { .. }
            | Self::IntegerLessOrEqual { .. }
            | Self::IntegerBitwiseNot { .. }
            | Self::IntegerBitOp { .. }
            | Self::IntegerWiden { .. }
            | Self::IntegerExactCast { .. }
            | Self::IntegerBitwiseAnd { .. }
            | Self::IntegerBitwiseOr { .. }
            | Self::IntegerBitwiseXor { .. }
            | Self::WrappingIntegerShiftLeft { .. }
            | Self::WrappingIntegerShiftRight { .. }
            | Self::ExactIntegerShiftLeft { .. }
            | Self::ExactIntegerShiftRight { .. }
            | Self::ExactIntegerAdd { .. }
            | Self::ExactIntegerSubtract { .. }
            | Self::ExactIntegerMultiply { .. }
            | Self::ExactIntegerDivide { .. }
            | Self::ExactIntegerRemainder { .. }
            | Self::WrappingIntegerDivide { .. }
            | Self::WrappingIntegerRemainder { .. }
            | Self::SaturatingIntegerDivide { .. }
            | Self::SaturatingIntegerRemainder { .. }
            | Self::WrappingIntegerAdd { .. }
            | Self::SaturatingIntegerAdd { .. }
            | Self::WrappingIntegerSubtract { .. }
            | Self::SaturatingIntegerSubtract { .. }
            | Self::WrappingIntegerMultiply { .. }
            | Self::SaturatingIntegerMultiply { .. }
            | Self::TrappingInteger { .. }
            | Self::AtomicAccess { .. }
            | Self::AtomicFence { .. }
            | Self::ScalarSelect { .. }
            | Self::ScalarClassify { .. }
            | Self::ReclassifyStorage { .. } => return None,
        })
    }
}

impl Terminator {
    /// The call a terminator makes itself, at the site naming its edge.
    /// Owned cleanup on its edges is read from `cleanup_rosters`.
    pub fn external_reach(&self) -> Option<(InvocationSite, ExternalReach)> {
        match self {
            Self::InvokeNoNormal { edge, callee, .. } => Some((
                InvocationSite::InvokeNoNormal(*edge),
                ExternalReach::Machine(*callee),
            )),
            Self::ExternalCompletion { edge, boundary, .. } => Some((
                InvocationSite::ExternalCompletion(*edge),
                ExternalReach::Boundary(*boundary),
            )),
            Self::EliminateEmpty { .. }
            | Self::Jump { .. }
            | Self::Conditional { .. }
            | Self::StructuralCase { .. }
            | Self::Return { .. }
            | Self::ReturnUnit { .. }
            | Self::ReturnStructural { .. }
            | Self::Crash { .. }
            | Self::PrivilegeExit { .. } => None,
        }
    }
}

#[cfg(test)]
mod boundary_tests {
    use super::*;
    use crate::{Block, Operation, OperationResult};
    use semantic_vocabulary::{EdgeId, OperationId};

    #[test]
    fn cleanup_calls_keep_their_real_action_positions_and_owned_actuals() {
        let edge = EdgeId::new(9).unwrap();
        let place = semantic_vocabulary::PlaceId::new(3).unwrap();
        let callee = MachineId::new(2).unwrap();
        let subject = crate::StructuralArgument {
            place,
            path: Vec::new().into(),
            access: crate::StructuralAccess::Owned,
        };
        let cleanup = crate::OwnedCleanupInvocation {
            subject: subject.clone(),
            structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            cleanup_machine: callee,
            claim_transfers: Vec::new(),
            requirement_obligations: vec![semantic_vocabulary::ObligationId::new(7).unwrap()],
        };
        let block = Block::plain(
            BlockId::new(1).unwrap(),
            Vec::new(),
            Terminator::ReturnUnit {
                edge,
                cleanup_actions: vec![
                    crate::TerminalAffineCleanupAction::RetireHome(place),
                    crate::TerminalAffineCleanupAction::InvokeOwned(cleanup.clone()),
                    crate::TerminalAffineCleanupAction::InvokeOwned(cleanup),
                ]
                .into(),
            },
        );
        let calls = block.module_invocations().collect::<Vec<_>>();
        assert_eq!(calls.len(), 2);
        for (call, action_ordinal) in calls.iter().zip([1, 2]) {
            assert_eq!(
                call.site,
                InvocationSite::Cleanup {
                    edge,
                    action_ordinal
                }
            );
            assert_eq!(call.inputs.callee, callee);
            assert_eq!(
                call.inputs.structural_arguments,
                std::slice::from_ref(&subject)
            );
            assert_eq!(call.inputs.requirement_obligations.len(), 1);
        }
    }

    #[test]
    fn module_calls_keep_terminator_operands_and_binding_after_operations() {
        let high = (1u64 << 32) + 1;
        let operation = OperationId::new(high).unwrap();
        let edge = EdgeId::new(u64::MAX).unwrap();
        let callee = MachineId::new(high).unwrap();
        let contract = semantic_vocabulary::ContractId::new(high).unwrap();
        let argument = crate::StructuralArgument {
            place: semantic_vocabulary::PlaceId::new(high).unwrap(),
            path: Vec::new().into(),
            access: crate::StructuralAccess::SharedBorrow,
        };
        let mut block = Block::plain(
            BlockId::new(high).unwrap(),
            Vec::new(),
            Terminator::InvokeNoNormal {
                edge,
                callee,
                static_reach_binding: Some(0),
                required_contract: Some(contract),
                arguments: vec![ValueId::new(high).unwrap()].into(),
                structural_arguments: vec![argument].into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: vec![ObligationId::new(high).unwrap()].into(),
                crash_continuations: Vec::new().into(),
            },
        );
        block.operations.push(Operation::unsuspended(
            operation,
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        ));
        let mut calls = block.module_invocations();
        assert_eq!(
            calls.next().unwrap().site,
            InvocationSite::Operation(operation)
        );
        let tail = calls.next().unwrap();
        assert!(calls.next().is_none());
        assert_eq!(tail.site, InvocationSite::InvokeNoNormal(edge));
        assert_eq!(
            block.terminator.external_reach(),
            Some((tail.site, ExternalReach::Machine(callee)))
        );
        assert_eq!(tail.static_reach_binding, Some(0));
        assert_eq!(tail.inputs.callee, callee);
        assert_eq!(tail.inputs.required_contract, Some(contract));
        assert_eq!(tail.inputs.structural_arguments.len(), 1);
        assert_eq!(tail.inputs.arguments[0].get(), high);
        assert_eq!(tail.inputs.requirement_obligations[0].get(), high);
        let (site, declared) = block.terminator.declared_invocation().unwrap();
        let direct = block.terminator.module_invocation().unwrap();
        assert_eq!(site, tail.site);
        assert_eq!(declared.required_contract, Some(contract));
        assert!(std::ptr::eq(
            declared.structural_arguments,
            tail.inputs.structural_arguments
        ));
        assert!(std::ptr::eq(direct.arguments, tail.inputs.arguments));
    }

    #[test]
    fn cleanup_ordinals_restart_on_each_successor_edge() {
        let place = semantic_vocabulary::PlaceId::new(3).unwrap();
        let successor = |edge, retire_first| {
            let mut cleanup_actions = Vec::new();
            if retire_first {
                cleanup_actions.push(crate::TerminalAffineCleanupAction::RetireHome(place));
            }
            cleanup_actions.push(crate::TerminalAffineCleanupAction::InvokeOwned(
                crate::OwnedCleanupInvocation {
                    subject: crate::StructuralArgument {
                        place,
                        path: Vec::new().into(),
                        access: crate::StructuralAccess::Owned,
                    },
                    structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
                    cleanup_machine: MachineId::new(u64::MAX).unwrap(),
                    claim_transfers: Vec::new(),
                    requirement_obligations: Vec::new(),
                },
            ));
            crate::SuccessorEdge {
                edge,
                target: BlockId::new(2).unwrap(),
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: cleanup_actions.into(),
            }
        };
        let first = EdgeId::new(1).unwrap();
        let second = EdgeId::new((1u64 << 32) + 1).unwrap();
        let block = Block::plain(
            BlockId::new(1).unwrap(),
            Vec::new(),
            Terminator::Conditional {
                condition: ValueId::new(1).unwrap(),
                when_true: successor(first, true).into(),
                when_false: successor(second, false).into(),
            },
        );
        assert!(block.module_invocations().map(|call| call.site).eq([
            InvocationSite::Cleanup {
                edge: first,
                action_ordinal: 1
            },
            InvocationSite::Cleanup {
                edge: second,
                action_ordinal: 0
            },
        ]));
    }

    #[test]
    fn repeated_boundary_keeps_distinct_operands_and_completions() {
        let boundary = BoundaryMachineId::new(u64::MAX).unwrap();
        let normal_value = ValueId::new(1).unwrap();
        let external_value = ValueId::new(2).unwrap();
        let operation = OperationId::new((1u64 << 32) + 1).unwrap();
        let edge = EdgeId::new(u64::MAX).unwrap();
        let mut block = Block::plain(
            BlockId::new(1).unwrap(),
            Vec::new(),
            Terminator::ExternalCompletion {
                edge,
                boundary,
                kind: ExternalCompletionKind::ProcessExit,
                arguments: vec![external_value].into(),
                structural_arguments: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                frontier_lower_bound: Vec::new().into(),
            },
        );
        block.operations.push(Operation::unsuspended(
            operation,
            OperationResult::Unit,
            OperationKind::BoundaryCall {
                boundary,
                arguments: vec![normal_value].into(),
                structural_arguments: Vec::new().into(),
                completion_receipts: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
            },
        ));
        let occurrences: Vec<_> = block.boundary_invocations().collect();
        assert_eq!(occurrences.len(), 2);
        assert_eq!(occurrences[0].boundary, occurrences[1].boundary);
        assert_eq!(occurrences[0].site, InvocationSite::Operation(operation));
        assert_eq!(occurrences[0].arguments, [normal_value]);
        assert!(matches!(
            occurrences[0].completion,
            BoundaryInvocationCompletion::Normal {
                result: OperationResult::Unit,
                receipts: [],
            }
        ));
        assert_eq!(
            occurrences[1].site,
            InvocationSite::ExternalCompletion(edge)
        );
        assert_eq!(occurrences[1].arguments, [external_value]);
        assert!(matches!(
            occurrences[1].completion,
            BoundaryInvocationCompletion::External(ExternalCompletionKind::ProcessExit)
        ));
    }
}
