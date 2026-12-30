// Support module defining block terminators, successor edges, and their storage/scalar use walkers.

use crate::{
    CrashPredicateTerm, StructuralArgument, StructuralResultClaimBinding,
    TerminalAffineCleanupAction,
};
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, ClaimId, EdgeId, ExternalCompletionKind, MachineId, ObligationId,
    PlaceId, ProofTerm, ScalarTerm, ServiceId, StructuralCaseId, StructuralFieldId, ValueId,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Terminator {
    /// Observe an actual empty value domain. This is neither a return nor
    /// a crash, and transfers no custody. Admission reconstructs emptiness
    /// at the exact live source path, including a final case namespace.
    EliminateEmpty {
        edge: EdgeId,
        source: PlaceId,
        path: Vec<crate::StructuralPathSegment>,
    },
    InvokeNoNormal {
        edge: EdgeId,
        static_reach_binding: Option<u32>,
        required_contract: Option<semantic_vocabulary::ContractId>,
        callee: MachineId,
        arguments: crate::ThinList<ValueId>,
        erased_arguments: crate::ThinList<ScalarTerm>,
        erased_proof_arguments: crate::ThinList<ProofTerm>,
        structural_arguments: crate::ThinList<StructuralArgument>,
        claim_transfers: crate::ThinList<crate::ClaimTransfer>,
        requirement_obligations: crate::ThinList<ObligationId>,
        crash_continuations: crate::ThinList<crate::CrashRouteBucket>,
    },
    ExternalCompletion {
        edge: EdgeId,
        boundary: BoundaryMachineId,
        kind: ExternalCompletionKind,
        arguments: crate::ThinList<ValueId>,
        structural_arguments: crate::ThinList<StructuralArgument>,
        requirement_obligations: crate::ThinList<ObligationId>,
        frontier_lower_bound: crate::ThinList<ClaimId>,
    },
    Jump {
        edge: EdgeId,
        target: BlockId,
        arguments: crate::ThinList<ValueId>,
        erased_arguments: crate::ThinList<ScalarTerm>,
        erased_proof_arguments: crate::ThinList<ProofTerm>,
        structural_arguments: crate::ThinList<StructuralArgument>,
        cleanup_actions: crate::ThinList<TerminalAffineCleanupAction>,
    },
    Conditional {
        condition: ValueId,
        when_true: crate::SlabItem<SuccessorEdge>,
        when_false: crate::SlabItem<SuccessorEdge>,
    },
    StructuralCase {
        source: PlaceId,
        path: Vec<crate::StructuralPathSegment>,
        cases: Vec<StructuralCaseSuccessorEdge>,
    },
    Return {
        edge: EdgeId,
        value: ValueId,
        cleanup_actions: crate::ThinList<TerminalAffineCleanupAction>,
    },
    ReturnUnit {
        edge: EdgeId,
        cleanup_actions: crate::ThinList<TerminalAffineCleanupAction>,
    },
    ReturnStructural {
        edge: EdgeId,
        source: PlaceId,
        returned_claims: Vec<StructuralResultClaimBinding>,
        cleanup_actions: crate::ThinList<TerminalAffineCleanupAction>,
    },
    Crash {
        edge: EdgeId,
        cause: CrashCause,
        site_guard: Vec<CrashPredicateTerm>,
        frontier_lower_bound: Vec<ClaimId>,
    },
    /// Privileged x86-64 non-local trap/privilege-transition block exit (`iretq`
    /// or `sysret`/`sysretq`) with no fall-through. Requires `MachineControl`
    /// and `InterruptControl` authority and carries its checked architectural
    /// operands (`[rip, cs, rflags, rsp, ss]` for `InterruptReturn*`;
    /// `[rip, rflags]` for `SystemReturn`; `[rip, rflags, user_rsp]` for
    /// `SystemReturnFullContext`), plus an optional borrowed `[u64; 15]`
    /// register block (`restored_registers`) for `*FullContext` exits.
    PrivilegeExit {
        edge: EdgeId,
        machine_control: ServiceId,
        interrupt_control: ServiceId,
        kind: language_core::inline_assembly::AsmPrivilegeExitKind,
        operands: Vec<ValueId>,
        restored_registers: Option<StructuralArgument>,
    },
}

pub use semantic_vocabulary::CrashCause;

impl Terminator {
    pub fn storage_uses(&self) -> Vec<crate::OperationProjection<'_>> {
        self.storage_uses_with_arguments(|_| true)
    }

    /// Storage read or forwarded by the terminator itself, excluding scheduled
    /// edge cleanup so liveness analyses cannot keep a dying root alive through
    /// its own disposal actions.
    pub fn execution_storage_uses(&self) -> Vec<crate::OperationProjection<'_>> {
        self.execution_storage_uses_with_arguments(|_| true)
    }

    /// Storage read or forwarded by the terminator itself, filtering branch and
    /// call arguments through `include` and excluding scheduled edge cleanup.
    pub fn execution_storage_uses_with_arguments(
        &self,
        include: impl Fn(&StructuralArgument) -> bool,
    ) -> Vec<crate::OperationProjection<'_>> {
        let mut projections = Vec::new();
        self.visit_execution_storage_uses_with_arguments(include, |projection| {
            projections.push(projection)
        });
        projections
    }

    /// Visit inspected storage and included arguments in execution order, without cleanup.
    pub fn visit_execution_storage_uses_with_arguments<'a>(
        &'a self,
        include: impl Fn(&StructuralArgument) -> bool,
        mut push: impl FnMut(crate::OperationProjection<'a>),
    ) {
        fn argument(argument: &StructuralArgument) -> crate::OperationProjection<'_> {
            crate::OperationProjection {
                field: None,
                root: argument.place,
                path: &argument.path,
            }
        }
        match self {
            Self::Jump { .. } | Self::Conditional { .. } => {}
            Self::InvokeNoNormal {
                structural_arguments,
                ..
            }
            | Self::ExternalCompletion {
                structural_arguments,
                ..
            } => {
                structural_arguments
                    .iter()
                    .filter(|arg| include(arg))
                    .map(argument)
                    .for_each(&mut push);
            }
            Self::StructuralCase { source, path, .. }
            | Self::EliminateEmpty { source, path, .. } => {
                push(crate::OperationProjection {
                    field: None,
                    root: *source,
                    path,
                });
            }
            Self::ReturnStructural { source, .. } => {
                push(crate::OperationProjection {
                    field: None,
                    root: *source,
                    path: &[],
                });
            }
            Self::PrivilegeExit {
                restored_registers: Some(arg),
                ..
            } => {
                if include(arg) {
                    push(argument(arg));
                }
            }
            Self::Return { .. }
            | Self::ReturnUnit { .. }
            | Self::Crash { .. }
            | Self::PrivilegeExit {
                restored_registers: None,
                ..
            } => {}
        }
        for edge in self.successors() {
            edge.structural_arguments
                .iter()
                .filter(|arg| include(arg))
                .map(argument)
                .for_each(&mut push);
        }
    }

    /// Branch and tail-call arguments may transport a pointer without
    /// materializing its referent. Cleanup and inspected values still count.
    pub fn storage_uses_with_arguments(
        &self,
        include: impl Fn(&StructuralArgument) -> bool,
    ) -> Vec<crate::OperationProjection<'_>> {
        let mut projections = Vec::new();
        self.visit_storage_uses_with_arguments(include, |projection| projections.push(projection));
        projections
    }

    /// Visit execution uses first, then every cleanup roster in edge order.
    pub fn visit_storage_uses_with_arguments<'a>(
        &'a self,
        include: impl Fn(&StructuralArgument) -> bool,
        mut push: impl FnMut(crate::OperationProjection<'a>),
    ) {
        self.visit_execution_storage_uses_with_arguments(include, &mut push);
        for (_, actions) in self.cleanup_rosters() {
            for action in actions {
                push(crate::OperationProjection {
                    field: None,
                    root: action.place(),
                    path: action.path(),
                });
            }
        }
    }

    pub fn map_structural_uses(&mut self, map: &mut impl FnMut(PlaceId) -> PlaceId) {
        match self {
            Self::Jump {
                structural_arguments,
                ..
            }
            | Self::InvokeNoNormal {
                structural_arguments,
                ..
            }
            | Self::ExternalCompletion {
                structural_arguments,
                ..
            } => {
                for argument in structural_arguments {
                    argument.place = map(argument.place);
                }
            }
            Self::Conditional {
                when_true,
                when_false,
                ..
            } => {
                for edge in [when_true, when_false] {
                    for argument in &mut edge.structural_arguments {
                        argument.place = map(argument.place);
                    }
                }
            }
            Self::StructuralCase { source, cases, .. } => {
                *source = map(*source);
                for case in cases {
                    for argument in &mut case.structural_arguments {
                        argument.place = map(argument.place);
                    }
                }
            }
            Self::ReturnStructural { source, .. } | Self::EliminateEmpty { source, .. } => {
                *source = map(*source);
            }
            Self::PrivilegeExit {
                restored_registers: Some(argument),
                ..
            } => {
                argument.place = map(argument.place);
            }
            Self::Return { .. }
            | Self::ReturnUnit { .. }
            | Self::Crash { .. }
            | Self::PrivilegeExit {
                restored_registers: None,
                ..
            } => {}
        }
    }

    pub fn cleanup_rosters(
        &self,
    ) -> impl Iterator<Item = (EdgeId, &[TerminalAffineCleanupAction])> {
        let (first, second, cases): (_, _, &[StructuralCaseSuccessorEdge]) = match self {
            Self::Jump {
                edge,
                cleanup_actions,
                ..
            }
            | Self::Return {
                edge,
                cleanup_actions,
                ..
            }
            | Self::ReturnUnit {
                edge,
                cleanup_actions,
            }
            | Self::ReturnStructural {
                edge,
                cleanup_actions,
                ..
            } => (Some((*edge, cleanup_actions.as_slice())), None, &[]),
            Self::Conditional {
                when_true,
                when_false,
                ..
            } => (
                Some((when_true.edge, when_true.cleanup_actions.as_slice())),
                Some((when_false.edge, when_false.cleanup_actions.as_slice())),
                &[],
            ),
            Self::StructuralCase { cases, .. } => (None, None, cases),
            Self::Crash { .. }
            | Self::PrivilegeExit { .. }
            | Self::EliminateEmpty { .. }
            | Self::ExternalCompletion { .. }
            | Self::InvokeNoNormal { .. } => (None, None, &[]),
        };
        first.into_iter().chain(second).chain(
            cases
                .iter()
                .map(|case| (case.edge, case.cleanup_actions.as_slice())),
        )
    }

    pub fn cleanup_rosters_mut(
        &mut self,
    ) -> impl Iterator<Item = (EdgeId, &mut crate::ThinList<TerminalAffineCleanupAction>)> {
        let (first, second, cases): (_, _, &mut [StructuralCaseSuccessorEdge]) = match self {
            Self::Jump {
                edge,
                cleanup_actions,
                ..
            }
            | Self::Return {
                edge,
                cleanup_actions,
                ..
            }
            | Self::ReturnUnit {
                edge,
                cleanup_actions,
            }
            | Self::ReturnStructural {
                edge,
                cleanup_actions,
                ..
            } => (Some((*edge, cleanup_actions)), None, &mut []),
            Self::Conditional {
                when_true,
                when_false,
                ..
            } => (
                Some((when_true.edge, &mut when_true.cleanup_actions)),
                Some((when_false.edge, &mut when_false.cleanup_actions)),
                &mut [],
            ),
            Self::StructuralCase { cases, .. } => (None, None, cases),
            Self::Crash { .. }
            | Self::PrivilegeExit { .. }
            | Self::EliminateEmpty { .. }
            | Self::ExternalCompletion { .. }
            | Self::InvokeNoNormal { .. } => (None, None, &mut []),
        };
        first.into_iter().chain(second).chain(
            cases
                .iter_mut()
                .map(|case| (case.edge, &mut case.cleanup_actions)),
        )
    }

    // Panics on branching terminators (`Conditional`, `StructuralCase`); use
    // `edges()` when the caller has not already ruled out multi-edge forms.
    pub const fn edge(&self) -> EdgeId {
        match self {
            Self::InvokeNoNormal { edge, .. }
            | Self::EliminateEmpty { edge, .. }
            | Self::Jump { edge, .. }
            | Self::Return { edge, .. }
            | Self::ReturnUnit { edge, .. }
            | Self::ReturnStructural { edge, .. }
            | Self::Crash { edge, .. }
            | Self::PrivilegeExit { edge, .. }
            | Self::ExternalCompletion { edge, .. } => *edge,
            Self::Conditional { .. } | Self::StructuralCase { .. } => {
                panic!("a branching terminator has multiple successor edges")
            }
        }
    }

    pub fn edges(&self) -> impl Iterator<Item = EdgeId> + '_ {
        let (first, second, cases): (
            Option<EdgeId>,
            Option<EdgeId>,
            &[StructuralCaseSuccessorEdge],
        ) = match self {
            Self::InvokeNoNormal { edge, .. }
            | Self::EliminateEmpty { edge, .. }
            | Self::Jump { edge, .. }
            | Self::Return { edge, .. }
            | Self::ReturnUnit { edge, .. }
            | Self::ReturnStructural { edge, .. }
            | Self::Crash { edge, .. }
            | Self::PrivilegeExit { edge, .. }
            | Self::ExternalCompletion { edge, .. } => (Some(*edge), None, &[]),
            Self::Conditional {
                when_true,
                when_false,
                ..
            } => (Some(when_true.edge), Some(when_false.edge), &[]),
            Self::StructuralCase { cases, .. } => (None, None, cases.as_slice()),
        };
        first
            .into_iter()
            .chain(second)
            .chain(cases.iter().map(|case| case.edge))
    }

    pub fn visit_scalar_uses(&self, visit: &mut impl FnMut(ValueId)) {
        match self {
            Self::Jump { arguments, .. }
            | Self::ExternalCompletion { arguments, .. }
            | Self::InvokeNoNormal { arguments, .. } => {
                for argument in arguments {
                    visit(*argument);
                }
            }
            Self::PrivilegeExit {
                operands,
                restored_registers,
                ..
            } => {
                for argument in operands {
                    visit(*argument);
                }
                if let Some(argument) = restored_registers {
                    for segment in &argument.path {
                        if let crate::StructuralPathSegment::RuntimeIndex { index, .. } = segment {
                            visit(*index);
                        }
                    }
                }
            }
            Self::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                visit(*condition);
                for edge in [when_true, when_false] {
                    for argument in &edge.arguments {
                        visit(*argument);
                    }
                }
            }
            Self::Return { value, .. } => {
                visit(*value);
            }
            Self::StructuralCase { path, .. } | Self::EliminateEmpty { path, .. } => {
                for segment in path {
                    if let crate::StructuralPathSegment::RuntimeIndex { index, .. } = segment {
                        visit(*index);
                    }
                }
            }
            Self::ReturnUnit { .. } | Self::ReturnStructural { .. } | Self::Crash { .. } => {}
        }
    }

    pub fn map_scalar_uses(&mut self, map: &mut impl FnMut(ValueId) -> ValueId) {
        match self {
            Self::Jump { arguments, .. }
            | Self::ExternalCompletion { arguments, .. }
            | Self::InvokeNoNormal { arguments, .. } => {
                for argument in arguments {
                    *argument = map(*argument);
                }
            }
            Self::PrivilegeExit {
                operands,
                restored_registers,
                ..
            } => {
                for argument in operands {
                    *argument = map(*argument);
                }
                if let Some(argument) = restored_registers {
                    for segment in &mut argument.path {
                        if let crate::StructuralPathSegment::RuntimeIndex { index, .. } = segment {
                            *index = map(*index);
                        }
                    }
                }
            }
            Self::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                *condition = map(*condition);
                for edge in [when_true, when_false] {
                    for argument in &mut edge.arguments {
                        *argument = map(*argument);
                    }
                }
            }
            Self::Return { value, .. } => {
                *value = map(*value);
            }
            Self::StructuralCase { path, .. } | Self::EliminateEmpty { path, .. } => {
                for segment in path {
                    if let crate::StructuralPathSegment::RuntimeIndex { index, .. } = segment {
                        *index = map(*index);
                    }
                }
            }
            Self::ReturnUnit { .. } | Self::ReturnStructural { .. } | Self::Crash { .. } => {}
        }
    }
    /// Every successor edge in edge order. Jump and conditional edges bind
    /// their own operands; a dispatch edge binds from the selected payload.
    fn successors(&self) -> impl Iterator<Item = Successor<'_>> {
        let (jump, branches, cases) = match self {
            Self::Jump {
                edge,
                target,
                arguments,
                structural_arguments,
                ..
            } => {
                let jump = Successor {
                    edge: *edge,
                    target: *target,
                    arguments,
                    structural_arguments,
                    dispatch: false,
                };
                (Some(jump), None, &[][..])
            }
            Self::Conditional {
                when_true,
                when_false,
                ..
            } => (None, Some([&**when_true, &**when_false]), &[][..]),
            Self::StructuralCase { cases, .. } => (None, None, cases.as_slice()),
            Self::EliminateEmpty { .. }
            | Self::Return { .. }
            | Self::ReturnUnit { .. }
            | Self::ReturnStructural { .. }
            | Self::Crash { .. }
            | Self::PrivilegeExit { .. }
            | Self::ExternalCompletion { .. }
            | Self::InvokeNoNormal { .. } => (None, None, &[][..]),
        };
        let branches = branches.into_iter().flatten().map(|branch| Successor {
            edge: branch.edge,
            target: branch.target,
            arguments: &branch.arguments,
            structural_arguments: &branch.structural_arguments,
            dispatch: false,
        });
        let cases = cases.iter().map(|case| Successor {
            edge: case.edge,
            target: case.target,
            arguments: &[],
            structural_arguments: &case.structural_arguments,
            dispatch: true,
        });
        jump.into_iter().chain(branches).chain(cases)
    }

    /// Runtime inputs in edge order. Case edges carry only structural arguments.
    pub fn successor_arguments(
        &self,
    ) -> impl Iterator<Item = (BlockId, &[ValueId], &[StructuralArgument])> {
        self.successors()
            .map(|edge| (edge.target, edge.arguments, edge.structural_arguments))
    }

    /// Scalar actuals supplied by each edge to this successor, in parameter order.
    pub fn scalar_arguments_to(&self, block: BlockId) -> impl Iterator<Item = &[ValueId]> {
        self.successors()
            .filter(move |edge| edge.target == block)
            .map(|edge| edge.arguments)
    }

    /// Record operands are transferred on the selected edge, including a case arm.
    pub fn successor_storage_transfers(
        &self,
    ) -> impl Iterator<Item = (EdgeId, &[StructuralArgument])> {
        self.successors()
            .map(|successor| (successor.edge, successor.structural_arguments))
    }

    /// Successor edges paired with their target block and transferred structural
    /// arguments, in edge order, without intermediate allocation.
    pub fn successor_edge_transfers(
        &self,
    ) -> impl Iterator<Item = (EdgeId, BlockId, &[StructuralArgument])> {
        self.successors().map(|successor| {
            (
                successor.edge,
                successor.target,
                successor.structural_arguments,
            )
        })
    }

    pub fn successor_block_arguments(&self) -> Vec<&[StructuralArgument]> {
        self.successor_storage_transfers()
            .map(|(_, arguments)| arguments)
            .collect()
    }

    /// Jump and conditional edges that bind scalar or structural values at
    /// their destination. Dispatch edges bind from the selected payload.
    pub fn successors_with_runtime_arguments(&self) -> impl Iterator<Item = (EdgeId, BlockId)> {
        self.successors()
            .filter(|successor| {
                !successor.dispatch
                    && (!successor.arguments.is_empty()
                        || !successor.structural_arguments.is_empty())
            })
            .map(|successor| (successor.edge, successor.target))
    }

    pub fn successor_edge_iter(&self) -> impl Iterator<Item = (EdgeId, BlockId)> + '_ {
        self.successors()
            .map(|successor| (successor.edge, successor.target))
    }

    pub fn has_successor_edge(&self, edge: EdgeId, target: BlockId) -> bool {
        self.successor_edge_iter()
            .any(|(candidate_edge, candidate_target)| {
                candidate_edge == edge && candidate_target == target
            })
    }

    pub fn successor_edges(&self) -> Vec<(EdgeId, BlockId)> {
        self.successor_edge_iter().collect()
    }

    pub fn successor_target_iter(&self) -> impl Iterator<Item = BlockId> + '_ {
        self.successors().map(|successor| successor.target)
    }

    pub fn successor_targets(&self) -> Vec<BlockId> {
        self.successor_target_iter().collect()
    }
}

struct Successor<'a> {
    edge: EdgeId,
    target: BlockId,
    arguments: &'a [ValueId],
    structural_arguments: &'a [StructuralArgument],
    dispatch: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuccessorEdge {
    pub edge: EdgeId,
    pub target: BlockId,
    pub arguments: crate::ThinList<ValueId>, // Runtime scalar actuals matching `target.parameters` positionally.
    pub erased_arguments: crate::ThinList<ScalarTerm>, // Proof-only scalar actuals matching `target.erased_scalar_formals`.
    pub erased_proof_arguments: crate::ThinList<ProofTerm>, // Proof-only witnesses matching `target.erased_proof_formals`.
    pub structural_arguments: crate::ThinList<StructuralArgument>, // Structural actuals transferred to `target.structural_parameters`.
    pub cleanup_actions: crate::ThinList<TerminalAffineCleanupAction>, // Affine disposals executed on this edge before entering `target`.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructuralCaseSuccessorEdge {
    pub edge: EdgeId,
    pub target: BlockId,
    pub case: StructuralCaseId, // Variant matched by this arm.
    pub payload_fields: Vec<StructuralFieldId>, // Fields extracted from the matched case payload into `target`.
    pub structural_arguments: Vec<StructuralArgument>, // Additional structural arguments forwarded alongside the case payload.
    pub cleanup_actions: crate::ThinList<TerminalAffineCleanupAction>, // Affine disposals executed on this arm before entering `target`.
}

#[macro_export]
macro_rules! terminator_return_pair_pattern {
    ($($fields:tt)*) => {
        $crate::Terminator::Return { $($fields)* }
            | $crate::Terminator::ReturnUnit { $($fields)* }
    };
}

#[macro_export]
macro_rules! return_or_return_structural_pattern {
    ($($fields:tt)*) => {
        $crate::Terminator::Return { $($fields)* }
            | $crate::Terminator::ReturnStructural { $($fields)* }
    };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::StructuralAccess;

    fn check_visitors(terminator: &Terminator) {
        for accept in [false, true] {
            let include = |_: &StructuralArgument| accept;
            let mut execution = Vec::new();
            terminator.visit_execution_storage_uses_with_arguments(include, |projection| {
                execution.push(projection)
            });
            assert_eq!(
                execution,
                terminator.execution_storage_uses_with_arguments(include)
            );
            let mut all = Vec::new();
            terminator
                .visit_storage_uses_with_arguments(include, |projection| all.push(projection));
            assert_eq!(all, terminator.storage_uses_with_arguments(include));
            assert!(all.starts_with(&execution));
            assert_eq!(
                all.len() - execution.len(),
                terminator
                    .cleanup_rosters()
                    .map(|(_, actions)| actions.len())
                    .sum::<usize>()
            );
        }
    }

    #[test]
    fn storage_visitors_preserve_execution_and_cleanup_order() {
        let edge = EdgeId::new(1).unwrap();
        let source = PlaceId::new(1).unwrap();
        let argument =
            || StructuralArgument::whole(PlaceId::new(2).unwrap(), StructuralAccess::Owned);
        let cleanup = || vec![TerminalAffineCleanupAction::DiscardRoot(source)].into();
        for terminator in [
            Terminator::Jump {
                edge,
                target: BlockId::new(1).unwrap(),
                arguments: Default::default(),
                erased_arguments: Default::default(),
                erased_proof_arguments: Default::default(),
                structural_arguments: vec![argument()].into(),
                cleanup_actions: cleanup(),
            },
            Terminator::InvokeNoNormal {
                edge,
                static_reach_binding: None,
                required_contract: None,
                callee: MachineId::new(1).unwrap(),
                arguments: Default::default(),
                erased_arguments: Default::default(),
                erased_proof_arguments: Default::default(),
                structural_arguments: vec![argument()].into(),
                claim_transfers: Default::default(),
                requirement_obligations: Default::default(),
                crash_continuations: Default::default(),
            },
            Terminator::ExternalCompletion {
                edge,
                boundary: BoundaryMachineId::new(1).unwrap(),
                kind: ExternalCompletionKind::ProcessExit,
                arguments: Default::default(),
                structural_arguments: vec![argument()].into(),
                requirement_obligations: Default::default(),
                frontier_lower_bound: Default::default(),
            },
            Terminator::Return {
                edge,
                value: ValueId::new(1).unwrap(),
                cleanup_actions: cleanup(),
            },
            Terminator::ReturnUnit {
                edge,
                cleanup_actions: cleanup(),
            },
            Terminator::ReturnStructural {
                edge,
                source,
                returned_claims: Vec::new(),
                cleanup_actions: cleanup(),
            },
            Terminator::EliminateEmpty {
                edge,
                source,
                path: vec![crate::StructuralPathSegment::Referent],
            },
            Terminator::Crash {
                edge,
                cause: CrashCause::Trap,
                site_guard: Vec::new(),
                frontier_lower_bound: Vec::new(),
            },
            Terminator::PrivilegeExit {
                edge,
                machine_control: ServiceId::new(1).unwrap(),
                interrupt_control: ServiceId::new(2).unwrap(),
                kind: language_core::inline_assembly::AsmPrivilegeExitKind::SystemReturnFullContext,
                operands: Vec::new(),
                restored_registers: Some(argument()),
            },
        ] {
            check_visitors(&terminator);
        }
    }

    #[test]
    fn execution_storage_uses_includes_case_arm_arguments_and_excludes_cleanup() {
        let place = |raw| PlaceId::new(raw).unwrap();
        let edge = |raw| EdgeId::new(raw).unwrap();
        let block = |raw| BlockId::new(raw).unwrap();
        let case = |raw| StructuralCaseId::new(raw).unwrap();

        let terminator = Terminator::StructuralCase {
            source: place(1),
            path: Vec::new(),
            cases: vec![
                StructuralCaseSuccessorEdge {
                    edge: edge(1),
                    target: block(2),
                    case: case(1),
                    payload_fields: Vec::new(),
                    structural_arguments: vec![StructuralArgument::whole(
                        place(2),
                        StructuralAccess::Owned,
                    )],
                    cleanup_actions: vec![TerminalAffineCleanupAction::DiscardRoot(place(3))]
                        .into(),
                },
                StructuralCaseSuccessorEdge {
                    edge: edge(2),
                    target: block(3),
                    case: case(2),
                    payload_fields: Vec::new(),
                    structural_arguments: Vec::new(),
                    cleanup_actions: vec![TerminalAffineCleanupAction::RetireHome(place(4))].into(),
                },
            ],
        };

        check_visitors(&terminator);
        let execution_roots: Vec<PlaceId> = terminator
            .execution_storage_uses()
            .into_iter()
            .map(|projection| projection.root)
            .collect();
        assert_eq!(execution_roots, vec![place(1), place(2)]);

        let all_roots: Vec<PlaceId> = terminator
            .storage_uses()
            .into_iter()
            .map(|projection| projection.root)
            .collect();
        assert_eq!(all_roots, vec![place(1), place(2), place(3), place(4)]);
        assert!(terminator.has_successor_edge(edge(1), block(2)));
        assert!(terminator.has_successor_edge(edge(2), block(3)));
        assert!(!terminator.has_successor_edge(edge(1), block(3)));
        assert_eq!(
            terminator.successor_edge_iter().collect::<Vec<_>>(),
            terminator.successor_edges()
        );
        let expected_transfers: Vec<_> = terminator
            .successor_edges()
            .into_iter()
            .zip(terminator.successor_block_arguments())
            .map(|((edge_id, target_block), arguments)| (edge_id, target_block, arguments))
            .collect();
        assert_eq!(
            terminator.successor_edge_transfers().collect::<Vec<_>>(),
            expected_transfers
        );
        assert_eq!(
            terminator.successor_target_iter().collect::<Vec<_>>(),
            terminator.successor_targets()
        );

        let value = |raw| ValueId::new(raw).unwrap();
        let conditional = Terminator::Conditional {
            condition: value(1),
            when_true: SuccessorEdge {
                edge: edge(10),
                target: block(2),
                arguments: vec![value(2), value(3)].into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: vec![StructuralArgument::whole(
                    place(3),
                    StructuralAccess::Owned,
                )]
                .into(),
                cleanup_actions: vec![TerminalAffineCleanupAction::RetireHome(place(4))].into(),
            }
            .into(),
            when_false: SuccessorEdge {
                edge: edge(11),
                target: block(3),
                arguments: vec![value(4)].into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: Vec::new().into(),
            }
            .into(),
        };
        check_visitors(&conditional);
        let mut visited_values = Vec::new();
        conditional.visit_scalar_uses(&mut |scalar_value| visited_values.push(scalar_value));
        let mut mapped_values = Vec::new();
        let mut cloned = conditional.clone();
        cloned.map_scalar_uses(&mut |scalar_value| {
            mapped_values.push(scalar_value);
            scalar_value
        });
        assert_eq!(visited_values, mapped_values);
        assert_eq!(visited_values, vec![value(1), value(2), value(3), value(4)]);
    }
}
