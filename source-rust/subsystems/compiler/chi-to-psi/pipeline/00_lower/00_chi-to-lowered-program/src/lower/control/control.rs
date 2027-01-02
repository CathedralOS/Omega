// Lowers control flow for a single machine: basic-block lifecycle, edges and
// terminators, statements, transition arms, value/tail matches, short-circuit
// chains, domain-predicate establishments, crashes, and returns.
//
// Each open block tracks `self.current` and `self.point`; calling `terminate`
// re-anchors any runtime-index bounds obligations on the terminator's storage
// paths to the block's end point, seals the block, and clears `current`/`point`.
// Normal returns emit `Return` / `ReturnStructural` / `ReturnUnit` and mint one
// `NormalGuarantee` per `ensures` clause, while uninhabited record returns emit
// `Destination::NoNormal` without normal-return guarantees. Tail-recursive calls
// into the active call component lower through `arrive` as jumps to the target
// loop head rather than call operations.
//
// Submodules handle two specialized control forms:
// - `conditions` emits short-circuit `&&`/`||` guard chains on separate edges so
//   each selected arm inherits the exact operands evaluated on its path.
// - `assembly_graph` lowers checked `asm machine` CFGs into ordinary blocks,
//   block parameters (via must-initialization dataflow), and `ScalarBlockInvariant`
//   entry/exit checks.

// Scope boundary: `control` builds CFG structure and records branch/path facts
// (`self.path` and `self.sources.branches`) for diagnostics and crash guards; it
// never evaluates scalar arithmetic (`operations`), call invocations (`calls`),
// or storage projections (`places`), delegating those back to sibling modules.

mod assembly_graph;
mod conditions;

use semantic_vocabulary::{
    BlockId, CrashCause, EdgeId, MachineId, ObligationId, PlaceId, Proposition, ScalarTerm,
    ScalarType, ValueId,
};
use terminal_check_tables::edges::{Destination, Disposition, EdgeRow};
use terminal_check_tables::obligations::{CrashSite, ObligationKind};
use terminal_check_tables::values::ValueOrigin;
use terminal_check_tables::{
    Checked, Construct, ExactPlaceId, ProgramPoint, Refusal, RefusalReason,
};
use terminal_psi::{
    CrashPredicateTerm, StructuralAccess, StructuralArgument, StructuralParameterDeclaration,
    Terminator,
};

use super::join_reads::{BeforeArms, JoinReads};
use super::places::Bound;
use super::{Draft, Evaluation, Lowering, Reached, Value, declaration, successor};
use crate::body::{
    ArmGuard, CaseSelector, Expression, ExpressionKind, Selector, Statement, Strict, Target,
    ValueType,
};
use crate::canonical;
use crate::{SourceOrigin, Unpositioned, Unserved, refuse};

impl Lowering<'_> {
    pub(super) fn block(&mut self, source: SourceOrigin) -> BlockId {
        let block = self.blocks.push(Draft::default());
        self.sources.blocks.push(source.into());
        self.inherit_ranking(block);
        block
    }

    pub(super) fn enter(&mut self, block: BlockId) {
        self.current = Some(block);
        self.point = Some(ProgramPoint::BlockEntry(block));
        self.enter_ranking(block);
    }

    pub(super) fn open(&self) -> bool {
        self.current.is_some()
    }

    pub(super) fn current(&self) -> Checked<BlockId> {
        self.current
            .ok_or_else(|| self.internal("no open block to emit into"))
    }

    pub(super) fn here(&self) -> Checked<ProgramPoint> {
        self.point
            .ok_or_else(|| self.internal("no program point in a terminated block"))
    }

    pub(super) fn draft(&mut self) -> Checked<&mut Draft> {
        let block = self.current()?;
        let id = self.id;
        self.blocks.get_mut(block).ok_or(Refusal {
            reason: RefusalReason::ForeignIdentity,
            site: terminal_check_tables::RefusalSite::Machine(id, Construct::Block(block)),
            source_span: None,
            detail: Box::from("block is past the end of this machine"),
            obligation: None,
        })
    }

    pub(super) fn edge(
        &mut self,
        destination: Destination,
        source: SourceOrigin,
    ) -> Checked<EdgeId> {
        let block = self.current()?;
        let edge = self.tables.edges.push(EdgeRow {
            source: block,
            destination,
            dispositions: Default::default(),
        });
        self.sources.edges.push(source.into());
        Ok(edge)
    }

    pub(super) fn terminate(&mut self, terminator: Terminator) -> Checked<()> {
        // A terminator owns any runtime index in its storage paths, so each
        // bounds check sits at the block's end after the last operation. Tail
        // jumps build argument paths before emitting ranking checks, so we
        // re-anchor those bounds checks here when the block closes.
        let point = self.here()?;
        let mut result = Ok(());
        terminator.visit_storage_uses_with_arguments(
            |_| true,
            |projection| {
                for segment in projection.path {
                    if result.is_err() {
                        return;
                    }
                    if let terminal_psi::StructuralPathSegment::RuntimeIndex {
                        obligation, ..
                    } = segment
                    {
                        result = self.reanchor_runtime_index_obligation(*obligation, point);
                    }
                }
            },
        );
        result?;
        let draft = self.draft()?;
        if draft.terminator.is_some() {
            return Err(self.internal("block terminated twice"));
        }
        draft.terminator = Some(terminator);
        self.current = None;
        self.point = None;
        Ok(())
    }

    fn branch(
        &mut self,
        condition: ValueId,
        when_true: (BlockId, Vec<ValueId>),
        when_false: (BlockId, Vec<ValueId>),
        source: SourceOrigin,
    ) -> Checked<()> {
        let true_edge = self.edge(Destination::Block(when_true.0), source)?;
        let false_edge = self.edge(Destination::Block(when_false.0), source)?;
        self.terminate(Terminator::Conditional {
            condition,
            when_true: successor(true_edge, when_true.0, when_true.1).into(),
            when_false: successor(false_edge, when_false.0, when_false.1).into(),
        })
    }

    pub(super) fn jump(
        &mut self,
        target: BlockId,
        arguments: Vec<ValueId>,
        source: SourceOrigin,
    ) -> Checked<()> {
        self.jump_with_structural(target, arguments, Vec::new(), source)
    }

    pub(super) fn jump_with_structural(
        &mut self,
        target: BlockId,
        arguments: Vec<ValueId>,
        structural_arguments: Vec<StructuralArgument>,
        source: SourceOrigin,
    ) -> Checked<()> {
        let edge = self.edge(Destination::Block(target), source)?;
        self.terminate(Terminator::Jump {
            edge,
            target,
            arguments: arguments.into(),
            erased_arguments: terminal_psi::ThinList::new(),
            erased_proof_arguments: terminal_psi::ThinList::new(),
            structural_arguments: structural_arguments.into(),
            cleanup_actions: terminal_psi::ThinList::new(),
        })
    }

    /// Jumps to a loop head with the same scalar and storage arguments a call
    /// passes. Capture staged values before retiring old homes; every arrival
    /// proves the header invariant under parameter-to-argument substitution
    /// before destination assumptions take effect (`control_flow.md`).
    pub(super) fn arrive(
        &mut self,
        member: MachineId,
        arguments: Vec<ValueId>,
        erased_arguments: Vec<semantic_vocabulary::ScalarTerm>,
        structural_arguments: Vec<StructuralArgument>,
        cleanup_actions: Vec<terminal_psi::TerminalAffineCleanupAction>,
        source: SourceOrigin,
        acknowledgement: Option<terminal_psi::CallAcknowledgement>,
        forwarded_binders: &[(u32, u32)],
    ) -> Checked<()> {
        let Some(head) = self.heads.iter().find(|head| head.member == member) else {
            return Err(self.internal("an arrival at a machine outside the call component"));
        };
        let target = head.block;
        if head.parameters.len() != arguments.len()
            || head.erased_parameters.len() != erased_arguments.len()
            || head.structural_parameters.len() != structural_arguments.len()
        {
            return Err(self.internal("an arrival does not match the head's parameters"));
        }
        self.successor_ranking(
            member,
            &arguments,
            &structural_arguments,
            acknowledgement.is_some(),
            source,
        )?;
        let edge = self.edge(Destination::Block(target), source)?;
        if let Some(acknowledgement) = acknowledgement {
            self.call_formations.push(terminal_psi::CallFormation {
                site: terminal_psi::CallSite::Edge(edge),
                acknowledgement,
                tail_callee: Some(member),
            });
            let _ = forwarded_binders;
        }
        self.terminate(Terminator::Jump {
            edge,
            target,
            arguments: arguments.into(),
            erased_arguments: erased_arguments.into(),
            erased_proof_arguments: terminal_psi::ThinList::new(),
            structural_arguments: structural_arguments.into(),
            cleanup_actions: cleanup_actions.into(),
        })?;
        {}
        // `Lowering::arrivals` creates this edge's `ArrivalInvariant` and adds
        // it to the head's invariant row.
        Ok(())
    }

    /// Returns the callee and arguments if a tail call targets a machine in
    /// this call component (making it a loop jump).
    fn loops<'e>(
        &self,
        expression: &'e Expression,
    ) -> Option<(MachineId, &'e [Expression], &'e [(u32, u32)])> {
        match &expression.kind {
            ExpressionKind::Call {
                callee: crate::body::CallTarget::Machine(callee),
                forwarded_binders,
                arguments,
                ..
            } if self.heads.iter().any(|head| head.member == *callee) => {
                Some((*callee, arguments, forwarded_binders))
            }
            _ => None,
        }
    }

    /// Emits one `NormalGuarantee` check per `ensures` clause on a normal exit.
    fn guarantee(&mut self, exit: EdgeId, source: SourceOrigin) -> Checked<()> {
        for position in 0..self.published.len() {
            let published = self.published[position];
            let clause = self.position(position)?;
            self.obligation(
                ObligationKind::NormalGuarantee {
                    exit,
                    clause,
                    published,
                },
                ProgramPoint::Edge(exit),
                source,
            );
        }
        Ok(())
    }

    /// Retires temporary roots from enclosing computed matches after a return
    /// or tail jump captures its result or arguments.
    fn selected_temporary_cleanup(&self) -> Vec<terminal_psi::TerminalAffineCleanupAction> {
        let mut homes = Vec::new();
        for home in self
            .selected
            .iter()
            .rev()
            .filter_map(|chosen| chosen.temporary())
        {
            if !homes.contains(&home) {
                homes.push(home);
            }
        }
        homes
            .into_iter()
            .map(terminal_psi::TerminalAffineCleanupAction::RetireHome)
            .collect()
    }

    fn return_value(&mut self, value: ValueId, source: SourceOrigin) -> Checked<()> {
        let edge = self.edge(Destination::Return, source)?;
        self.terminate(Terminator::Return {
            edge,
            value,
            cleanup_actions: (self.selected_temporary_cleanup()).into(),
        })?;
        self.guarantee(edge, source)
    }

    /// Returns a record result by naming the root that holds it, separate from
    /// the scalar return lane (`wiki/spec/terminal-psi/calls_and_outcomes.md`).
    pub(super) fn return_record(
        &mut self,
        source_root: PlaceId,
        source: SourceOrigin,
    ) -> Checked<()> {
        let no_normal_value = self.empty_owned_value(source_root);
        // Keep the real structural root. An uninhabited owned value produces
        // no normal return, so this edge needs no return guarantee or value;
        // the checker derives that from the root.
        let edge = self.edge(
            if no_normal_value {
                Destination::NoNormal
            } else {
                Destination::Return
            },
            source,
        )?;
        self.terminate(Terminator::ReturnStructural {
            edge,
            source: source_root,
            returned_claims: Vec::new(),
            cleanup_actions: (self.selected_temporary_cleanup()).into(),
        })?;
        if no_normal_value {
            Ok(())
        } else {
            self.guarantee(edge, source)
        }
    }

    pub(super) fn return_unit(&mut self, source: SourceOrigin) -> Checked<()> {
        if self.signature.result.is_some() {
            return Err(crate::reject(
                self.id,
                source,
                "value machine cannot return unit",
            ));
        }
        let edge = self.edge(Destination::Return, source)?;
        self.terminate(Terminator::ReturnUnit {
            edge,
            cleanup_actions: (self.selected_temporary_cleanup()).into(),
        })?;
        self.guarantee(edge, source)
    }

    fn type_contains_reference(&self, value_type: Option<ValueType>) -> bool {
        let Some(ValueType::Record(record, _, _)) = value_type else {
            return false;
        };
        terminal_psi::structural_type_contains_reference_by(
            |id| {
                id.get()
                    .checked_sub(1)
                    .and_then(|index| self.structural_types.get(index as usize))
            },
            record,
        )
    }

    fn statement_retains_temporary_reference(&self, statement: &Statement) -> bool {
        match statement {
            // Observe saves an address. Its value type describes the referent,
            // which can be a plain scalar. Let the ownership walk retire the
            // backing after the last use of the saved address.
            Statement::Observe { .. } => true,
            Statement::Bind { value, .. } => self.type_contains_reference(value.result),
            Statement::Store { destination, .. } => {
                self.type_contains_reference(destination.result)
            }
            _ => false,
        }
    }

    fn statement_source(statement: &Statement) -> SourceOrigin {
        match statement {
            Statement::Bind { value, .. } | Statement::Observe { value, .. } => value.source,
            Statement::Evaluate { expression, .. } => expression.source,
            Statement::Store { source, .. }
            | Statement::RegisterAccess { source, .. }
            | Statement::GlobalDescriptorTable { source, .. }
            | Statement::FxState { source, .. }
            | Statement::PrivilegeExit { source, .. }
            | Statement::AssemblyGraph { source, .. }
            | Statement::Declare { source, .. }
            | Statement::Dispatch { source, .. }
            | Statement::Arm { source, .. } => *source,
            _ => SourceOrigin::Unpositioned(Unpositioned::ArgumentRetirement),
        }
    }

    pub(super) fn statement(&mut self, statement: &Statement) -> Evaluation<()> {
        if !self.open() {
            return Err(
                self.internal("a statement follows an unconditional arm or a no-successor exit")
            );
        }
        let outer_temporaries = std::mem::take(&mut self.statement_temporaries);
        let result = self.statement_body(statement);
        let mut local_temporaries =
            std::mem::replace(&mut self.statement_temporaries, outer_temporaries);
        let outcome = result?;
        if matches!(outcome, Reached::Value(()))
            && self.open()
            && !local_temporaries.is_empty()
            && !self.statement_retains_temporary_reference(statement)
        {
            local_temporaries.reverse();
            self.retire_homes(&local_temporaries, Self::statement_source(statement))?;
        }
        Ok(outcome)
    }

    fn statement_body(&mut self, statement: &Statement) -> Evaluation<()> {
        match statement {
            Statement::RegisterAccess {
                operation,
                inputs,
                entry_target,
                service,
                source,
                ..
            } => {
                use language_core::inline_assembly::AsmRegisterOperation;
                let kind = match (*operation, inputs.as_ref()) {
                    (AsmRegisterOperation::PortWrite, [port, byte])
                        if matches!(
                            (&port.kind, &byte.kind),
                            (
                                ExpressionKind::Integer(
                                    semantic_vocabulary::IntegerValue::Unsigned(_)
                                ),
                                ExpressionKind::Integer(
                                    semantic_vocabulary::IntegerValue::Unsigned(_)
                                )
                            )
                        ) =>
                    {
                        let (
                            ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(
                                port,
                            )),
                            ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(
                                byte,
                            )),
                        ) = (&port.kind, &byte.kind)
                        else {
                            unreachable!()
                        };
                        let service = service.ok_or_else(|| {
                            self.internal("port write missing its PortIo service")
                        })?;
                        terminal_psi::OperationKind::PortWrite {
                            service,
                            port: u16::try_from(*port)
                                .map_err(|_| self.internal("port exceeds its checked width"))?,
                            value: u8::try_from(*byte)
                                .map_err(|_| self.internal("byte exceeds its checked width"))?,
                        }
                    }
                    _ => {
                        let mut lowered = Vec::with_capacity(inputs.len());
                        for input in inputs.iter() {
                            lowered.push(continuing!(self.scalar(input)));
                        }
                        let event = match (*operation, lowered.as_slice()) {
                            (AsmRegisterOperation::CpuPause, []) => {
                                terminal_psi::RegisterAccessEvent::CpuPause
                            }
                            (AsmRegisterOperation::CpuNop, []) => {
                                terminal_psi::RegisterAccessEvent::CpuNop
                            }
                            (AsmRegisterOperation::Aarch64EnableDit, []) => {
                                terminal_psi::RegisterAccessEvent::Aarch64EnableDit
                            }
                            (AsmRegisterOperation::Aarch64RestoreDit, [value]) => {
                                terminal_psi::RegisterAccessEvent::Aarch64RestoreDit {
                                    value: *value,
                                }
                            }
                            (AsmRegisterOperation::Aarch64SpeculationBarrier, []) => {
                                terminal_psi::RegisterAccessEvent::Aarch64SpeculationBarrier
                            }
                            (AsmRegisterOperation::ProcessorHalt, []) => {
                                terminal_psi::RegisterAccessEvent::ProcessorHalt
                            }
                            (AsmRegisterOperation::SwapGsBase, []) => {
                                terminal_psi::RegisterAccessEvent::SwapGsBase
                            }
                            (AsmRegisterOperation::SoftwareInterrupt(vector), []) => {
                                terminal_psi::RegisterAccessEvent::SoftwareInterrupt { vector }
                            }
                            (AsmRegisterOperation::MemoryFence(kind), []) => {
                                terminal_psi::RegisterAccessEvent::MemoryFence { kind }
                            }
                            (AsmRegisterOperation::InterruptControl(kind), []) => {
                                terminal_psi::RegisterAccessEvent::InterruptControl { kind }
                            }
                            (AsmRegisterOperation::SystemWrite(register), [value]) => {
                                terminal_psi::RegisterAccessEvent::Write {
                                    register,
                                    value: *value,
                                }
                            }
                            (AsmRegisterOperation::PortWrite, [port, value]) => {
                                terminal_psi::RegisterAccessEvent::PortWrite {
                                    port: *port,
                                    value: *value,
                                }
                            }
                            (AsmRegisterOperation::PortWrite16, [port, value]) => {
                                terminal_psi::RegisterAccessEvent::PortWrite16 {
                                    port: *port,
                                    value: *value,
                                }
                            }
                            (AsmRegisterOperation::PortWrite32, [port, value]) => {
                                terminal_psi::RegisterAccessEvent::PortWrite32 {
                                    port: *port,
                                    value: *value,
                                }
                            }
                            (AsmRegisterOperation::ModelSpecificWrite, [index, value]) => {
                                terminal_psi::RegisterAccessEvent::ModelSpecificWrite {
                                    index: *index,
                                    value: *value,
                                }
                            }
                            (AsmRegisterOperation::ModelSpecificEntryWrite, [index]) => {
                                let target = entry_target.ok_or_else(|| {
                                    self.internal(
                                        "sealed MSR entry write is missing its target machine",
                                    )
                                })?;
                                terminal_psi::RegisterAccessEvent::ModelSpecificEntryWrite {
                                    index: *index,
                                    target,
                                }
                            }
                            _ => {
                                return Err(self.internal(
                                    "statement register access disagrees with its catalog inputs",
                                ));
                            }
                        };
                        terminal_psi::OperationKind::RegisterAccess {
                            service: *service,
                            event,
                        }
                    }
                };
                let before = self.here()?;
                let id = self.operation_identity(*source);
                if matches!(
                    &kind,
                    terminal_psi::OperationKind::RegisterAccess {
                        event: terminal_psi::RegisterAccessEvent::Write {
                            register: language_core::inline_assembly::AsmSystemRegister::Control(
                                language_core::inline_assembly::AsmControlRegister::Cr3,
                            ),
                            ..
                        },
                        ..
                    }
                ) {
                    self.obligation(
                        ObligationKind::AssemblyInstructionContract {
                            site: terminal_check_tables::obligations::ExecutionSite::Operation(id),
                            check: terminal_check_tables::obligations::AssemblyInstructionCheck::Cr3RootAddress,
                        },
                        before,
                        *source,
                    );
                }
                if matches!(
                    &kind,
                    terminal_psi::OperationKind::RegisterAccess {
                        event: terminal_psi::RegisterAccessEvent::ModelSpecificEntryWrite { .. },
                        ..
                    }
                ) {
                    self.obligation(
                        ObligationKind::AssemblyInstructionContract {
                            site: terminal_check_tables::obligations::ExecutionSite::Operation(id),
                            check: terminal_check_tables::obligations::AssemblyInstructionCheck::MsrSealedEntryIndex,
                        },
                        before,
                        *source,
                    );
                }
                self.emit(id, None, kind)?;
                Ok(Reached::Value(()))
            }
            Statement::GlobalDescriptorTable {
                operation,
                operand,
                access,
                service,
                source,
                ..
            } => {
                let lent = continuing!(self.lend(operand, *access, false));
                let target_place = lent.place;
                let temporary = lent.temporary;
                let id = self.operation_identity(*source);
                let site = terminal_check_tables::obligations::ExecutionSite::Operation(id);
                let arguments = self.structural_arguments(vec![lent.argument], site, *source)?;
                let [argument] = arguments.try_into().map_err(|_| {
                    self.internal("descriptor-table instruction requires one structural argument")
                })?;
                self.emit(
                    id,
                    None,
                    terminal_psi::OperationKind::GlobalDescriptorTable {
                        service: *service,
                        operation: *operation,
                        source: argument,
                    },
                )?;
                if operation.writes_operand() {
                    self.unknown_contents(target_place, id)?;
                }
                if let Some(temp) = temporary {
                    self.retire_homes(&[temp], *source)?;
                }
                Ok(Reached::Value(()))
            }
            Statement::FxState {
                operation,
                operand,
                access,
                source,
            } => {
                let lent = continuing!(self.lend(operand, *access, false));
                let target_place = lent.place;
                let temporary = lent.temporary;
                let before = self.here()?;
                let id = self.operation_identity(*source);
                let site = terminal_check_tables::obligations::ExecutionSite::Operation(id);
                let arguments = self.structural_arguments(vec![lent.argument], site, *source)?;
                let [argument] = arguments.try_into().map_err(|_| {
                    self.internal("fx-state instruction requires one structural argument")
                })?;
                self.obligation(
                    ObligationKind::AssemblyInstructionContract {
                        site,
                        check: terminal_check_tables::obligations::AssemblyInstructionCheck::FxStateBufferAlignment,
                    },
                    before,
                    *source,
                );
                self.emit(
                    id,
                    None,
                    terminal_psi::OperationKind::FxState {
                        operation: *operation,
                        source: argument,
                    },
                )?;
                if operation.writes_operand() {
                    self.unknown_contents(target_place, id)?;
                }
                if let Some(temp) = temporary {
                    self.retire_homes(&[temp], *source)?;
                }
                Ok(Reached::Value(()))
            }
            Statement::PrivilegeExit {
                kind,
                operands,
                frame,
                restored_registers,
                machine_control,
                interrupt_control,
                source,
                ..
            } => {
                use language_core::inline_assembly::AsmPrivilegeExitKind;
                use terminal_check_tables::obligations::AssemblyInstructionCheck as Check;
                let u64_ty = ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        64,
                    )
                    .expect("u64 is a valid carrier"),
                );
                let lowered = if let Some((frame_expr, access)) = frame {
                    let lent = continuing!(self.lend(frame_expr, *access, false));
                    let temporary = lent.temporary;
                    let (root, steps, _) = lent.argument;
                    let mut words = Vec::with_capacity(5);
                    for index in 0..5u64 {
                        let op_id = self.operation_identity(*source);
                        let mut path = self.storage_path(
                            &steps,
                            terminal_check_tables::obligations::ExecutionSite::Operation(op_id),
                            *source,
                        )?;
                        path.push(terminal_psi::StructuralPathSegment::FixedIndex(index));
                        let Value::Scalar(value) = self.emit(
                            op_id,
                            Some(u64_ty),
                            terminal_psi::OperationKind::PrimitiveScalarRead { source: root, path },
                        )?
                        else {
                            return Err(self.internal("iretq frame read has no scalar result"));
                        };
                        words.push(value);
                    }
                    if let Some(temp) = temporary {
                        self.retire_homes(&[temp], *source)?;
                    }
                    words
                } else {
                    let mut words = Vec::with_capacity(operands.len());
                    for operand in operands.iter() {
                        words.push(continuing!(self.scalar(operand)));
                    }
                    words
                };
                let site = self.current()?;
                let restored_registers = if let Some((regs_expr, access)) = restored_registers {
                    let lent = continuing!(self.lend(regs_expr, *access, false));
                    let arguments = self.structural_arguments(
                        vec![lent.argument],
                        terminal_check_tables::obligations::ExecutionSite::Block(site),
                        *source,
                    )?;
                    let [argument] = arguments.try_into().map_err(|_| {
                        self.internal(
                            "full-context privilege exit requires one register-block borrow",
                        )
                    })?;
                    Some(argument)
                } else {
                    None
                };
                let before = self.here()?;
                let checks: &[Check] = match kind {
                    AsmPrivilegeExitKind::InterruptReturn
                    | AsmPrivilegeExitKind::InterruptReturnFullContext => &[
                        Check::IretCanonicalRip,
                        Check::IretCanonicalRsp,
                        Check::IretSelectors,
                        Check::TrapSafeRflags,
                    ],
                    AsmPrivilegeExitKind::SystemReturn => &[
                        Check::SysretCanonicalUserRip,
                        Check::TrapSafeRflags,
                        Check::SysretStarConfiguration,
                        Check::SysretLstarConfiguration,
                    ],
                    AsmPrivilegeExitKind::SystemReturnFullContext => &[
                        Check::SysretCanonicalUserRip,
                        Check::SysretCanonicalUserRsp,
                        Check::TrapSafeRflags,
                        Check::SysretStarConfiguration,
                        Check::SysretLstarConfiguration,
                    ],
                };
                for &check in checks {
                    self.obligation(
                        ObligationKind::AssemblyInstructionContract {
                            site: terminal_check_tables::obligations::ExecutionSite::Block(site),
                            check,
                        },
                        before,
                        *source,
                    );
                }
                let edge = self.no_successor_edge(Vec::new(), *source)?;
                if let Some(entry) = self.assembly_hardware_entry {
                    self.draft()?.assembly_exit = Some(
                        terminal_psi::AssemblyExitConstraint::HardwareEntryExit(entry),
                    );
                }
                self.terminate(Terminator::PrivilegeExit {
                    edge,
                    machine_control: *machine_control,
                    interrupt_control: *interrupt_control,
                    kind: *kind,
                    operands: lowered,
                    restored_registers,
                })?;
                Ok(Reached::Ended(*source))
            }
            Statement::AssemblyRegister { slot } => {
                *self.slot_mut(*slot)? = Some(Bound::UninitializedRegister);
                Ok(Reached::Value(()))
            }
            Statement::AssemblyGraph {
                hardware_entry,
                scratch_slots,
                hardware_registers,
                scalar_clause_slots,
                structural_clause_slots,
                result_type,
                blocks,
                source,
            } => self.lower_assembly_graph(
                *hardware_entry,
                scratch_slots,
                hardware_registers,
                scalar_clause_slots,
                structural_clause_slots,
                *result_type,
                blocks,
                *source,
            ),
            Statement::Bind { slot, value } => {
                // A borrow or branch write can force this scalar into storage;
                // later assignments write to that same place.
                if matches!(*self.slot_mut(*slot)?, Some(Bound::Home(_))) {
                    let destination = Expression {
                        call_context: None,
                        kind: ExpressionKind::Slot(*slot),
                        result: Some(self.slot_type(*slot)?),
                        source: value.source,
                    };
                    return self.store(&destination, value, value.source);
                }
                let bound = match value.result {
                    Some(ValueType::Record(_, _, _)) => {
                        Bound::Record(continuing!(self.bind_record(value)))
                    }
                    Some(ValueType::Scalar(..)) | None => {
                        let scalar = continuing!(self.scalar(value));
                        match self.slot_homes.get(*slot).copied().flatten() {
                            Some(home) => {
                                let qualification = self.slot_type(*slot)?.qualification();
                                Bound::Home(self.establish_home(
                                    scalar,
                                    home,
                                    qualification,
                                    value.source,
                                )?)
                            }
                            None => Bound::Scalar(scalar),
                        }
                    }
                };
                if let Bound::Record(home) = bound
                    && let Some(ValueType::Record(record, _, _)) = value.result
                    && self
                        .structural_types
                        .get((record.get() - 1) as usize)
                        .is_some_and(|declaration| !declaration.no_code_affine_cleanup)
                {
                    self.lexical_homes.push(home);
                }
                *self.slot_mut(*slot)? = Some(bound);
                Ok(Reached::Value(()))
            }
            Statement::Observe { slot, value, .. } => self.observe(*slot, value),
            Statement::CaptureReference { slot, original } => {
                let bound = *self.slot_mut(*original)?;
                if !matches!(
                    bound,
                    Some(Bound::Record(_) | Bound::Home(_) | Bound::Observed(_))
                ) {
                    return Err(self.internal("a reference capture has no storage"));
                }
                *self.slot_mut(*slot)? = bound;
                Ok(Reached::Value(()))
            }
            Statement::Decompose { subject } => self.decompose(subject),
            Statement::ProveCase {
                subject,
                case,
                decompose,
            } => self.prove_case(subject, *case, *decompose),
            Statement::Witness { slot, term } => {
                let witness = self.witness(term)?;
                *self.slot_mut(*slot)? = Some(Bound::Erased(witness));
                Ok(Reached::Value(()))
            }
            Statement::Declare { slot, home, source } => self
                .declare_local(*slot, home.as_deref(), *source)
                .map(Reached::Value),
            Statement::Store {
                destination,
                value,
                source,
                ..
            } => self.store(destination, value, *source),
            Statement::Dispatch {
                subject,
                arms,
                default,
                source,
            } => {
                let path_len = self.path.len();
                let result = self.case_decisions(
                    subject,
                    arms.iter()
                        .map(|(selector, target, source)| (selector, target, *source)),
                    default.as_ref().map(|(target, source)| (target, *source)),
                    *source,
                    None,
                    |lowering, target, source, _temporary| {
                        let inner_path = lowering.path.len();
                        let done = lowering.complete(target, source);
                        lowering.path.truncate(inner_path);
                        done
                    },
                );
                self.path.truncate(path_len);
                match result? {
                    Reached::Ended(origin) => Ok(Reached::Ended(origin)),
                    Reached::Value(()) => Ok(Reached::Ended(*source)),
                }
            }
            Statement::Evaluate {
                expression,
                discards_result,
            } => {
                // A non-returning call produces no value to discard
                // (`effects.md`). Rely on evaluating the expression and its
                // contract instead of guessing from syntax.
                match self.expression(expression)? {
                    Reached::Ended(origin) => Ok(Reached::Ended(origin)),
                    Reached::Value(_) if expression.result.is_none() || *discards_result => {
                        Ok(Reached::Value(()))
                    }
                    Reached::Value(_) => Err(crate::reject(
                        self.id,
                        expression.source,
                        "use the returned value or explicitly discard it with `_ =`",
                    )),
                }
            }
            Statement::Arm {
                guard: ArmGuard::When(guard),
                target,
                source,
            } => {
                self.fallthrough = None;
                let remaining = continuing!(self.branch_condition_chain(
                    guard,
                    true,
                    *source,
                    |lowering, _| { lowering.complete(target, *source) }
                ));
                self.fallthrough = self.owns_body.then_some(remaining.branch);
                Ok(Reached::Value(()))
            }
            Statement::Arm {
                guard: ArmGuard::Final(guard),
                target,
                source,
            } => {
                let path_len = self.path.len();
                let decided_in = self.current()?;
                if let Reached::Ended(call) = self.establish_final_guard(guard)? {
                    self.path.truncate(path_len);
                    return Ok(Reached::Ended(call));
                }
                self.authored_arm(self.current()?, decided_in, *source, guard.source);
                let completed = self.complete(target, *source);
                self.path.truncate(path_len);
                completed?;
                Ok(Reached::Ended(*source))
            }
            Statement::Arm {
                guard: ArmGuard::Always,
                target,
                source,
            } => {
                if let Some(fallthrough) = self.fallthrough.take()
                    && self.point == Some(ProgramPoint::BlockEntry(fallthrough.block))
                {
                    self.sources.branches.push(crate::Branch {
                        arm: (*source).into(),
                        ..fallthrough
                    });
                }
                let path_len = self.path.len();
                let completed = self.complete(target, *source);
                self.path.truncate(path_len);
                completed?;
                Ok(Reached::Ended(*source))
            }
        }
    }

    fn complete(&mut self, target: &Target, source: SourceOrigin) -> Checked<()> {
        match target {
            Target::Unit => self.return_unit(source),
            Target::Crash(cause) => self.crash(*cause, source),
            Target::AssemblyReturn(view, value) => {
                self.draft()?.assembly_exit =
                    Some(terminal_psi::AssemblyExitConstraint::ScalarReturn(*view));
                self.complete_value(value)
            }
            Target::Value(value) => self.complete_value(value),
        }
    }

    pub(super) fn complete_value(&mut self, expression: &Expression) -> Checked<()> {
        // A tail block runs its statements, then finishes with its value (a
        // return, tail call, or Unit). Its locals live until the call exits.
        if let ExpressionKind::Block {
            statements, value, ..
        } = &expression.kind
        {
            for statement in statements.iter() {
                if let Reached::Ended(_) = self.statement(statement)? {
                    return Ok(());
                }
            }
            return match value {
                Some(value) => self.complete_value(value),
                None => self.return_unit(expression.source),
            };
        }
        if let ExpressionKind::Match {
            subjects,
            arms,
            default,
        } = &expression.kind
        {
            // Finish directly inside the chosen arm instead of building a
            // continuation block after a tail recursive call.
            let bound = self.slots.clone();
            self.dispatch_match(
                subjects,
                arms,
                default.as_deref(),
                expression.source,
                |lowering, value, _temporary| {
                    lowering.complete_value(value)?;
                    lowering.slots.clone_from(&bound);
                    Ok(())
                },
            )?;
            return Ok(());
        }
        if let Some((member, arguments, forwarded_binders)) = self.loops(expression) {
            let (values, erased, structural, mut cleanup) =
                match self.tail_arguments(member, arguments, expression.source)? {
                    Reached::Value(arguments) => arguments,
                    Reached::Ended(_) => return Ok(()),
                };
            for action in self.selected_temporary_cleanup() {
                if !cleanup.contains(&action) {
                    cleanup.push(action);
                }
            }
            return self.arrive(
                member,
                values,
                erased,
                structural,
                cleanup,
                expression.source,
                Some(expression.call_context.unwrap_or_default()),
                forwarded_binders,
            );
        }
        // Non-returning paths end at their call; normal values return here.
        match self.expression(expression)? {
            Reached::Ended(_) => Ok(()),
            Reached::Value(Value::Scalar(value)) => self.return_value(value, expression.source),
            Reached::Value(Value::Record(root)) => self.return_record(root, expression.source),
            Reached::Value(Value::Unit) => self.return_unit(expression.source),
        }
    }

    /// Builds the fact `condition == taken` for a branch edge.
    fn decision(&self, condition: ValueId, taken: bool) -> Checked<Proposition> {
        let scalar_type = self
            .tables
            .values
            .get(condition)
            .map(|row| row.scalar_type)
            .filter(|scalar| scalar.is_boolean())
            .ok_or_else(|| self.internal("branch condition has no Boolean carrier"))?;
        canonical::equal(
            ScalarTerm::Value {
                id: condition,
                scalar_type,
            },
            ScalarTerm::Boolean(taken),
            self.id,
        )
    }

    /// Creates a terminator edge with no normal successor, recording what
    /// happens to live conserved requirements: crashes and process exits
    /// abandon them (`Fate::Abandoned`), while non-returning calls consume
    /// their passed borrows (`dispositions` from `invoke_no_normal`).
    ///
    /// Only `Loan` is tracked here; any other conserved requirement in the
    /// machine is refused rather than assigned a guessed fate.
    pub(super) fn no_successor_edge(
        &mut self,
        dispositions: Vec<Disposition>,
        source: SourceOrigin,
    ) -> Checked<EdgeId> {
        for raw in 1..=self.tables.obligations.len() as u64 {
            let obligation = ObligationId::new(raw).ok_or_else(|| self.internal("obligation"))?;
            let row = terminal_check_tables::row(
                &self.tables.obligations,
                obligation,
                self.id,
                Construct::Obligation(obligation),
            )?;
            if row.kind.is_conserved() && !matches!(row.kind, ObligationKind::Loan { .. }) {
                return Err(refuse(
                    self.id,
                    Construct::Obligation(obligation),
                    Unserved::Completion("conserved obligation at a no-successor edge"),
                ));
            }
        }
        let block = self.current()?;
        let edge = self.tables.edges.push(EdgeRow {
            source: block,
            destination: Destination::NoNormal,
            dispositions: dispositions.into(),
        });
        self.sources.edges.push(source.into());
        Ok(edge)
    }

    /// Lowers `crash Cause;` by adding a `CrashCoverage` check and a
    /// no-successor terminator. `frontier_lower_bound` stays empty without
    /// active claims.
    ///
    /// `site_guard` records the scalar path decisions along the route to the
    /// crash; when inside a case arm, stage 06 also has the active case fact
    /// from `SelectCase` when checking `CrashCoverage` against the machine's
    /// published `crashes?` contract.
    fn crash(&mut self, cause: CrashCause, source: SourceOrigin) -> Checked<()> {
        let site = self.current()?;
        let before = self.here()?;
        let site_guard =
            canonical::clauses(self.path.clone(), canonical::Repeated::Merge, self.id)?
                .into_iter()
                .map(CrashPredicateTerm::new)
                .collect();
        self.obligation(
            ObligationKind::CrashCoverage {
                site: CrashSite::Block(site),
                cause,
            },
            before,
            source,
        );
        let edge = self.no_successor_edge(Vec::new(), source)?;
        self.terminate(Terminator::Crash {
            edge,
            cause,
            site_guard,
            frontier_lower_bound: Vec::new(),
        })
    }

    /// Joins two branches that build variants of the same sum type from
    /// already-evaluated SSA values.
    pub(super) fn select_cases(
        &mut self,
        condition: ValueId,
        record: semantic_vocabulary::StructuralTypeId,
        when_true: (usize, &[ValueId]),
        when_false: (usize, &[ValueId]),
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let before = BeforeArms::capture(self);
        let yes = self.block(source);
        let no = self.block(source);
        self.branch(condition, (yes, vec![]), (no, vec![]), source)?;
        let mut arrivals = Arrivals::default();
        for (block, (case, fields)) in [(yes, when_true), (no, when_false)] {
            self.enter(block);
            let value = self.scalar_case(record, case, fields, source)?;
            arrivals.values.push((block, self.here()?, value));
        }
        self.join(arrivals, Some(ValueType::record(record)), source, before)
    }

    /// Lowers a value-producing `match` whose continuing arms jump to one join
    /// block (or complete with Unit when `result_type` is `None`). Non-returning
    /// arms end at their call and add no join edge.
    pub(super) fn match_value(
        &mut self,
        subjects: &[crate::body::MatchOperand],
        arms: &[(Selector, Expression)],
        default: Option<&Expression>,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let before = BeforeArms::capture(self);
        let mut arrivals = Arrivals {
            outer_roots: self.roots.len(),
            ..Arrivals::default()
        };
        self.match_arrivals(subjects, arms, default, source, &mut arrivals)?;
        let join_source = if source.span().is_some() {
            source
        } else {
            SourceOrigin::Unpositioned(Unpositioned::MatchJoin)
        };
        self.join(arrivals, result_type, join_source, before)
    }

    /// Lowers match arms directly into the caller's join block. Nested scalar
    /// or Unit matches share that join so each leaf supplies its own incoming
    /// edge and storage writes.
    fn match_arrivals(
        &mut self,
        subjects: &[crate::body::MatchOperand],
        arms: &[(Selector, Expression)],
        default: Option<&Expression>,
        source: SourceOrigin,
        arrivals: &mut Arrivals,
    ) -> Checked<()> {
        let first = arrivals.values.len();
        if let Reached::Ended(call) = self.dispatch_match(
            subjects,
            arms,
            default,
            source,
            |lowering, value, temporaries| {
                let outer = arrivals.temporaries.len();
                arrivals
                    .temporaries
                    .extend(temporaries.iter().map(|&home| (home, value.source)));
                let outer_homes = lowering.lexical_homes.len();
                let result = lowering.arm(value, arrivals);
                lowering.lexical_homes.truncate(outer_homes);
                arrivals.temporaries.truncate(outer);
                result
            },
        )? {
            arrivals.ended = Some(call);
        }
        // A final non-returning arm clears `self.current` even when an earlier
        // arm continued. Restore the last continuing block so an enclosing case
        // dispatch keeps its invalidations.
        if let Some(&(block, point, _)) = arrivals.values[first..].last() {
            self.current = Some(block);
            self.point = Some(point);
        }
        Ok(())
    }

    /// Evaluates match subjects once and enters each arm with its branch facts.
    /// The `finish` callback decides whether arms join or return.
    fn dispatch_match(
        &mut self,
        subjects: &[crate::body::MatchOperand],
        arms: &[(Selector, Expression)],
        default: Option<&Expression>,
        source: SourceOrigin,
        mut finish: impl FnMut(&mut Self, &Expression, &[PlaceId]) -> Checked<()>,
    ) -> Evaluation<()> {
        if let [subject] = subjects
            && (arms
                .iter()
                .any(|(selector, _)| matches!(selector, Selector::Case(_)))
                // A record match left with no arm still dispatches on its
                // tag: each case it cannot exclude must be refused by name.
                || (arms.is_empty()
                    && default.is_none()
                    && matches!(subject.value.result, Some(ValueType::Record(..)))))
        {
            let cases = arms
                .iter()
                .map(|(selector, value)| match selector {
                    Selector::Case(selector) => Ok((selector, value, value.source)),
                    _ => Err(self.internal("a tag dispatch also contains a non-case selector")),
                })
                .collect::<Checked<Vec<_>>>()?;
            return self.case_decisions(
                &subject.value,
                cases,
                default.map(|value| (value, value.source)),
                source,
                Some(subject.capture),
                |lowering, value, _, temporary| finish(lowering, value, temporary.as_slice()),
            );
        }
        let outer_scalars = self.scalar_subjects.len();
        let outer_places = self.selected.len();
        let result = (|| {
            let mut tested = None;
            let mut temporaries = Vec::new();
            for operand in subjects {
                if let Some(ValueType::Scalar(carrier, _)) = operand.value.result {
                    let value = if subjects.len() == 1
                        && let ExpressionKind::ShortCircuit { conjunction, .. } =
                            &operand.value.kind
                        && let Some(arms) = conditions::decision_arms(arms, default, *conjunction)
                    {
                        match continuing!(self.match_condition(
                            operand,
                            *conjunction,
                            arms,
                            &mut finish
                        )) {
                            conditions::ConditionMatch::Dispatched => {
                                return Ok(Reached::Value(()));
                            }
                            conditions::ConditionMatch::RemainingSubject(value) => value,
                        }
                    } else {
                        continuing!(self.scalar(&operand.value))
                    };
                    self.scalar_subjects.push((operand.capture, value));
                    if subjects.len() == 1 {
                        tested = Some((value, carrier));
                    }
                } else if let Some(home) = continuing!(self.capture_match_place(operand)) {
                    temporaries.push(home);
                }
            }
            self.ordered_match(tested, arms, default, |lowering, value| {
                finish(lowering, value, &temporaries)
            })
        })();
        self.scalar_subjects.truncate(outer_scalars);
        self.selected.truncate(outer_places);
        result
    }

    /// Branches on the sum tag first, then tests only that tag's guarded arms
    /// in source order. Failed guards keep the subject live and fall through;
    /// only the matching arm moves or retires it.
    fn case_decisions<'a, T: 'a>(
        &mut self,
        subject: &Expression,
        arms: impl IntoIterator<Item = (&'a CaseSelector, &'a T, SourceOrigin)>,
        default: Option<(&'a T, SourceOrigin)>,
        source: SourceOrigin,
        capture: Option<arena::Handle<crate::body::CompletedValueCapture>>,
        mut finish: impl FnMut(&mut Self, &T, SourceOrigin, Option<PlaceId>) -> Checked<()>,
    ) -> Evaluation<()> {
        let arms = arms.into_iter().collect::<Vec<_>>();
        let mut indices = arms
            .iter()
            .map(|(selector, _, _)| (selector.case, None))
            .collect::<Vec<_>>();
        if indices.len() > 1 {
            if !indices.is_sorted_by_key(|(case, _)| *case) {
                indices.sort_unstable_by_key(|(case, _)| *case);
            }
            indices.dedup_by_key(|(case, _)| *case);
        }
        let mut cases = Vec::with_capacity(indices.len());
        let mut group_offsets = Vec::with_capacity(indices.len() + 1);
        let mut group_positions = Vec::with_capacity(arms.len());
        if indices.len() == arms.len() {
            group_offsets.push(0);
            for (position, (selector, _, _)) in arms.iter().enumerate() {
                cases.push(selector.case);
                group_positions.push(position);
                group_offsets.push(position + 1);
            }
        } else {
            let mut arm_groups = Vec::with_capacity(arms.len());
            let mut group_counts = Vec::with_capacity(indices.len());
            for (selector, _, _) in &arms {
                let slot = indices
                    .binary_search_by_key(&selector.case, |(case, _)| *case)
                    .expect("selected case is indexed");
                let group_index = *indices[slot].1.get_or_insert_with(|| {
                    cases.push(selector.case);
                    group_counts.push(0usize);
                    group_counts.len() - 1
                });
                group_counts[group_index] += 1;
                arm_groups.push(group_index);
            }
            group_offsets.push(0);
            let mut running_total = 0usize;
            for &count in &group_counts {
                running_total += count;
                group_offsets.push(running_total);
            }
            group_positions.resize(arms.len(), 0);
            group_counts.copy_from_slice(&group_offsets[..cases.len()]);
            for (position, group_index) in arm_groups.into_iter().enumerate() {
                let cursor = group_counts[group_index];
                group_positions[cursor] = position;
                group_counts[group_index] = cursor + 1;
            }
        }
        let decided_in = self.current()?;
        let (blocks, rest) = continuing!(self.select(
            subject,
            &cases,
            default.map(|(_, source)| source),
            source,
            capture
        ));
        let bound = self.slots.clone();
        let mut selected = self.selected.clone();
        let path = self.path.len();
        let mut ended = None;
        let mut fallback = rest;
        let mut fallback_selected = selected.clone();
        for (group_index, (block, chosen)) in blocks.into_iter().enumerate() {
            let group =
                &group_positions[group_offsets[group_index]..group_offsets[group_index + 1]];
            self.enter(block);
            let temporary = chosen.temporary();
            let unselected = chosen.without_case();
            self.selected.push(chosen);
            let mut falls_through = true;
            let mut preceding = decided_in;
            let mut preceding_source = source;
            for &index in group {
                let (selector, target, arm_source) = arms[index];
                if let Some(test) = selector.condition.as_deref() {
                    let condition = match self.scalar(test)? {
                        Reached::Value(condition) => condition,
                        Reached::Ended(origin) => {
                            ended = Some(origin);
                            falls_through = false;
                            break;
                        }
                    };
                    let before = self.current()?;
                    let taken = self.block(arm_source);
                    let rest = self.block(SourceOrigin::Unpositioned(
                        Unpositioned::DispatchContinuation,
                    ));
                    self.authored_arm(taken, before, arm_source, test.source);
                    self.branch(
                        condition,
                        (taken, Vec::new()),
                        (rest, Vec::new()),
                        test.source,
                    )?;
                    let after_guard = self.slots.clone();
                    let selected_after_guard = self.selected.clone();
                    self.enter(taken);
                    self.path.push(self.decision(condition, true)?);
                    finish(self, target, arm_source, temporary)?;
                    if self.current.is_some() {
                        for (retained, incoming) in selected.iter_mut().zip(&self.selected) {
                            retained.retain_invalidation(incoming);
                        }
                    }
                    self.path.pop();
                    self.slots.clone_from(&after_guard);
                    self.selected.clone_from(&selected_after_guard);
                    self.enter(rest);
                    self.path.push(self.decision(condition, false)?);
                    preceding = before;
                    preceding_source = test.source;
                } else {
                    let block = self.current()?;
                    self.authored_arm(block, preceding, arm_source, preceding_source);
                    finish(self, target, arm_source, temporary)?;
                    if self.current.is_some() {
                        for (retained, incoming) in selected.iter_mut().zip(&self.selected) {
                            retained.retain_invalidation(incoming);
                        }
                    }
                    falls_through = false;
                    break;
                }
            }
            if falls_through {
                let Some((_, arm_source)) = default else {
                    return Err(Refusal {
                        reason: RefusalReason::Unestablished,
                        site: terminal_check_tables::RefusalSite::Machine(self.id, Construct::Block(self.current()?)),
                        source_span: source.span(),
                        detail: "a conditional case pattern leaves values uncovered; add a case fallback or wildcard".into(),
                        obligation: None,
                    });
                };
                // Failed guards jump to the shared wildcard block without
                // moving ownership; the captured subject stays live in place.
                for (retained, incoming) in fallback_selected.iter_mut().zip(&self.selected) {
                    retained.retain_invalidation(incoming);
                }
                let (block, _) =
                    fallback.get_or_insert_with(|| (self.block(arm_source), unselected));
                self.jump(*block, Vec::new(), arm_source)?;
            }
            self.slots.clone_from(&bound);
            self.selected.clone_from(&selected);
            self.path.truncate(path);
        }
        let default_used = fallback.is_some();
        if let (Some((target, arm_source)), Some((block, chosen))) = (default, fallback) {
            self.enter(block);
            let temporary = chosen.temporary();
            self.selected.clone_from(&fallback_selected);
            self.selected.push(chosen);
            self.authored_arm(block, decided_in, arm_source, arm_source);
            finish(self, target, arm_source, temporary)?;
            if self.current.is_some() {
                for (retained, incoming) in selected.iter_mut().zip(&self.selected) {
                    retained.retain_invalidation(incoming);
                }
            }
            self.slots.clone_from(&bound);
            self.selected.clone_from(&selected);
            self.path.truncate(path);
        }
        if self.owns_body
            && let Some((_, source)) = default
            && !default_used
        {
            self.sources.dead_wildcards.push(source.into());
        }
        Ok(ended.map_or(Reached::Value(()), Reached::Ended))
    }

    /// Lowers scalar and guard arms in source order. A non-returning guard
    /// leaves earlier completed arms intact in the caller.
    fn ordered_match(
        &mut self,
        tested: Option<(ValueId, ScalarType)>,
        arms: &[(Selector, Expression)],
        default: Option<&Expression>,
        mut finish: impl FnMut(&mut Self, &Expression) -> Checked<()>,
    ) -> Evaluation<()> {
        let initial_path_len = self.path.len();
        let mut decided_in = None;
        let mut remaining = arms.iter().peekable();
        while let Some((selector, value)) = remaining.next() {
            let final_arm = remaining.peek().is_none() && default.is_none();
            let (condition, pattern) = match (selector, tested) {
                (Selector::Guard(guard), _) => {
                    if final_arm {
                        let here = self.current()?;
                        if let Reached::Ended(call) = self.establish_final_guard(guard)? {
                            self.path.truncate(initial_path_len);
                            return Ok(Reached::Ended(call));
                        }
                        self.authored_arm(
                            self.current()?,
                            decided_in.unwrap_or(here),
                            value.source,
                            guard.source,
                        );
                        let bound = self.slots.clone();
                        let result = finish(self, value);
                        self.path.truncate(initial_path_len);
                        self.slots = bound;
                        result?;
                        return Ok(Reached::Value(()));
                    }
                    let remaining = continuing!(self.branch_condition_chain(
                        guard,
                        true,
                        value.source,
                        |lowering, _| finish(lowering, value)
                    ));
                    decided_in = Some(remaining.branch.decided_in);
                    continue;
                }
                (Selector::Value(pattern), Some((tested, subject_type))) => {
                    let expected = continuing!(self.scalar(pattern));
                    let condition_type = if subject_type.is_boolean() {
                        subject_type
                    } else {
                        ScalarType::UnsizedBoolean
                    };
                    let Value::Scalar(condition) = self.strict(
                        Strict::Equal,
                        subject_type,
                        tested,
                        expected,
                        Some(condition_type),
                        pattern.source,
                    )?
                    else {
                        return Err(self.internal("an equality test without a value"));
                    };
                    self.qualify(condition, crate::body::Qualification::NONE)?;
                    (condition, pattern)
                }
                (Selector::Value(_), None) => {
                    return Err(self.internal("a value pattern in a match without a subject"));
                }
                (Selector::Case(_), _) => {
                    return Err(self.internal("a case pattern on a scalar subject"));
                }
            };
            if final_arm {
                let here = self.current()?;
                self.establish_final_test(condition, pattern.source)?;
                // Record the prior decision block so unreachable-arm warnings
                // point to where the remaining paths first became impossible.
                let (entry, decision) = match decided_in {
                    Some(previous) => (here, previous),
                    None => (self.current()?, here),
                };
                self.authored_arm(entry, decision, value.source, pattern.source);
                let taken = self.decision(condition, true)?;
                let bound = self.slots.clone();
                self.path.push(taken);
                let result = finish(self, value);
                self.path.truncate(initial_path_len);
                self.slots = bound;
                result?;
                return Ok(Reached::Value(()));
            }
            let here = self.current()?;
            let arm = self.block(value.source);
            let rest = self.block(SourceOrigin::Unpositioned(
                Unpositioned::DispatchContinuation,
            ));
            self.authored_arm(arm, here, value.source, pattern.source);
            self.branch(
                condition,
                (arm, Vec::new()),
                (rest, Vec::new()),
                pattern.source,
            )?;
            let taken = self.decision(condition, true)?;
            let not_taken = self.decision(condition, false)?;
            let bound = self.slots.clone();
            let path_len = self.path.len();
            self.enter(arm);
            self.path.push(taken);
            let result = finish(self, value);
            self.path.truncate(path_len);
            self.slots = bound;
            result?;
            self.enter(rest);
            self.path.push(not_taken);
            decided_in = Some(here);
        }
        let default = default.ok_or_else(|| self.internal("an empty scalar match"))?;
        if let Some(decided_in) = decided_in {
            let block = self.current()?;
            self.authored_arm(block, decided_in, default.source, default.source);
        }
        let bound = self.slots.clone();
        let result = finish(self, default);
        self.path.truncate(initial_path_len);
        self.slots = bound;
        result?;
        Ok(Reached::Value(()))
    }

    /// Proves each `and`-clause in order so later clauses can rely on earlier
    /// ones (such as case-tag checks before payload reads).
    fn establish_final_guard(&mut self, guard: &Expression) -> Evaluation<()> {
        for test in logical_operands(guard, true) {
            let condition = continuing!(self.scalar(test));
            self.establish_final_test(condition, test.source)?;
            self.path.push(self.decision(condition, true)?);
        }
        Ok(Reached::Value(()))
    }

    /// Proves the final Boolean guard is true on the incoming edge.
    fn establish_final_test(&mut self, condition: ValueId, source: SourceOrigin) -> Checked<()> {
        let Some(row) = self.tables.values.get(condition) else {
            return Err(self.internal("final dispatch test has no value"));
        };
        if row.rigid.is_some() || !row.scalar_type.is_boolean() {
            return Err(self.internal("a final dispatch guard without a Boolean result"));
        }
        let scalar_type = row.scalar_type;
        let qualification = self.declared_qualification(condition)?;
        let formal = ValueId::new(1).expect("first scalar formal");
        let truth_fact = canonical::equal(
            ScalarTerm::Value {
                id: formal,
                scalar_type,
            },
            ScalarTerm::Boolean(true),
            self.id,
        )?;
        self.establish_predicates(
            condition,
            scalar_type,
            qualification,
            &[truth_fact],
            &[],
            Some(&terminal_check_tables::program::EstablishedCondition::DispatchCoverage),
            source,
        )?;
        Ok(())
    }

    /// Records an arm's entry block and its preceding decision block so the
    /// checker can detect dead branches.
    fn authored_arm(
        &mut self,
        block: BlockId,
        decided_in: BlockId,
        arm: SourceOrigin,
        condition: SourceOrigin,
    ) {
        if !self.owns_body {
            return;
        }
        self.sources.branches.push(crate::Branch {
            block,
            decided_in,
            arm: arm.into(),
            condition: condition.into(),
        });
    }

    /// Lowers one value-producing `match` arm and records its arrival or
    /// non-returning call in `arrivals`.
    fn arm(&mut self, value: &Expression, arrivals: &mut Arrivals) -> Checked<()> {
        // Structural results need their own ownership transfer; scalar and
        // Unit arms can flatten directly into the enclosing join.
        let mut value = value;
        if matches!(value.result, None | Some(ValueType::Scalar(..))) {
            while let ExpressionKind::Block {
                statements,
                value: Some(tail),
            } = &value.kind
            {
                for statement in statements.iter() {
                    if let Reached::Ended(call) = self.statement(statement)? {
                        arrivals.ended = Some(call);
                        return Ok(());
                    }
                }
                value = tail;
            }
            if let ExpressionKind::Match {
                subjects,
                arms,
                default,
            } = &value.kind
            {
                return self.match_arrivals(
                    subjects,
                    arms,
                    default.as_deref(),
                    value.source,
                    arrivals,
                );
            }
        }
        match self.expression(value)? {
            Reached::Value(value) => {
                // A join with only one returning arm has no second frontier to
                // remove arm locals. Mark their exit after capturing the result.
                let first_arm_local_index = self
                    .lexical_homes
                    .partition_point(|home| home.get() <= arrivals.outer_roots as u64);
                if first_arm_local_index < self.lexical_homes.len() {
                    let homes = self.lexical_homes[first_arm_local_index..].to_vec();
                    self.retire_homes(&homes, SourceOrigin::Unpositioned(Unpositioned::MatchJoin))?;
                }
                // Retire temporary match subjects from innermost to outermost
                // before jumping to the join block.
                for &(home, source) in arrivals.temporaries.iter().rev() {
                    self.retire_homes(&[home], source)?;
                }
                let block = self.current()?;
                if !self.tables.mutable_omission_constructions.is_empty() {
                    // Only retire storage created inside this arm, not outer
                    // owners rebound under a new name.
                    let outer_limit = arrivals.outer_roots as u64;
                    let mut inline_seen = [0u64; 2];
                    let mut extra_seen: Vec<u64> = Vec::new();
                    for bound in self.slots.iter().flatten() {
                        if let Bound::Record(place) = bound
                            && place.get() > outer_limit
                        {
                            let offset = (place.get() - outer_limit - 1) as usize;
                            let word = offset / 64;
                            let bit = 1u64 << (offset % 64);
                            let already_seen = if word < inline_seen.len() {
                                let prev = (inline_seen[word] & bit) != 0;
                                inline_seen[word] |= bit;
                                prev
                            } else {
                                let extra_word = word - inline_seen.len();
                                if extra_word >= extra_seen.len() {
                                    extra_seen.resize(extra_word + 1, 0);
                                }
                                let prev = (extra_seen[extra_word] & bit) != 0;
                                extra_seen[extra_word] |= bit;
                                prev
                            };
                            if !already_seen {
                                self.tables.omission_scope_exits.push((block, *place));
                            }
                        }
                    }
                }
                arrivals.values.push((block, self.here()?, value));
            }
            Reached::Ended(call) => arrivals.ended = Some(call),
        }
        Ok(())
    }

    fn join_parameter(
        &mut self,
        join: BlockId,
        record: semantic_vocabulary::StructuralTypeId,
        qualification: crate::body::Qualification,
    ) -> Checked<PlaceId> {
        let position = self
            .blocks
            .get(join)
            .ok_or_else(|| self.internal("missing join"))?
            .structural_parameters
            .len() as u32;
        let (place, _) = self.root(
            semantic_vocabulary::StructuralPlaceKind::BlockParameter {
                block: join,
                position,
            },
            record,
        )?;
        let (qualifications, projected_qualifications) = self.memberships(record, qualification)?;
        let parameter = StructuralParameterDeclaration {
            place,
            position,
            structural_type: record,
            multiplicity: self.records.multiplicity(record, self.id)?,
            access: StructuralAccess::Owned,
            qualifications: qualifications.into(),
            projected_qualifications: projected_qualifications.into(),
            additional_input_qualifications: terminal_psi::ThinList::new(),
        };
        let id = self.id;
        self.blocks
            .get_mut(join)
            .ok_or(Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(id, Construct::Block(join)),
                source_span: None,
                detail: Box::from("a match join is past its function"),
                obligation: None,
            })?
            .structural_parameters
            .push(parameter);
        // Name the joined value's leaves (such as view lengths) so
        // `joins::infer` relates them to every incoming arm and later
        // copies read those joined names.
        let named = self.exact_root(place)?;
        self.name_contents(named, ValueType::record(record))?;
        Ok(place)
    }

    /// A linear owner returned by an exclusive call may carry a new
    /// obligation. Bind every arrival to the same destination-local name,
    /// then move the joined value back into its vacated home. The verifier
    /// still checks the exact claims at every arrival.
    fn joined_owners(
        &mut self,
        join: BlockId,
        outer_roots: usize,
        changes: std::ops::Range<usize>,
        arrivals: usize,
    ) -> Checked<Vec<JoinedOwner>> {
        use super::places::OwnerChange;
        let mut owners = Vec::new();
        if arrivals < 2 {
            return Ok(owners);
        }
        let mut candidates: Vec<(ExactPlaceId, StructuralArgument, _)> = Vec::new();
        let mut segments = Vec::new();
        let mut path = Vec::new();
        for &change in &self.owner_changes[changes.clone()] {
            let OwnerChange::Returned(place) = change else {
                continue;
            };
            let home = self.lineage_into(place, &mut segments)?;
            if home.get() > outer_roots as u64 {
                continue;
            }
            let Some(&(_, root_type)) = self.roots.get(home) else {
                return Err(self.internal("missing owner at match join"));
            };
            // A branch-local selector or active case cannot name a destination
            // on every arrival. Only project paths shared by construction.
            use terminal_check_tables::bindings::Segment;
            if !segments
                .iter()
                .all(|step| matches!(step, Segment::Field(_) | Segment::FixedIndex(_)))
            {
                continue;
            }
            let Some(record) = super::places::contents::segment_path_to_structural_carrier_into(
                self.structural_types,
                root_type,
                &segments,
                &mut path,
            ) else {
                // A scalar leaf carries no structural obligation.
                continue;
            };
            // A borrowed scalar has a primitive home, not a record-table row.
            if self.records.multiplicity(record, self.id)?
                == terminal_psi::StructuralMultiplicity::Linear
            {
                // An ancestor already transfers all its descendants. Keep
                // disjoint siblings separate rather than vacating their parent.
                if candidates
                    .iter()
                    .any(|(_, prior, _)| prior.place == home && path.starts_with(&prior.path))
                {
                    continue;
                }
                candidates
                    .retain(|(_, prior, _)| prior.place != home || !prior.path.starts_with(&path));
                let argument = StructuralArgument {
                    place: home,
                    path: path.as_slice().into(),
                    access: StructuralAccess::Owned,
                };
                candidates.push((place, argument, record));
            }
        }
        // Each arm must still hold the whole owner. A move or a pattern
        // decomposition already transfers its obligation at the source.
        for (place, argument, record) in candidates {
            if self.owner_changes[changes.clone()]
                .iter()
                .any(|change| matches!(change, OwnerChange::Consumed(id) if *id == argument.place))
            {
                continue;
            }
            let parameter = self.join_parameter(join, record, crate::body::Qualification::NONE)?;
            owners.push(JoinedOwner {
                place,
                argument,
                parameter,
            });
        }
        Ok(owners)
    }

    /// Creates the join block for returning match arms and jumps each arm into
    /// it. Returns `Reached::Ended` if no arm continues.
    fn join(
        &mut self,
        arrivals: Arrivals,
        result_type: Option<ValueType>,
        source: SourceOrigin,
        before: BeforeArms,
    ) -> Evaluation<Value> {
        if arrivals.values.is_empty() {
            let call = arrivals
                .ended
                .ok_or_else(|| self.internal("a match with no arm"))?;
            return Ok(Reached::Ended(call));
        }
        let join = self.block(source);
        let result = match result_type {
            None => Value::Unit,
            Some(ValueType::Scalar(scalar_type, _)) => {
                let result = self
                    .tables
                    .values
                    .push(terminal_check_tables::values::ValueRow {
                        scalar_type,
                        origin: ValueOrigin::BlockParameter {
                            block: join,
                            position: 0,
                        },
                        rigid: None,
                    });
                self.parameter(join, result, scalar_type)?;
                Value::Scalar(result)
            }
            Some(ValueType::Record(record, qualification, _)) => {
                let place = self.join_parameter(join, record, qualification)?;
                Value::Record(place)
            }
        };
        let owners = self.joined_owners(
            join,
            arrivals.outer_roots,
            before.owner_changes..self.owner_changes.len(),
            arrivals.values.len(),
        )?;
        let join_reads = JoinReads::new(
            join,
            before,
            self.writes.len(),
            arrivals.values.iter().map(|&(block, _, _)| block),
        );
        for (block, point, value) in arrivals.values {
            self.current = Some(block);
            self.point = Some(point);
            let (scalars, mut structures) = match (&result, value) {
                (Value::Unit, Value::Unit) => (Vec::new(), Vec::new()),
                (Value::Scalar(_), Value::Scalar(value)) => (vec![value], Vec::new()),
                (Value::Record(_), Value::Record(place)) => {
                    let Some(ValueType::Record(record, qualification, _)) = result_type else {
                        return Err(self.internal("a record join without a record type"));
                    };
                    let multiplicity = self.records.multiplicity(record, self.id)?;
                    let place =
                        self.join_arrival(place, record, qualification, multiplicity, source)?;
                    (
                        Vec::new(),
                        vec![StructuralArgument::whole(place, StructuralAccess::Owned)],
                    )
                }
                _ => return Err(self.internal("a match arm does not supply its join's value lane")),
            };
            structures.extend(owner_arguments(&owners));
            self.jump_with_structural(join, scalars, structures, source)?;
        }
        self.enter_join(join, owners, source)?;
        self.join_reads = join_reads;
        Ok(Reached::Value(result))
    }

    fn enter_join(
        &mut self,
        join: BlockId,
        owners: Vec<JoinedOwner>,
        source: SourceOrigin,
    ) -> Checked<()> {
        self.enter(join);
        for JoinedOwner {
            place,
            argument,
            parameter,
        } in owners
        {
            let operation = self.operation_identity(source);
            self.emit(
                operation,
                None,
                terminal_psi::OperationKind::StoreStructuralField {
                    streaming: false,
                    disposition: terminal_psi::StructuralStoreDisposition::Vacant,
                    destination: argument.place,
                    path: argument.path.to_vec(),
                    field: None,
                    value: StructuralArgument::whole(parameter, StructuralAccess::Owned),
                },
            )?;
            self.unknown_contents(place, operation)?;
        }
        Ok(())
    }

    /// Jumps to a new block whose invariant proves `clauses` for `operand` on
    /// the incoming edge and assumes them on entry (`control_flow.md`,
    /// `domains.md`). Used for domain casts and exact conversions; no runtime
    /// work runs because the block parameter receives `operand` unchanged.
    pub(super) fn establish_predicates(
        &mut self,
        operand: ValueId,
        scalar_type: ScalarType,
        qualification: crate::body::Qualification,
        clauses: &[Proposition],
        const_values: &[ValueId],
        stated: Option<&terminal_check_tables::program::EstablishedCondition>,
        source: SourceOrigin,
    ) -> Checked<ValueId> {
        let id = self.id;
        let established = self.block(source);
        if let Some(stated) = stated {
            self.sources
                .predicate_establishments
                .push((established, stated.clone()));
        }
        let result = self.value(
            scalar_type,
            ValueOrigin::BlockParameter {
                block: established,
                position: 0,
            },
        );
        self.parameter(established, result, scalar_type)?;
        let original = self.declared_qualification(operand)?;
        // Dropping a domain or changing arithmetic policy adds no new proof
        // check; keep it in normal join scope so prior facts on the operand
        // remain available on the result.
        let preserves_value_scope =
            original != qualification && qualification.domains.is_subset_of(&original.domains);
        let mut actuals = Vec::with_capacity(1 + const_values.len());
        actuals.push(result);
        actuals.extend_from_slice(const_values);
        let mut predicate = Vec::with_capacity(clauses.len());
        for clause in clauses {
            predicate.push(canonical::substitute(
                clause,
                &actuals,
                &self.tables.values,
                id,
            )?);
        }
        for added_predicate in self.qualifications.added_scalar_domain_predicates(
            id,
            scalar_type,
            original,
            qualification,
            result,
        )? {
            if !predicate.contains(&added_predicate) {
                predicate.push(added_predicate);
            }
        }
        if !predicate.is_empty() || !preserves_value_scope {
            self.outputs
                .invariants
                .push(terminal_psi::ScalarBlockInvariant {
                    machine: id,
                    header: established,
                    predicate: canonical::conjunction(predicate, id)?,
                    arrivals: Vec::new(),
                });
        }
        let edge = semantic_vocabulary::EdgeId::new(self.tables.edges.len() as u64 + 1)
            .ok_or_else(|| self.internal("qualification edge identity overflow"))?;
        self.jump(established, vec![operand], source)?;
        let sets_differ =
            self.qualifications
                .scalar_sets_differ(id, scalar_type, original, qualification)?;
        self.outputs
            .control_scalar_uses
            .push((scalar_type, original));
        self.outputs
            .control_scalar_uses
            .push((scalar_type, qualification));
        // Record a membership coercion only when the declared domain set
        // actually changes.
        if sets_differ {
            self.outputs
                .coercions
                .push(terminal_psi::ScalarQualificationCoercion {
                    machine: id,
                    edge,
                    argument_ordinal: 0,
                    source: operand,
                    destination: result,
                });
        }
        self.enter(established);
        Ok(result)
    }

    pub(in crate::lower) fn declared_qualification(
        &self,
        value: ValueId,
    ) -> Checked<crate::body::Qualification> {
        self.outputs
            .value_qualifications
            .get((value.get() - 1) as usize)
            .copied()
            .flatten()
            .ok_or_else(|| self.internal("scalar operand has no declared qualification"))
    }

    /// Declares `value` as the next scalar parameter of `block`.
    pub(super) fn parameter(
        &mut self,
        block: BlockId,
        value: ValueId,
        scalar_type: ScalarType,
    ) -> Checked<()> {
        let id = self.id;
        self.blocks
            .get_mut(block)
            .ok_or(Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(id, Construct::Block(block)),
                source_span: None,
                detail: Box::from("block is past the end of this machine"),
                obligation: None,
            })?
            .parameters
            .push(declaration(value, scalar_type));
        Ok(())
    }

    /// Structural tests and short-circuit expressions produce fresh truth.
    /// Keep operand identities and materialize only a differing result width.
    pub(super) fn logical_result(
        &mut self,
        operand: ValueId,
        carrier: ScalarType,
        source: SourceOrigin,
    ) -> Checked<ValueId> {
        let Some(row) = self.tables.values.get(operand) else {
            return Err(self.internal("missing logical operand"));
        };
        if !row.scalar_type.is_boolean() || !carrier.is_boolean() {
            return Err(self.internal("logical operation requires Boolean carriers"));
        }
        if row.scalar_type == carrier {
            return Ok(operand);
        }
        let secrecy = self
            .outputs
            .value_qualifications
            .get((operand.get() - 1) as usize)
            .copied()
            .flatten()
            .map_or(semantic_vocabulary::ScalarSecrecy::Public, |q| q.secrecy);
        let operation = self.operation_identity(source);
        let Value::Scalar(negated) = self.emit(
            operation,
            Some(carrier),
            terminal_psi::OperationKind::BooleanNot { operand },
        )?
        else {
            return Err(self.internal("logical negation produced no value"));
        };
        if secrecy.is_secret() {
            self.qualify(
                negated,
                crate::body::Qualification::NONE.with_secrecy(secrecy),
            )?;
        }
        let operation = self.operation_identity(source);
        let Value::Scalar(result) = self.emit(
            operation,
            Some(carrier),
            terminal_psi::OperationKind::BooleanNot { operand: negated },
        )?
        else {
            return Err(self.internal("logical result produced no value"));
        };
        if secrecy.is_secret() {
            self.qualify(
                result,
                crate::body::Qualification::NONE.with_secrecy(secrecy),
            )?;
        }
        Ok(result)
    }

    /// Lowers a fresh plain Boolean expression (`Boolean`, `Not`, `ShortCircuit`,
    /// scalar comparison, or `Block`/`Match` returning fresh plain Booleans)
    /// directly at `carrier` so short-circuit joins preserve exact operand
    /// identities without inserting double-negation wrappers.
    pub(super) fn scalar_fresh_boolean_as(
        &mut self,
        expression: &Expression,
        carrier: ScalarType,
    ) -> Evaluation<ValueId> {
        if let Some(relabeled) = relabel_fresh_boolean(expression, carrier) {
            return self.scalar(&relabeled);
        }
        self.scalar(expression)
    }

    /// Lowers a chain of `and` or `or` into one join block. Short-circuit
    /// edges pass the deciding value while continuing paths keep its branch
    /// fact for the next operand.
    pub(super) fn short_circuit(
        &mut self,
        conjunction: bool,
        left: &Expression,
        right: &Expression,
        carrier: ScalarType,
    ) -> Evaluation<Value> {
        let mut operands =
            logical_operands(left, conjunction).chain(logical_operands(right, conjunction));
        let first = operands
            .next()
            .expect("a binary connective has a left operand");
        // Every operand is lowered at the join's carrier, not only the last. A
        // stop edge can then pass the guard itself. At another carrier it can
        // pass only a constant, and the join loses which guard decided it.
        let mut decided = continuing!(self.scalar_fresh_boolean_as(first, carrier));
        let mut decision_source = first.source;
        let mut operand = operands
            .next()
            .expect("a binary connective has a right operand");
        let mut evaluate_right =
            self.block(SourceOrigin::Unpositioned(Unpositioned::ShortCircuitRight));
        let join = self.block(SourceOrigin::Unpositioned(Unpositioned::ShortCircuitJoin));
        let result = self.value(
            carrier,
            ValueOrigin::BlockParameter {
                block: join,
                position: 0,
            },
        );
        self.parameter(join, result, carrier)?;
        let mut arrivals = ShortCircuitArrivals::new(self, join, conjunction);
        let last = loop {
            let short = if self
                .tables
                .values
                .get(decided)
                .is_some_and(|row| row.scalar_type == carrier)
            {
                decided
            } else {
                let operation = self.operation_identity(decision_source);
                let Value::Scalar(constant) = self.emit(
                    operation,
                    Some(carrier),
                    terminal_psi::OperationKind::BooleanConstant {
                        value: !conjunction,
                    },
                )?
                else {
                    return Err(self.internal("short-circuit constant produced no value"));
                };
                constant
            };
            arrivals.branch(self, decided, evaluate_right, Some(short), decision_source)?;
            self.enter(evaluate_right);
            // A non-returning operand ends only the continuing path.
            let next = operands.next();
            let Reached::Value(value) = self.scalar_fresh_boolean_as(operand, carrier)? else {
                break None;
            };
            let Some(next) = next else {
                break Some(self.logical_result(value, carrier, operand.source)?);
            };
            decided = value;
            decision_source = operand.source;
            operand = next;
            evaluate_right =
                self.block(SourceOrigin::Unpositioned(Unpositioned::ShortCircuitRight));
        };
        self.finish_short_circuit(
            arrivals,
            last,
            SourceOrigin::Unpositioned(Unpositioned::ShortCircuitJoin),
        )?;
        Ok(Reached::Value(Value::Scalar(result)))
    }

    /// A later operand may have returned a different linear obligation.
    /// Transfer each affected owner only on a deciding edge. The other
    /// edge still needs the original home to evaluate the next operand.
    fn finish_short_circuit(
        &mut self,
        mut arrivals: ShortCircuitArrivals,
        last: Option<ValueId>,
        source: SourceOrigin,
    ) -> Checked<()> {
        let join = arrivals.join;
        if last.is_some() {
            arrivals.changes.end = self.owner_changes.len();
        }
        let owners = self.joined_owners(
            join,
            arrivals.outer_roots,
            arrivals.changes,
            arrivals.branches.len() + usize::from(last.is_some()),
        )?;
        if !owners.is_empty() {
            let arguments: terminal_psi::ThinList<_> = owner_arguments(&owners).collect();
            for block in arrivals.branches {
                let Some(Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                }) = self
                    .blocks
                    .get_mut(block)
                    .and_then(|draft| draft.terminator.as_mut())
                else {
                    return Err(self.internal("missing short-circuit branch"));
                };
                let stop = if arrivals.required {
                    when_false
                } else {
                    when_true
                };
                if stop.target != join || !stop.structural_arguments.is_empty() {
                    return Err(self.internal("invalid short-circuit arrival"));
                }
                stop.structural_arguments = arguments.clone();
            }
        }
        if let Some(value) = last {
            self.jump_with_structural(
                join,
                vec![value],
                owner_arguments(&owners).collect(),
                source,
            )?;
        }
        self.enter_join(join, owners, source)
    }
}

struct JoinedOwner {
    place: ExactPlaceId,
    argument: StructuralArgument,
    parameter: PlaceId,
}

fn owner_arguments(owners: &[JoinedOwner]) -> impl Iterator<Item = StructuralArgument> {
    owners.iter().map(|owner| owner.argument.clone())
}

/// Only normally completed operands contribute changes. The selected
/// guard arm and a non-returning RHS never arrive at this continuation.
struct ShortCircuitArrivals {
    join: BlockId,
    required: bool,
    outer_roots: usize,
    changes: std::ops::Range<usize>,
    branches: Vec<BlockId>,
}

impl ShortCircuitArrivals {
    fn new(lowering: &Lowering<'_>, join: BlockId, required: bool) -> Self {
        let start = lowering.owner_changes.len();
        Self {
            join,
            required,
            outer_roots: lowering.roots.len(),
            changes: start..start,
            branches: Vec::new(),
        }
    }

    fn branch(
        &mut self,
        lowering: &mut Lowering<'_>,
        condition: ValueId,
        next: BlockId,
        result: Option<ValueId>,
        source: SourceOrigin,
    ) -> Checked<()> {
        // A one-operand guard has no join parameter or competing arrivals.
        if result.is_some() && self.outer_roots != 0 {
            self.branches.push(lowering.current()?);
            self.changes.end = lowering.owner_changes.len();
        }
        let proceed = (next, Vec::new());
        let stop = (self.join, result.into_iter().collect());
        let (yes, no) = if self.required {
            (proceed, stop)
        } else {
            (stop, proceed)
        };
        lowering.branch(condition, yes, no, source)
    }
}

/// Yields operands of a flattened `and` or `or` chain in source order; nested
/// chains of the opposite connective stay intact.
fn logical_operands(root: &Expression, conjunction: bool) -> impl Iterator<Item = &Expression> {
    let mut first = Some(root);
    let mut pending = Vec::new();
    std::iter::from_fn(move || {
        let mut operand = first.take().or_else(|| pending.pop())?;
        while let ExpressionKind::ShortCircuit {
            conjunction: nested,
            left,
            right,
        } = &operand.kind
            && *nested == conjunction
        {
            pending.push(right);
            operand = left;
        }
        Some(operand)
    })
}

// Tracks lowered arms of a value-producing `match`: continuing arms and the
// last non-returning call, if any.
#[derive(Default)]
struct Arrivals {
    outer_roots: usize, // `self.roots.len()` before the match; only places > this are arm-local.
    temporaries: Vec<(PlaceId, SourceOrigin)>, // Computed match-subject roots retired innermost-first before jumping.
    values: Vec<(BlockId, ProgramPoint, Value)>,
    ended: Option<SourceOrigin>, // Source of the last non-returning arm, used if no arm continues.
}

fn relabel_fresh_boolean(expression: &Expression, carrier: ScalarType) -> Option<Expression> {
    let target = ValueType::plain(carrier);
    let is_plain_boolean = expression.result.is_some_and(|ty| {
        ty.scalar()
            .is_some_and(|scalar| scalar.is_boolean() && ty == ValueType::plain(scalar))
    });
    if !is_plain_boolean {
        return None;
    }
    if expression.result == Some(target) {
        return Some(expression.clone());
    }
    match &expression.kind {
        ExpressionKind::Boolean(_)
        | ExpressionKind::Not(_)
        | ExpressionKind::ShortCircuit { .. }
        | ExpressionKind::IsCase { .. }
        | ExpressionKind::ByteSequencePredicate { .. }
        | ExpressionKind::CpuSupports(_) => {
            let mut relabeled = expression.clone();
            relabeled.result = Some(target);
            Some(relabeled)
        }
        ExpressionKind::Strict {
            operation,
            policy: None,
            ..
        } if operation.is_comparison() => {
            let mut relabeled = expression.clone();
            relabeled.result = Some(target);
            Some(relabeled)
        }
        ExpressionKind::Block {
            statements,
            value: Some(tail),
        } => {
            let new_tail = relabel_fresh_boolean(tail, carrier)?;
            Some(Expression::new(
                ExpressionKind::Block {
                    statements: statements.clone(),
                    value: Some(std::sync::Arc::new(new_tail)),
                },
                Some(target),
                expression.source,
            ))
        }
        ExpressionKind::Match {
            subjects,
            arms,
            default,
        } => {
            let mut relabeled_arms = Vec::with_capacity(arms.len());
            for (selector, arm_value) in arms.iter() {
                if arm_value.result.is_none() {
                    relabeled_arms.push((selector.clone(), arm_value.clone()));
                } else {
                    relabeled_arms
                        .push((selector.clone(), relabel_fresh_boolean(arm_value, carrier)?));
                }
            }
            let relabeled_default = match default {
                None => None,
                Some(default_value) if default_value.result.is_none() => {
                    Some(default_value.clone())
                }
                Some(default_value) => Some(std::sync::Arc::new(relabel_fresh_boolean(
                    default_value,
                    carrier,
                )?)),
            };
            Some(Expression::new(
                ExpressionKind::Match {
                    subjects: subjects.clone(),
                    arms: std::sync::Arc::from(relabeled_arms),
                    default: relabeled_default,
                },
                Some(target),
                expression.source,
            ))
        }
        _ => None,
    }
}
