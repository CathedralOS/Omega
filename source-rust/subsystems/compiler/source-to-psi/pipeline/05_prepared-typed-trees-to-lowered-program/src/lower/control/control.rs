/*
The control family of lowering: blocks and the open block, edges and
terminators, transition arms, short-circuit joins, crashes and returns.
A record value returns through `ReturnStructural`, naming the root that
holds it.
*/

mod assembly_graph;
mod conditions;

use semantic_vocabulary::{
    BlockId, CrashCause, EdgeId, MachineId, ObligationId, PlaceId, Proposition, ScalarTerm,
    ScalarType, ValueId,
};
use terminal_check_tables::edges::{Destination, Disposition, EdgeRow};
use terminal_check_tables::obligations::{CrashSite, ObligationKind};
use terminal_check_tables::values::ValueOrigin;
use terminal_check_tables::{Checked, Construct, ProgramPoint, Refusal, RefusalReason};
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
            detail: String::from("block is past the end of this machine"),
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
            dispositions: Vec::new(),
        });
        self.sources.edges.push(source.into());
        Ok(edge)
    }

    pub(super) fn terminate(&mut self, terminator: Terminator) -> Checked<()> {
        // A runtime index in a terminator's storage path is owed by the
        // terminator, so its safety obligation sits at the terminator's own
        // point: after the block's last operation. The path may have been
        // built earlier (a tail transfer captures its arguments before the
        // successor ranking emits its observations), so anchor each such
        // obligation here, where the block closes.
        let point = self.here()?;
        for projection in terminator.storage_uses() {
            for segment in projection.path {
                if let terminal_psi::StructuralPathSegment::RuntimeIndex { obligation, .. } =
                    segment
                {
                    self.reanchor_runtime_index_obligation(*obligation, point)?;
                }
            }
        }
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
            when_true: successor(true_edge, when_true.0, when_true.1),
            when_false: successor(false_edge, when_false.0, when_false.1),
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
            arguments,
            erased_arguments: Vec::new(),
            erased_proof_arguments: Vec::new(),
            structural_arguments,
            cleanup_actions: Vec::new(),
        })
    }

    /// Arrive at a loop head with the same scalar and storage arguments a
    /// call would pass. Staged values are captured before their old homes
    /// retire, and a header invariant is proved for every arrival.
    /// control_flow.md: "Every arrival proves the predicate under
    /// simultaneous destination-parameter to actual-argument substitution,
    /// before destination hypotheses become available."
    #[allow(clippy::too_many_arguments)]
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
            if !forwarded_binders.is_empty() {
                self.forwarded_calls
                    .push(terminal_psi::ClosedForwardedCall {
                        site: terminal_psi::CallSite::Edge(edge),
                        callee: member,
                        bindings: forwarded_binders.to_vec(),
                    });
            }
        }
        self.terminate(Terminator::Jump {
            edge,
            target,
            arguments,
            erased_arguments,
            erased_proof_arguments: Vec::new(),
            structural_arguments,
            cleanup_actions,
        })?;
        if let SourceOrigin::AuthoredNode {
            source_member,
            owner,
            node,
            ..
        } = source
        {
            self.source_folded_calls
                .push(crate::source_state::SourceCallCorrespondence {
                    machine: self.id,
                    source_member,
                    site: edge,
                    owner,
                    source: node,
                });
        }
        // The edge's `ArrivalInvariant` is minted with every other arrival's
        // (`Lowering::arrivals`), which also lists it on the head's
        // invariant row.
        Ok(())
    }

    /// The member and arguments of a call in terminal position whose callee
    /// lies in this machine's call component: such a call is a jump back.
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

    /// One `NormalGuarantee` per `ensures` clause on this normal exit.
    fn guarantee(&mut self, exit: EdgeId, source: SourceOrigin) -> Checked<()> {
        for (position, published) in self.published.clone().into_iter().enumerate() {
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

    /// A return or tail arrival leaves every enclosing computed match.
    /// Retain their real owner roots until the result/arguments are captured;
    /// the ordinary affine partition disposes only the unmoved remainder.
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
            cleanup_actions: self.selected_temporary_cleanup(),
        })?;
        self.guarantee(edge, source)
    }

    /// A record result returns the root that holds it.
    /// `wiki/spec/terminal-psi/calls_and_outcomes.md`, "Normal results":
    /// a structural result is one place, apart from the scalar lane. The
    /// plain record holds no claim, so none is returned.
    pub(super) fn return_record(
        &mut self,
        source_root: PlaceId,
        source: SourceOrigin,
    ) -> Checked<()> {
        let no_normal_value = self.empty_owned_value(source_root);
        // Keep the actual structural expression. Its impossible owned value
        // supplies no normal result, whatever type the destination expects,
        // so this edge owes no normal-return guarantee or receiver value.
        // The checker reconstructs that classification from the real root.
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
            cleanup_actions: self.selected_temporary_cleanup(),
        })?;
        if no_normal_value {
            Ok(())
        } else {
            self.guarantee(edge, source)
        }
    }

    pub(super) fn return_unit(&mut self, source: SourceOrigin) -> Checked<()> {
        let edge = self.edge(Destination::Return, source)?;
        self.terminate(Terminator::ReturnUnit {
            edge,
            cleanup_actions: self.selected_temporary_cleanup(),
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
            Statement::Bind { value, .. } | Statement::Observe { value, .. } => {
                self.type_contains_reference(value.result)
            }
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
            | Statement::AssemblyAdjacent { source, .. }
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
                service,
                source,
                ..
            } => {
                use language_core::inline_assembly::AsmRegisterOperation;
                let kind = match (*operation, inputs.as_slice()) {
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
                        for input in inputs {
                            lowered.push(continuing!(self.scalar(input)));
                        }
                        let event = match (*operation, lowered.as_slice()) {
                            (AsmRegisterOperation::ProcessorHalt, []) => {
                                terminal_psi::RegisterAccessEvent::ProcessorHalt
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
                            (AsmRegisterOperation::ModelSpecificWrite, [index, value]) => {
                                terminal_psi::RegisterAccessEvent::ModelSpecificWrite {
                                    index: *index,
                                    value: *value,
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
                let id = self.operation_identity(*source);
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
            Statement::AssemblyAdjacent {
                slots,
                requires,
                source,
                label,
            } => {
                let next = self.block(*source);
                let mut arguments = Vec::with_capacity(slots.len());
                let mut parameters = Vec::with_capacity(slots.len());
                for &(slot, _) in slots {
                    let Some(Bound::Scalar(argument)) = *self.slot_mut(slot)? else {
                        return Err(crate::reject(
                            self.id,
                            *source,
                            "assembly edge carries an uninitialized register",
                        ));
                    };
                    let value_type = self.slot_type(slot)?;
                    let scalar = value_type
                        .scalar()
                        .ok_or_else(|| self.internal("non-scalar assembly register"))?;
                    let position = self.position(parameters.len())?;
                    let value = self.value(
                        scalar,
                        ValueOrigin::BlockParameter {
                            block: next,
                            position,
                        },
                    );
                    self.parameter(next, value, scalar)?;
                    self.qualify(value, value_type.qualification())?;
                    arguments.push(argument);
                    parameters.push(value);
                    *self.slot_mut(slot)? = Some(Bound::Scalar(value));
                }
                if !requires.is_empty() {
                    let predicates = requires
                        .iter()
                        .map(|predicate| {
                            canonical::substitute(
                                predicate,
                                &parameters,
                                &self.tables.values,
                                self.id,
                            )
                        })
                        .collect::<Checked<Vec<_>>>()?;
                    self.invariants.push(terminal_psi::ScalarBlockInvariant {
                        machine: self.id,
                        header: next,
                        predicate: canonical::conjunction(predicates, self.id)?,
                        arrivals: Vec::new(),
                    });
                    self.sources.predicate_establishments.push((
                        next,
                        terminal_check_tables::program::EstablishedCondition::AssemblyBlockEntry(
                            label.clone(),
                        ),
                    ));
                }
                self.draft()?.assembly_exit =
                    Some(terminal_psi::AssemblyExitConstraint::Adjacent {
                        target: next,
                        registers: slots.iter().map(|(_, view)| *view).collect(),
                    });
                self.jump(next, arguments, *source)?;
                self.enter(next);
                Ok(Reached::Value(()))
            }
            Statement::AssemblyRegister { slot } => {
                *self.slot_mut(*slot)? = Some(Bound::UninitializedRegister);
                Ok(Reached::Value(()))
            }
            Statement::AssemblyGraph {
                scratch_slots,
                hardware_registers,
                scalar_clause_slots,
                structural_clause_slots,
                result_type,
                blocks,
                source,
            } => self.lower_assembly_graph(
                scratch_slots,
                hardware_registers,
                scalar_clause_slots,
                structural_clause_slots,
                *result_type,
                blocks,
                *source,
            ),
            Statement::Bind { slot, value } => {
                // A loan or a write inside a branch may require this scalar
                // to live in storage. Later assignments update the same place.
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
                    Some(ValueType::Scalar(..) | ValueType::Rigid(_)) | None => {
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
                *self.slot_mut(*slot)? = Some(bound);
                Ok(Reached::Value(()))
            }
            Statement::Observe { slot, value } => self.observe(*slot, value),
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
                // effects.md: a proved non-returning call has no result to
                // discard. Use the actual once-only evaluation, including its
                // published contract, rather than predicting that from syntax
                // or treating an inhabited result as disposable.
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

    fn complete_value(&mut self, expression: &Expression) -> Checked<()> {
        // A block that completes the invocation runs its statements, then
        // completes with its value: a return, a terminal call or Unit. Its
        // locals end with the invocation, as the body's do.
        if let ExpressionKind::Block {
            statements, value, ..
        } = &expression.kind
        {
            for statement in statements {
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
            // The selected arm completes this invocation. Reuse the ordinary
            // match dispatch, then transfer/clean up that arm directly rather
            // than create a continuation after its recursive call.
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
        // An arm whose every path ends at a call that never returns is
        // complete there. Other values use their ordinary return transfer.
        match self.expression(expression)? {
            Reached::Ended(_) => Ok(()),
            Reached::Value(Value::Scalar(value)) => self.return_value(value, expression.source),
            Reached::Value(Value::Record(root)) => self.return_record(root, expression.source),
            Reached::Value(Value::Unit) => self.return_unit(expression.source),
        }
    }

    /// One branch decision on the path: the branch value equal to the Boolean
    /// its edge took.
    fn decision(&self, condition: ValueId, taken: bool) -> Checked<Proposition> {
        canonical::equal(
            ScalarTerm::Value {
                id: condition,
                scalar_type: ScalarType::Boolean,
            },
            ScalarTerm::Boolean(taken),
            self.id,
        )
    }

    /// The edge of a terminator with no normal successor, with the fate of
    /// each conserved obligation live on it. A crash abandons them
    /// (effects.md: "Crashes have explicit no-successor abandonment, not a
    /// missing cleanup list"), process exit abandons them
    /// (`Fate::Abandoned`), and a no-normal invocation consumes the loans
    /// it carries (`dispositions`, from `invoke_no_normal`).
    ///
    /// A `Loan` is the one conserved kind the subset mints. Every other
    /// loan was formed for one call that returned and ended when it did, so
    /// none but the ones in `dispositions` is live here. This lowering does
    /// not track which obligations of any other conserved kind are live, so
    /// one existing in the machine is refused rather than given a guessed
    /// fate.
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
            dispositions,
        });
        self.sources.edges.push(source.into());
        Ok(edge)
    }

    /// `crash Cause;`: one `CrashCoverage` obligation for this site and
    /// cause, then the no-successor terminator. Its frontier lower bound is
    /// empty because the subset holds no claims.
    fn crash(&mut self, cause: CrashCause, source: SourceOrigin) -> Checked<()> {
        // The site guard is the conjunction of the branch decisions before
        // the crash, each a value equal to a Boolean. Which case a dispatch
        // selected is not a value, so inside an arm the guard cannot be
        // exact and the crash is refused rather than given a wider guard.
        if !self.selected.is_empty() {
            return Err(refuse(
                self.id,
                self.current.map_or(Construct::Machine, Construct::Block),
                Unserved::Transition("crash in a case arm"),
            ));
        }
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

    /// Both outcomes carry the same sum type through the ordinary structural
    /// join. The discriminant and payloads are already evaluated SSA values.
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

    /// Continuing match arms supply one value to the same block telescope.
    /// Structural values use its ordinary ownership transfer; scalar values
    /// use its scalar lane. An arm that ends at a nonreturning call supplies
    /// no arrival, so it creates neither a result nor a cleanup successor.
    /// A `result_type` of `None` is a Unit match, whose arms all complete
    /// with Unit.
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
        self.join(
            arrivals,
            result_type,
            SourceOrigin::Unpositioned(Unpositioned::MatchJoin),
            before,
        )
    }

    /// Lower the selected leaves into the caller's continuation. A nested
    /// match in scalar or Unit tail position has the same continuation as
    /// its enclosing arm. Each leaf then delivers its value and its own
    /// reaching storage writes on one actual incoming edge.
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
                let result = lowering.arm(value, arrivals);
                arrivals.temporaries.truncate(outer);
                result
            },
        )? {
            arrivals.ended = Some(call);
        }
        // A final nonreturning arm can leave no current block even if an
        // earlier leaf continued. An enclosing case dispatch inspects this
        // state when retaining invalidations from its selected arm.
        if let Some(&(block, point, _)) = arrivals.values[first..].last() {
            self.current = Some(block);
            self.point = Some(point);
        }
        Ok(())
    }

    /// Evaluate the selector once and enter each authored arm with its exact
    /// case/decision facts. The caller owns whether that arm joins a value or
    /// completes the invocation; dispatch itself introduces no continuation.
    fn dispatch_match(
        &mut self,
        subjects: &[crate::body::MatchOperand],
        arms: &[(Selector, Expression)],
        default: Option<&Expression>,
        source: SourceOrigin,
        mut finish: impl FnMut(&mut Self, &Expression, &[PlaceId]) -> Checked<()>,
    ) -> Evaluation<()> {
        // A match the reader left without arms is over a sum whose every
        // case its type proves empty (`read_match_rows`): the tag dispatch
        // below eliminates each case, and refuses one that is not empty.
        let every_case_dropped = arms.is_empty()
            && default.is_none()
            && matches!(
                subjects,
                [subject] if matches!(subject.value.result, Some(ValueType::Record(..)))
            );
        if let [subject] = subjects
            && (every_case_dropped
                || arms
                    .iter()
                    .any(|(selector, _)| matches!(selector, Selector::Case(_))))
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

    /// Select a tag before touching its payload, then test that case's
    /// alternatives in authored order. Alternatives for other tags cannot
    /// match, so their tests are neither evaluated nor copied into this block.
    /// A failed predicate retains the subject and falls through; only the
    /// selected target transfers or retires it.
    fn case_decisions<'a, T: 'a>(
        &mut self,
        subject: &Expression,
        arms: impl IntoIterator<Item = (&'a CaseSelector, &'a T, SourceOrigin)>,
        default: Option<(&'a T, SourceOrigin)>,
        source: SourceOrigin,
        capture: Option<arena::Handle<crate::source_state::expression::CompletedValueCapture>>,
        mut finish: impl FnMut(&mut Self, &T, SourceOrigin, Option<PlaceId>) -> Checked<()>,
    ) -> Evaluation<()> {
        let arms = arms.into_iter().collect::<Vec<_>>();
        let mut indices = arms
            .iter()
            .map(|(selector, _, _)| (selector.case, None))
            .collect::<Vec<_>>();
        indices.sort_unstable_by_key(|(case, _)| *case);
        indices.dedup_by_key(|(case, _)| *case);
        let mut cases = Vec::with_capacity(indices.len());
        let mut groups: Vec<Vec<usize>> = Vec::with_capacity(indices.len());
        for (position, (selector, _, _)) in arms.iter().enumerate() {
            let slot = indices
                .binary_search_by_key(&selector.case, |(case, _)| *case)
                .expect("selected case is indexed");
            let group = *indices[slot].1.get_or_insert_with(|| {
                cases.push(selector.case);
                groups.push(Vec::new());
                groups.len() - 1
            });
            groups[group].push(position);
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
        for (group, (block, chosen)) in groups.iter().zip(blocks) {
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
                // Every false arrival reaches the same authored wildcard.
                // No payload parameter or ownership transfer crosses this
                // join: normal guards update the existing homes, and the
                // captured subject remains the same live storage.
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

    /// Scalar values and Boolean conditions retain their authored order and decisions. A pattern
    /// that ends control preserves any earlier completed arms through the
    /// caller's ordinary value-arrival or invocation-completion owner.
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
                    let Value::Scalar(condition) = self.strict(
                        Strict::Equal,
                        subject_type,
                        tested,
                        expected,
                        Some(ScalarType::Boolean),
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
                // The final test proves coverage on arrivals left by the
                // preceding decision. Record where those arrivals first
                // become impossible so the authored arm retains its warning.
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

    /// Establish each conjunct on the remaining arrivals before inspecting
    /// the next one, including payload reads that require a selected case.
    fn establish_final_guard(&mut self, guard: &Expression) -> Evaluation<()> {
        for test in logical_operands(guard, true) {
            let condition = continuing!(self.scalar(test));
            self.establish_final_test(condition, test.source)?;
            self.path.push(self.decision(condition, true)?);
        }
        Ok(Reached::Value(()))
    }

    /// Prove the final Boolean test on its incoming edge. A value pattern's
    /// test is the equality result, whose carrier can differ from the pattern's.
    fn establish_final_test(&mut self, condition: ValueId, source: SourceOrigin) -> Checked<()> {
        let Some(row) = self.tables.values.get(condition) else {
            return Err(self.internal("final dispatch test has no value"));
        };
        if row.rigid.is_some() || row.scalar_type != ScalarType::Boolean {
            return Err(self.internal("a final dispatch guard without a Boolean result"));
        }
        let qualification = self.declared_qualification(condition)?;
        let formal = ValueId::new(1).expect("first scalar formal");
        self.establish_predicates(
            condition,
            ScalarType::Boolean,
            qualification,
            &[self.decision(formal, true)?],
            &[],
            Some(&terminal_check_tables::program::EstablishedCondition::DispatchCoverage),
            source,
        )?;
        Ok(())
    }

    /// Records an authored arm's entry and the decision point preceding it.
    /// A shared wildcard may have several arrivals from that dispatch; the
    /// checker compares facts before the decision and at the joined entry.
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

    /// One arm of a value-position `match`, lowered in the open block: its
    /// value and where it arrives from, or the call at which it ended.
    fn arm(&mut self, value: &Expression, arrivals: &mut Arrivals) -> Checked<()> {
        // A structural result has an ownership transfer of its own.
        // Scalar and Unit results can go directly to the enclosing join.
        let mut value = value;
        if matches!(value.result, None | Some(ValueType::Scalar(..))) {
            while let ExpressionKind::Block {
                statements,
                value: Some(tail),
            } = &value.kind
            {
                for statement in statements {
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
                // This leaf completed every enclosing tail match. Retire its
                // computed subjects from the innermost to the outermost, on
                // their own normal edges, before observing shared storage.
                for &(home, source) in arrivals.temporaries.iter().rev() {
                    self.retire_homes(&[home], source)?;
                }
                let block = self.current()?;
                if !self.tables.mutable_omission_constructions.is_empty() {
                    // A block may bind an existing owner under another name.
                    // Only storage introduced after the split can end here.
                    let start = self.tables.omission_scope_exits.len();
                    for bound in self.slots.iter().flatten() {
                        if let Bound::Record(place) = bound
                            && place.get() > arrivals.outer_roots as u64
                            && !self.tables.omission_scope_exits[start..].contains(&(block, *place))
                        {
                            self.tables.omission_scope_exits.push((block, *place));
                        }
                    }
                }
                arrivals.values.push((block, self.here()?, value));
            }
            Reached::Ended(call) => arrivals.ended = Some(call),
        }
        Ok(())
    }

    /// Each returning match arm passes its result into this block. A Unit
    /// match has no result parameter. An immediate read of storage written
    /// in the arms can pass another scalar value into the join. Nonreturning
    /// arms end at their call, and a match with no returning arm has no join.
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
                let result = self.value(
                    scalar_type,
                    ValueOrigin::BlockParameter {
                        block: join,
                        position: 0,
                    },
                );
                self.parameter(join, result, scalar_type)?;
                Value::Scalar(result)
            }
            Some(ValueType::Record(record, qualification, _)) => {
                let (place, _) = self.root(
                    semantic_vocabulary::StructuralPlaceKind::BlockParameter {
                        block: join,
                        position: 0,
                    },
                    record,
                )?;
                // Every arm delivers the match's one type, domains included;
                // the checker holds each arrival to them.
                let (qualifications, projected_qualifications) =
                    self.memberships(record, qualification)?;
                let parameter = StructuralParameterDeclaration {
                    place,
                    position: 0,
                    structural_type: record,
                    multiplicity: self.records.multiplicity(record, self.id)?,
                    access: StructuralAccess::Owned,
                    qualifications,
                    projected_qualifications,
                    additional_input_qualifications: Vec::new(),
                };
                let id = self.id;
                self.blocks
                    .get_mut(join)
                    .ok_or(Refusal {
                        reason: RefusalReason::ForeignIdentity,
                        site: terminal_check_tables::RefusalSite::Machine(
                            id,
                            Construct::Block(join),
                        ),
                        source_span: None,
                        detail: String::from("a match join is past its function"),
                        obligation: None,
                    })?
                    .structural_parameters
                    .push(parameter);
                // Name what the joined value holds at the join, so the
                // checker relates each of its leaves, such as a view's
                // length, to what every arm delivered (`joins::infer`). A
                // copy of the joined value into a local, which an affine
                // view needs, then reads those names rather than an
                // arrival-dependent producer.
                let named = self.exact_root(place)?;
                self.name_contents(named, ValueType::record(record))?;
                Value::Record(place)
            }
            Some(ValueType::Rigid(_)) => {
                return Err(self.internal("a rigid match result has no established join"));
            }
        };
        let join_reads = JoinReads::new(
            join,
            before,
            self.writes.len(),
            arrivals.values.iter().map(|&(block, _, _)| block),
        );
        for (block, point, value) in arrivals.values {
            self.current = Some(block);
            self.point = Some(point);
            let (scalars, structures) = match (&result, value) {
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
            self.jump_with_structural(join, scalars, structures, source)?;
        }
        self.enter(join);
        self.join_reads = join_reads;
        Ok(Reached::Value(result))
    }

    /// Prove a cast's conditions before continuing in a block that records
    /// them. Domain addition and exact carrier conversion share this step;
    /// the block parameter keeps the operand's existing value. control_flow.md:
    /// "Every arrival proves the predicate under simultaneous
    /// destination-parameter to actual-argument substitution, before
    /// destination hypotheses become available." The edge is therefore
    /// where the cast's obligation is owed (domains.md: "Has predicates |
    /// Prove them for this value."), and the block is where the result is
    /// known to satisfy them. Nothing is computed: the parameter is the
    /// operand's value.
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
        // A predicate-free qualification removal or arithmetic-policy change
        // passes the same value without adding a domain predicate or issuance
        // obligation. Keep it in ordinary join scope so the dominating
        // operand's facts remain available at the result.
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
        if !predicate.is_empty() || !preserves_value_scope {
            self.invariants.push(terminal_psi::ScalarBlockInvariant {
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
        self.control_scalar_uses.push((scalar_type, original));
        self.control_scalar_uses.push((scalar_type, qualification));
        // A logical predicate needs an ordinary same-value edge. Publish a
        // membership coercion only when the declared membership set changes.
        if sets_differ {
            self.coercions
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

    fn declared_qualification(&self, value: ValueId) -> Checked<crate::body::Qualification> {
        self.value_qualifications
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
                detail: String::from("block is past the end of this machine"),
                obligation: None,
            })?
            .parameters
            .push(declaration(value, scalar_type));
        Ok(())
    }

    /// A chain of one connective shares its result join. Each short-circuit
    /// edge passes the deciding operand, so the continuing edge retains its
    /// guard facts until the next operand is evaluated.
    pub(super) fn short_circuit(
        &mut self,
        conjunction: bool,
        left: &Expression,
        right: &Expression,
    ) -> Evaluation<Value> {
        let mut operands =
            logical_operands(left, conjunction).chain(logical_operands(right, conjunction));
        let first = operands
            .next()
            .expect("a binary connective has a left operand");
        let mut decided = continuing!(self.scalar(first));
        let mut decision_source = first.source;
        let mut operand = operands
            .next()
            .expect("a binary connective has a right operand");
        let mut evaluate_right =
            self.block(SourceOrigin::Unpositioned(Unpositioned::ShortCircuitRight));
        let join = self.block(SourceOrigin::Unpositioned(Unpositioned::ShortCircuitJoin));
        let result = self.value(
            ScalarType::Boolean,
            ValueOrigin::BlockParameter {
                block: join,
                position: 0,
            },
        );
        self.parameter(join, result, ScalarType::Boolean)?;
        loop {
            let continuing = (evaluate_right, Vec::new());
            let short = (join, vec![decided]);
            let (when_true, when_false) = if conjunction {
                (continuing, short)
            } else {
                (short, continuing)
            };
            self.branch(decided, when_true, when_false, decision_source)?;
            self.enter(evaluate_right);
            // A nonreturning operand ends only its continuing path.
            let Reached::Value(value) = self.scalar(operand)? else {
                break;
            };
            let Some(next) = operands.next() else {
                self.jump(
                    join,
                    vec![value],
                    SourceOrigin::Unpositioned(Unpositioned::ShortCircuitJoin),
                )?;
                break;
            };
            decided = value;
            decision_source = operand.source;
            operand = next;
            evaluate_right =
                self.block(SourceOrigin::Unpositioned(Unpositioned::ShortCircuitRight));
        }
        self.enter(join);
        Ok(Reached::Value(Value::Scalar(result)))
    }
}

/// Visit the operands of one connective in source order. Other connectives
/// are values in this chain and retain their own short-circuit evaluation.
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

/// The arms of a value-position `match` lowered so far: for each that
/// arrives, its open block, program point and value; and the last call at
/// which an arm ended instead.
#[derive(Default)]
struct Arrivals {
    outer_roots: usize,
    /// Computed subjects whose selected arms are being evaluated.
    temporaries: Vec<(PlaceId, SourceOrigin)>,
    values: Vec<(BlockId, ProgramPoint, Value)>,
    ended: Option<SourceOrigin>,
}
