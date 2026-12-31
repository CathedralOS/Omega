// Executable control-flow walker for `Analysis` that charges schedule units,
// cuts each machine's single cycle at its header, and validates backedge transfers.

use super::{
    Analysis, Attribution, Bound, CallStep, Facts, Failure, Frame, InputOrigin, Number, Paths,
    SCHEDULE, Traversal, inputs,
};
use semantic_vocabulary::{BlockId, EdgeId, InvocationSite, MachineId, ValueId};
use terminal_psi::{Block, OperationKind, TerminalAffineCleanupAction, Terminator};

impl Analysis<'_> {
    fn call(
        &mut self,
        target: MachineId,
        site: InvocationSite,
        arguments: &[ValueId],
        views: &[terminal_psi::StructuralArgument],
        facts: &Facts,
        depth: usize,
    ) -> Result<Paths, Failure> {
        self.fuel.pay(1 + arguments.len())?;
        self.fuel.pay(views.len())?;
        let previous_steps = self.call_steps.len();
        self.call_steps.push(CallStep {
            site,
            callee: self.entry_identity(target),
        });
        let actuals: Vec<_> = arguments.iter().map(|id| facts.get(*id).cloned()).collect();
        let lengths: Vec<_> = views
            .iter()
            .map(|view| facts.lengths.argument(view))
            .collect();
        let result = self.invoke(target, &actuals, &lengths, depth + 1)?;
        if matches!(site, InvocationSite::Cleanup { .. }) {
            let cleanup_site = self.current_call_site();
            self.record_attribution(Attribution::CleanupCall { site: cleanup_site });
        }
        self.call_steps.truncate(previous_steps);
        Ok(result)
    }

    fn cleanup(
        &mut self,
        edge: EdgeId,
        actions: &[TerminalAffineCleanupAction],
        facts: &Facts,
        depth: usize,
    ) -> Result<Paths, Failure> {
        let mut paths = Paths::charge(0);
        for (ordinal, action) in actions.iter().enumerate() {
            self.fuel.pay(1)?;
            if let Some(target) = action.invoked_machine() {
                let call = self.call(
                    target,
                    InvocationSite::Cleanup {
                        edge,
                        action_ordinal: u32::try_from(ordinal).map_err(|_| Failure::Limit)?,
                    },
                    &[],
                    &[],
                    facts,
                    depth,
                )?;
                paths = paths.then(call)?;
                if paths.normal.is_none() {
                    break;
                }
            }
        }
        Ok(paths)
    }

    pub(super) fn walk(
        &mut self,
        frame: &mut Frame<'_>,
        id: BlockId,
        mut facts: Facts,
        depth: usize,
        repeat: bool,
    ) -> Result<Paths, Failure> {
        if depth > self.depth_limit {
            return Err(Failure::Depth);
        }
        self.fuel.pay(1)?;
        let machine = frame.machine;
        let block = machine
            .block(&id)
            .ok_or(Failure::Unsupported("missing block"))?;
        if frame.header == Some(id) {
            // Re-entering the active header is valid only along the guard's
            // continuing branch, and only if every unsigned scalar and tracked
            // view length satisfies its loop-transfer invariant.
            let cycle = frame
                .traversal
                .as_ref()
                .filter(|_| repeat)
                .ok_or(Failure::Unsupported("unverified loop guard"))?;
            cycle.check_transfer(block, &facts)?;
            facts.lengths.check(&frame.header_lengths)?;
            return Ok(Paths {
                back: Some(Bound::units(0)),
                ..Paths::default()
            });
        }
        let slot = usize::try_from(id.get() - 1).map_err(|_| Failure::Limit)?;
        if let Some(Some(summary)) = frame.suffixes.get(slot) {
            return Ok(summary.clone());
        }
        let initial_serial = self.serial;
        if frame.header.is_none() {
            self.fuel.pay(frame.cycle.len())?;
        }
        let starts_cycle = frame.header.is_none() && frame.cycle.contains(&id);
        if starts_cycle {
            frame.header = Some(id);
            frame.header_lengths = facts.lengths.snapshot(&mut self.fuel)?;
            for parameter in &block.parameters {
                if !inputs::unsigned(parameter) {
                    continue;
                }
                let mut number = facts.get(parameter.id).cloned().unwrap_or_else(|| {
                    Number::new(Bound::unresolved(
                        InputOrigin::UnresolvedBlockValue {
                            machine: machine.id,
                            value: parameter.id,
                        },
                        None,
                    ))
                });
                number.mark_header(parameter.id);
                facts.set(parameter.id, Some(number), &mut self.fuel)?;
            }
        }
        // We refuse compound headers because evaluating calls or arbitrary
        // derived expressions with first-pass bindings would mischarge later
        // iterations; attach a best-effort nested estimate before failing.
        if starts_cycle
            && !block.operations.iter().all(|operation| {
                matches!(
                    operation.kind,
                    OperationKind::IntegerConstant { .. }
                        | OperationKind::ExactIntegerSubtract { .. }
                        | OperationKind::IntegerEqual { .. }
                        | OperationKind::IntegerLessThan { .. }
                        | OperationKind::ByteSequenceLength { .. }
                        | OperationKind::ElementViewLength { .. }
                        | OperationKind::FixedArrayLength { .. }
                )
            })
        {
            self.estimate_nested(frame)?;
            return Err(Failure::Unsupported(
                "no quantitative iteration bound for compound header",
            ));
        }
        let mut paths = Paths::charge(0);
        for operation in &block.operations {
            self.fuel.pay(1)?;
            let kind = &operation.kind;
            paths = paths.then(Paths::charge(SCHEDULE.operation_units(kind)))?;
            if let Some(call) = operation.module_invocation() {
                paths = paths.then(self.call(
                    call.callee,
                    InvocationSite::Operation(operation.id),
                    call.arguments,
                    call.structural_arguments,
                    &facts,
                    depth,
                )?)?;
                if paths.normal.is_none() {
                    return Ok(paths);
                }
            } else {
                match kind {
                    OperationKind::BoundaryCall { boundary, .. } => {
                        let site = format!("op {} boundary {}", operation.id.get(), boundary.get());
                        if self
                            .module
                            .boundary_machine(*boundary)
                            .and_then(|boundary| boundary.declaration.as_ref())
                            .is_some_and(|declaration| {
                                declaration.source.published_may_block
                                    || declaration.source.published_may_suspend
                            })
                        {
                            return Err(Failure::External(site));
                        }
                        return Err(Failure::MissingSummary(site));
                    }
                    OperationKind::CallMachine { .. } => {
                        return Err(Failure::Unsupported("indirect call"));
                    }
                    OperationKind::CpuSupports { .. }
                    | OperationKind::ActivateTaskRegister { .. }
                    | OperationKind::PackedIntegerUnary { .. }
                    | OperationKind::PackedIntegerBinary { .. }
                    | OperationKind::PackedIntegerTernary { .. }
                    | OperationKind::PackedFloatUnary { .. }
                    | OperationKind::PackedFloatBinary { .. }
                    | OperationKind::PackedFloatTernary { .. }
                    | OperationKind::ReadTaskRegister { .. }
                    | OperationKind::ReloadSegmentDescriptors { .. }
                    | OperationKind::ReadSegmentSelector { .. }
                    | OperationKind::ReadScalarApplication { .. }
                    | OperationKind::EstablishNativeCodeLayout { .. }
                    | OperationKind::MachineAddress { .. }
                    | OperationKind::BorrowAt { .. }
                    | OperationKind::UpgradeMutability { .. }
                    | OperationKind::StorageAddress { .. }
                    | OperationKind::StorageAlignment { .. }
                    | OperationKind::FixedArrayLength { .. }
                    | OperationKind::GlobalDescriptorTable { .. }
                    | OperationKind::FxState { .. }
                    | OperationKind::EstablishAccessReference { .. }
                    | OperationKind::EstablishReference { .. }
                    | OperationKind::ReleaseReference { .. }
                    | OperationKind::EstablishScalarArray { .. }
                    | OperationKind::EstablishActivationClaim { .. }
                    | OperationKind::ReleaseActivationClaim { .. }
                    | OperationKind::SplitActivationClaim { .. }
                    | OperationKind::MergeActivationClaim { .. }
                    | OperationKind::EstablishStructuralArray { .. }
                    | OperationKind::EstablishZeroedStructural { .. }
                    | OperationKind::EstablishStructuralLocal { .. }
                    | OperationKind::EstablishPrimitiveLocal { .. }
                    | OperationKind::PrimitiveScalarRead { .. }
                    | OperationKind::StructuralByteSequenceFieldLength { .. }
                    | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                    | OperationKind::WriteOnlyPrimitiveStore { .. }
                    | OperationKind::ByteSequenceStore { .. }
                    | OperationKind::StructuralByteSequenceFieldStore { .. }
                    | OperationKind::StructuralByteViewFieldStore { .. }
                    | OperationKind::StructuralByteSequenceFieldRead { .. }
                    | OperationKind::StructuralScalarFieldStore { .. }
                    | OperationKind::MoveStructuralField { .. }
                    | OperationKind::StoreStructuralField { .. }
                    | OperationKind::EstablishScalarCase { .. }
                    | OperationKind::EstablishStructuralCase { .. }
                    | OperationKind::StructuralCaseMembership { .. }
                    | OperationKind::MoveStructuralValue { .. }
                    | OperationKind::DecomposeStructuralValue { .. }
                    | OperationKind::TransformContent { .. }
                    | OperationKind::StructuralLeafCopy { .. }
                    | OperationKind::StructuralCaseLeafCopy { .. }
                    | OperationKind::EstablishByteSequenceConcatenation { .. }
                    | OperationKind::EstablishByteSequenceLiteral { .. }
                    | OperationKind::ByteSequenceLength { .. }
                    | OperationKind::ByteSequenceRead { .. }
                    | OperationKind::ByteSequenceWrite { .. }
                    | OperationKind::ByteSequenceSubslice { .. }
                    | OperationKind::ByteSequencePredicate { .. }
                    | OperationKind::ByteSequenceEqual { .. }
                    | OperationKind::EstablishElementView { .. }
                    | OperationKind::EstablishMutableElementView { .. }
                    | OperationKind::ElementViewLength { .. }
                    | OperationKind::ElementViewRead { .. }
                    | OperationKind::ElementViewSubslice { .. }
                    | OperationKind::ElementViewFixedArray { .. }
                    | OperationKind::ElementViewWrite { .. }
                    | OperationKind::EstablishTrivialAffineLocal { .. }
                    | OperationKind::EstablishRecord { .. }
                    | OperationKind::SelectMachine { .. }
                    | OperationKind::Call { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::CallStructuralWithScalarArguments { .. }
                    | OperationKind::PortWrite { .. }
                    | OperationKind::RegisterAccess { .. }
                    | OperationKind::IntegerConstant { .. }
                    | OperationKind::BooleanConstant { .. }
                    | OperationKind::IeeeFloatConstant { .. }
                    | OperationKind::FloatResultPolicy { .. }
                    | OperationKind::IeeeFloatCompare { .. }
                    | OperationKind::ScalarRepresentationView { .. }
                    | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | OperationKind::ScalarStructuralField { .. }
                    | OperationKind::BooleanNot { .. }
                    | OperationKind::BooleanEqual { .. }
                    | OperationKind::IntegerEqual { .. }
                    | OperationKind::IntegerLessThan { .. }
                    | OperationKind::IntegerLessOrEqual { .. }
                    | OperationKind::IntegerBitwiseNot { .. }
                    | OperationKind::IntegerBitOp { .. }
                    | OperationKind::IntegerWiden { .. }
                    | OperationKind::IntegerExactCast { .. }
                    | OperationKind::IntegerBitwiseAnd { .. }
                    | OperationKind::IntegerBitwiseOr { .. }
                    | OperationKind::IntegerBitwiseXor { .. }
                    | OperationKind::WrappingIntegerShiftLeft { .. }
                    | OperationKind::WrappingIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerShiftLeft { .. }
                    | OperationKind::ExactIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerAdd { .. }
                    | OperationKind::ExactIntegerSubtract { .. }
                    | OperationKind::ExactIntegerMultiply { .. }
                    | OperationKind::ExactIntegerDivide { .. }
                    | OperationKind::ExactIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerDivide { .. }
                    | OperationKind::WrappingIntegerRemainder { .. }
                    | OperationKind::SaturatingIntegerDivide { .. }
                    | OperationKind::SaturatingIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerAdd { .. }
                    | OperationKind::SaturatingIntegerAdd { .. }
                    | OperationKind::WrappingIntegerSubtract { .. }
                    | OperationKind::SaturatingIntegerSubtract { .. }
                    | OperationKind::WrappingIntegerMultiply { .. }
                    | OperationKind::SaturatingIntegerMultiply { .. }
                    | OperationKind::TrappingInteger { .. }
                    | OperationKind::AtomicAccess { .. }
                    | OperationKind::ScalarSelect { .. }
                    | OperationKind::ScalarClassify { .. }
                    | OperationKind::ScalarDeclassify { .. }
                    | OperationKind::ReclassifyStorage { .. }
                    | OperationKind::AtomicFence { .. } => {}
                }
            }
            facts.lengths.observe(operation, &mut self.fuel)?;
            if let Some(value) = operation.result.as_scalar() {
                // A rank such as end - position is charged like any other
                // operation. Its initial value is not a loop invariant.
                let known =
                    if starts_cycle && matches!(kind, OperationKind::ExactIntegerSubtract { .. }) {
                        None
                    } else {
                        facts.observe(self.module, machine, operation, frame.traversal.as_ref())
                    };
                facts.set(value.id, known, &mut self.fuel)?;
            }
        }
        if starts_cycle {
            self.serial += 1;
            let traversal =
                Traversal::recognize(block, &facts, self.serial).ok_or(Failure::Unsupported(
                    "no quantitative iteration bound (termination alone is insufficient)",
                ))?;
            if traversal.step == 1 {
                // On a count-up loop (`counter < extent`), the initial header
                // value does not bound later iterations; clear it here and
                // tighten to `extent - 1` only on the continuing branch below.
                let mut index = Number::new(Bound::unresolved(
                    InputOrigin::UnresolvedBlockValue {
                        machine: machine.id,
                        value: traversal.counter,
                    },
                    None,
                ));
                index.transfer = Some((traversal.counter, 0));
                facts.set(traversal.counter, Some(index), &mut self.fuel)?;
            }
            self.describe(&traversal, id)?;
            frame.traversal = Some(traversal);
        }
        let terminator = &block.terminator;
        paths = paths.then(Paths::charge(SCHEDULE.terminator_units(terminator)))?;
        let tail = match terminator {
            Terminator::Return {
                edge,
                cleanup_actions,
                ..
            }
            | Terminator::ReturnUnit {
                edge,
                cleanup_actions,
            }
            | Terminator::ReturnStructural {
                edge,
                cleanup_actions,
                ..
            } => self.cleanup(*edge, cleanup_actions, &facts, depth)?,
            Terminator::Crash { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::PrivilegeExit { .. } => Paths {
                stopped: Some(Bound::units(0)),
                ..Paths::default()
            },
            Terminator::InvokeNoNormal {
                edge,
                callee,
                arguments,
                structural_arguments,
                ..
            } => {
                let cost = self
                    .call(
                        *callee,
                        InvocationSite::InvokeNoNormal(*edge),
                        arguments,
                        structural_arguments,
                        &facts,
                        depth,
                    )?
                    .total()?;
                Paths {
                    stopped: Some(cost),
                    ..Paths::default()
                }
            }
            Terminator::ExternalCompletion { edge, boundary, .. } => {
                return Err(Failure::MissingSummary(format!(
                    "edge {} boundary {}",
                    edge.get(),
                    boundary.get()
                )));
            }
            Terminator::Jump { .. }
            | Terminator::Conditional { .. }
            | Terminator::StructuralCase { .. } => {
                self.successors(frame, block, &facts, depth, repeat)?
            }
        };
        paths = paths.then(tail)?;
        if starts_cycle {
            frame.header = None;
            frame.header_lengths.clear();
            let traversal = frame
                .traversal
                .take()
                .ok_or(Failure::Unsupported("missing traversal"))?;
            paths = paths.finish(&traversal.count)?;
        }
        // :TraversalSerial — never reuse a suffix that derived a count from
        // this path's bindings, even if another path happens to share a maximum.
        if frame.cycle.is_empty()
            && self.serial == initial_serial
            && let Some(slot) = frame.suffixes.get_mut(slot)
        {
            *slot = Some(paths.clone());
        }
        Ok(paths)
    }

    fn successors(
        &mut self,
        frame: &mut Frame<'_>,
        block: &Block,
        facts: &Facts,
        depth: usize,
        repeat: bool,
    ) -> Result<Paths, Failure> {
        let terminator = &block.terminator;
        let mut alternatives = Paths::default();
        for ((edge, target, views), (_, actions)) in terminator
            .successor_edge_transfers()
            .zip(terminator.cleanup_rosters())
        {
            self.fuel.pay(1)?;
            let arguments: &[ValueId] = match terminator {
                Terminator::Jump { arguments, .. } => arguments,
                Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    if edge == when_true.edge {
                        &when_true.arguments
                    } else {
                        &when_false.arguments
                    }
                }
                Terminator::EliminateEmpty { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. }
                | Terminator::PrivilegeExit { .. } => &[],
            };
            let mut continuing = repeat;
            let header = frame.header == Some(block.id);
            if header
                && let Some(cycle) = &frame.traversal
                && let Terminator::Conditional { when_true, .. } = terminator
            {
                continuing = (edge == when_true.edge) == cycle.repeat_on_true;
                if continuing {
                    // A zero-iteration bound proves the continuing branch is
                    // unreachable, so skip walking the body instead of charging it.
                    if cycle.count.maximum == Some(0) {
                        continue;
                    }
                    self.loops.push((cycle.serial, cycle.count.clone()));
                }
            }
            let mut path = self.cleanup(edge, actions, facts, depth)?;
            if path.normal.is_some() {
                let mut next = facts.fork(&mut self.fuel)?;
                if header
                    && continuing
                    && let Some(cycle) = &frame.traversal
                    && cycle.step == 1
                {
                    let mut index = Number::new(cycle.count.reduced());
                    index.transfer = Some((cycle.counter, 0));
                    next.set(cycle.counter, Some(index), &mut self.fuel)?;
                }
                let destination = frame
                    .machine
                    .block(&target)
                    .ok_or(Failure::Unsupported("missing successor"))?;
                self.fuel.pay(views.len())?;
                let lengths: Vec<_> = views
                    .iter()
                    .map(|view| facts.lengths.argument(view))
                    .collect();
                for view in views {
                    if view.access != terminal_psi::StructuralAccess::SharedBorrow {
                        next.lengths.invalidate(view.place, &mut self.fuel)?;
                    }
                }
                next.lengths.bind(
                    &destination.structural_parameters,
                    super::views::Bindings::Transfer(&lengths),
                    &mut self.fuel,
                )?;
                self.fuel.pay(destination.parameters.len())?;
                for (index, parameter) in destination.parameters.iter().enumerate() {
                    let actual = arguments
                        .get(index)
                        .and_then(|id| facts.get(*id))
                        .cloned()
                        .map(|mut number| {
                            if header
                                && continuing
                                && let Some(cycle) = &frame.traversal
                                && cycle.step == 1
                                && number.transfer == Some((cycle.counter, 0))
                            {
                                number.bound = cycle.count.reduced();
                            }
                            number
                        });
                    next.set(parameter.id, actual, &mut self.fuel)?;
                }
                path = path.then(self.walk(frame, target, next, depth + 1, continuing)?)?;
            }
            if header && continuing {
                self.loops.pop();
            }
            alternatives = alternatives.choice(path)?;
        }
        Ok(alternatives)
    }
}

#[cfg(test)]
mod tests {
    use crate::complexity::analyze;
    use semantic_vocabulary::{
        BlockId, ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId,
        ObligationId, OperationId, PlaceId, ScalarType, StructuralPlaceKind, StructuralTypeId,
        ValueId,
    };
    use terminal_psi::{
        Block, ByteSequenceCarrier, MachineContract, Operation, OperationKind, OperationResult,
        RegisterTargetApplicability, StructuralAccess, StructuralArgument, StructuralMultiplicity,
        StructuralPlaceDeclaration, StructuralTypeDeclaration, StructuralTypeShape, SuccessorEdge,
        TerminalMachine, TerminalMachineResult, TerminalModule, Terminator, ValueDeclaration,
    };

    fn u64_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn val_decl(id: u64, scalar_type: ScalarType) -> ValueDeclaration {
        ValueDeclaration {
            id: ValueId::new(id).unwrap(),
            scalar_type,
            qualifications: Default::default(),
            secrecy: Default::default(),
        }
    }

    fn op(id: u64, result: OperationResult, kind: OperationKind) -> Operation {
        Operation::unsuspended(OperationId::new(id).unwrap(), result, kind)
    }

    fn edge(id: u64, target: u64, arguments: Vec<ValueId>) -> SuccessorEdge {
        SuccessorEdge {
            edge: EdgeId::new(id).unwrap(),
            target: BlockId::new(target).unwrap(),
            arguments: arguments.into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            cleanup_actions: Vec::new().into(),
        }
    }

    fn build_loop_module(
        initial_bytes: &[u8],
        pre_loop_op: Option<Operation>,
        body_extra_op: Option<Operation>,
        entry_structural_transfer: Vec<StructuralArgument>,
    ) -> TerminalModule {
        let machine_id = MachineId::new(1).unwrap();
        let seq = PlaceId::new(1).unwrap();
        let other = PlaceId::new(2).unwrap();
        let zero_val = ValueId::new(1).unwrap();
        let counter_val = ValueId::new(2).unwrap();
        let len_val = ValueId::new(3).unwrap();
        let cond_val = ValueId::new(4).unwrap();
        let one_val = ValueId::new(5).unwrap();
        let next_counter_val = ValueId::new(6).unwrap();

        let mut entry_ops = vec![
            op(
                1,
                OperationResult::Unit,
                OperationKind::EstablishByteSequenceLiteral {
                    destination: seq,
                    bytes: initial_bytes.to_vec(),
                    qualifications: Vec::new(),
                },
            ),
            op(
                2,
                OperationResult::Scalar(val_decl(1, u64_type())),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(0),
                },
            ),
        ];
        if let Some(extra) = pre_loop_op {
            entry_ops.push(extra);
        }
        let mut entry = Block::plain(
            BlockId::new(1).unwrap(),
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(1).unwrap(),
                target: BlockId::new(2).unwrap(),
                arguments: vec![zero_val].into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: entry_structural_transfer.into(),
                cleanup_actions: Vec::new().into(),
            },
        );
        entry.operations = entry_ops.into();

        let mut header = Block::plain(
            BlockId::new(2).unwrap(),
            vec![val_decl(2, u64_type())],
            Terminator::Conditional {
                condition: cond_val,
                when_true: edge(2, 3, Vec::new()).into(),
                when_false: edge(3, 4, Vec::new()).into(),
            },
        );
        header.operations = vec![
            op(
                10,
                OperationResult::Scalar(val_decl(3, u64_type())),
                OperationKind::ByteSequenceLength {
                    source: StructuralArgument::whole(seq, StructuralAccess::SharedBorrow),
                },
            ),
            op(
                11,
                OperationResult::Scalar(val_decl(
                    4,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                )),
                OperationKind::IntegerLessThan {
                    left: counter_val,
                    right: len_val,
                },
            ),
        ]
        .into();

        let mut body_ops = Vec::new();
        if let Some(extra) = body_extra_op {
            body_ops.push(extra);
        }
        body_ops.push(op(
            21,
            OperationResult::Scalar(val_decl(5, u64_type())),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(1),
            },
        ));
        body_ops.push(op(
            22,
            OperationResult::Scalar(val_decl(6, u64_type())),
            OperationKind::ExactIntegerAdd {
                left: counter_val,
                right: one_val,
                obligation: ObligationId::new(1).unwrap(),
            },
        ));
        let mut body = Block::plain(
            BlockId::new(3).unwrap(),
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(4).unwrap(),
                target: BlockId::new(2).unwrap(),
                arguments: vec![next_counter_val].into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: Vec::new().into(),
            },
        );
        body.operations = body_ops.into();

        let exit = Block::plain(
            BlockId::new(4).unwrap(),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(5).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        );

        let seq_type = StructuralTypeId::new(1).unwrap();
        let machine = TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: machine_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![StructuralPlaceDeclaration {
                id: seq,
                kind: StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(1).unwrap(),
                    structural_type: seq_type,
                },
            }]
            .into(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: BlockId::new(1).unwrap(),
            blocks: vec![entry, header, body, exit].into(),
            contract: MachineContract {
                id: ContractId::new(1).unwrap(),
                declaration: None,
                selected_application: Default::default(),
                parameters: Vec::new(),
                parameter_order: Vec::new(),
                structural_parameters: Vec::new(),
                result: TerminalMachineResult::Unit,
                result_lifetimes: None,
                entry_claims: Vec::new(),
                declared_service_reach: None,
                declared_synchronous_entries: None,
                declared_crash_routes: None,
                declared_suspension: None,
                declared_blocking: None,
                declared_must_suspend: false,
                declared_must_block: false,
                declared_must_crash: false,
                published_may_suspend: false,
                published_may_block: false,
                closed_reach_application: Default::default(),
                published_service_ceiling: Vec::new(),
                published_synchronous_entries: Vec::new(),
                published_writes: None,
                termination: semantic_vocabulary::Termination::NoGuarantee,
                content_entry_claims: Vec::new(),
                crash_routes: Vec::new(),
                erased_scalar_formals: Vec::new(),
                erased_proof_formals: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                termination_premises: Vec::new(),
                requires: Vec::new(),
                source_checked_requires: Vec::new(),
                ensures: Vec::new(),
                outcome_specific_ensures: Vec::new(),
            },
        };
        let mut module = TerminalModule::for_entry(machine_id);
        let _ = other;
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: seq_type,
                identity: Default::default(),
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned {
                    capacity: 16,
                }),
                scalar_restriction: None,
                requires: Vec::new(),
            });
        module.machines.push(machine);
        module
    }

    #[test]
    fn loop_over_local_literal_preserves_complete_bound_on_in_place_byte_write_and_rejects_store() {
        let seq = PlaceId::new(1).unwrap();
        let other = PlaceId::new(2).unwrap();

        // Positive: in-place ByteSequenceWrite keeps the 2-byte literal length invariant.
        let in_place = build_loop_module(
            b"ab",
            None,
            Some(op(
                20,
                OperationResult::Unit,
                OperationKind::ByteSequenceWrite {
                    destination: StructuralArgument::whole(seq, StructuralAccess::MutableBorrow),
                    index: ValueId::new(2).unwrap(),
                    value: ValueId::new(2).unwrap(),
                    length: ValueId::new(3).unwrap(),
                    obligation: ObligationId::new(1).unwrap(),
                },
            )),
            Vec::new(),
        );
        let ok_report = analyze(&in_place, None, None);
        assert_eq!(ok_report.review_against(&ok_report), None);
        assert!(
            ok_report.text().contains("maximum 2"),
            "{}",
            ok_report.text()
        );

        // Negative: ByteSequenceStore on a dominating local inside the loop body must fail closed.
        let mutated_in_loop = build_loop_module(
            b"ab",
            None,
            Some(op(
                20,
                OperationResult::Unit,
                OperationKind::ByteSequenceStore {
                    destination: seq,
                    source: other,
                    length: ValueId::new(3).unwrap(),
                    obligation: ObligationId::new(1).unwrap(),
                },
            )),
            Vec::new(),
        );
        let rejected = analyze(&mutated_in_loop, None, None);
        assert_eq!(
            rejected.review_against(&rejected),
            Some("incomplete analysis")
        );
        assert!(
            rejected
                .text()
                .contains("changing byte length on loop backedge"),
            "{}",
            rejected.text()
        );
    }

    #[test]
    fn pre_loop_byte_sequence_store_and_mutable_edge_transfer_prevent_stale_zero_bound() {
        let seq = PlaceId::new(1).unwrap();
        let other = PlaceId::new(2).unwrap();

        // Negative 1: replacing an empty literal via ByteSequenceStore before the loop
        // must not let the loop header keep a stale Exact(0) length and skip the body.
        let overwritten_before_loop = build_loop_module(
            b"",
            Some(op(
                3,
                OperationResult::Unit,
                OperationKind::ByteSequenceStore {
                    destination: seq,
                    source: other,
                    length: ValueId::new(1).unwrap(),
                    obligation: ObligationId::new(1).unwrap(),
                },
            )),
            None,
            Vec::new(),
        );
        let report = analyze(&overwritten_before_loop, None, None);
        assert_eq!(report.review_against(&report), Some("incomplete analysis"));
        assert!(
            report
                .text()
                .contains("Comparison incomplete: unresolved traversal input origin")
                && report.text().contains("maximum 16"),
            "{}",
            report.text()
        );

        // Negative 2: transferring `seq` across the entry edge as a MutableBorrow
        // must invalidate its tracked literal length in the successor block.
        let mutable_edge_transfer = build_loop_module(
            b"",
            None,
            None,
            vec![StructuralArgument::whole(
                seq,
                StructuralAccess::MutableBorrow,
            )],
        );
        let edge_report = analyze(&mutable_edge_transfer, None, None);
        assert_eq!(
            edge_report.review_against(&edge_report),
            Some("incomplete analysis")
        );
        assert!(
            edge_report
                .text()
                .contains("Comparison incomplete: unresolved traversal input origin")
                && edge_report.text().contains("maximum 16"),
            "{}",
            edge_report.text()
        );
    }
}
