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
            frame.header_lengths = facts.lengths.header(&block.structural_parameters);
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
                    | OperationKind::BooleanStructuralField { .. }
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
