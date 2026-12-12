//! Follow only executable edges. Cut a supported cycle at its header and
//! validate the scalar transfer on every path that comes back to it.
use super::{Analysis, Bound, Facts, Failure, Frame, Number, Paths, SCHEDULE, Traversal, inputs};
use semantic_vocabulary::{BlockId, EdgeId, InvocationSite, MachineId, ValueId};
use std::fmt::Write;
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
        let prefix = self.chain.len();
        match site {
            InvocationSite::Operation(operation) => write!(self.chain, " op {}", operation.get()),
            InvocationSite::Cleanup {
                edge,
                action_ordinal,
            } => write!(
                self.chain,
                " cleanup edge {} action {action_ordinal}",
                edge.get()
            ),
            InvocationSite::InvokeNoNormal(edge) | InvocationSite::ExternalCompletion(edge) => {
                write!(self.chain, " edge {}", edge.get())
            }
        }
        .expect("writing a string");
        let _ = write!(self.chain, " → {}", self.name(target));
        let actuals: Vec<_> = arguments.iter().map(|id| facts.get(*id).cloned()).collect();
        let lengths: Vec<_> = views
            .iter()
            .map(|view| facts.lengths.argument(view))
            .collect();
        let result = self.invoke(target, &actuals, &lengths, depth + 1)?;
        if matches!(site, InvocationSite::Cleanup { .. }) {
            self.note(&format!("cleanup call {}", self.chain));
        }
        self.chain.truncate(prefix);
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
                        format!("m{}.v{}", machine.id.get(), parameter.id.get()),
                        None,
                    ))
                });
                number.mark_header(parameter.id);
                facts.set(parameter.id, Some(number), &mut self.fuel)?;
            }
        }
        // Do not evaluate header calls or derived expressions with a first-pass
        // value for a changing index. Only recognize simple guard blocks.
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
                    _ => {}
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
                let mut index = Number::new(Bound::unresolved(
                    format!("m{}.v{}", machine.id.get(), traversal.counter.get()),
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
        // Never reuse a suffix that derived a count from this path's
        // bindings, even if another path happens to have the same maximum.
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
                _ => &[],
            };
            let mut continuing = repeat;
            let header = frame.header == Some(block.id);
            if header
                && let Some(cycle) = &frame.traversal
                && let Terminator::Conditional { when_true, .. } = terminator
            {
                continuing = (edge == when_true.edge) == cycle.repeat_on_true;
                if continuing {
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
