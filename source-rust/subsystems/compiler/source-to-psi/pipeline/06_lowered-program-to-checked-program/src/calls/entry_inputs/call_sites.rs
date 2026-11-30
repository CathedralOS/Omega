//! Resolve the call graph, physical call positions, and loop-head arrivals once
//! for entry-input inference.

use arena::IdTable;
use semantic_vocabulary::{BlockId, EdgeId, InvocationSite, MachineId};
use terminal_check_tables::contracts::scoped_requirement_addresses;
use terminal_check_tables::edges::Callee;
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::program::{Elaboration, SourceOrigin};
use terminal_check_tables::{Checked, Construct, InvocationId, ProgramPoint, RefusalReason};
use terminal_psi::Terminator;
use terminal_semantics::descriptor_results::{
    DescriptorAnalysis, DescriptorMachine, terminal_borrowed_storage_graph_with_generic_calls,
};

use crate::{refusal, terminal_machine};

#[derive(Debug, Clone, Copy)]
pub(super) enum CallPosition {
    Operation { block: usize, operation: usize },
    NoNormal { block: usize },
}

pub(super) struct Arrival {
    pub(super) caller: MachineId,
    pub(super) callee: MachineId,
    pub(super) invocation: InvocationId,
    pub(super) before: ProgramPoint,
    pub(super) position: CallPosition,
}

pub(super) struct LoopHead {
    pub(super) caller: MachineId,
    pub(super) block: BlockId,
    pub(super) arrivals: Vec<terminal_psi::ScalarBlockInvariantArrival>,
}

/// Resolve the call graph and physical call positions once. Updating an
/// inferred contract follows its own arrivals, not every machine again.
/// Inference appends clauses and obligations; it never moves a block, an
/// operation or an invocation, so these positions remain valid throughout.
pub(crate) struct CallSites {
    pub(super) borrowed_storage:
        IdTable<MachineId, std::sync::OnceLock<Option<Vec<DescriptorMachine>>>>,
    pub(super) private: IdTable<MachineId, bool>,
    pub(super) arrivals: Vec<Arrival>,
    pub(super) incoming: IdTable<MachineId, Vec<usize>>,
    pub(super) outgoing: IdTable<MachineId, Vec<usize>>,
    pub(super) transfers: IdTable<MachineId, Vec<(EdgeId, MachineId)>>,
    pub(super) heads: IdTable<MachineId, Vec<LoopHead>>,
}

impl CallSites {
    /// The usual loan walk follows callees of the current body. Returning
    /// a private owner's backing also needs the callers that supplied it.
    /// Build these shared rows only when a returned view asks for them.
    pub(crate) fn caller_borrowed_storage<'a>(
        &'a self,
        formed: crate::formation::FormedModule<'a>,
        machine: MachineId,
    ) -> Option<DescriptorAnalysis<'a>> {
        let module = formed.source();
        let rows = self
            .borrowed_storage
            .get(machine)?
            .get_or_init(|| {
                let mut roots = Vec::new();
                let mut included = arena::IdSet::new();
                let mut pending = vec![machine];
                while let Some(body) = pending.pop() {
                    if !included.insert(body) {
                        continue;
                    }
                    roots.push(body);
                    if self.private.get(body) == Some(&true) {
                        let calls = self.incoming.get(body)?;
                        pending.extend(calls.iter().map(|index| self.arrivals[*index].caller));
                    }
                }
                let scoped = scoped_requirement_addresses(&module.machines, formed.schemas);
                terminal_borrowed_storage_graph_with_generic_calls(
                    module,
                    roots,
                    &[],
                    formed.nominal_calls(),
                    &scoped,
                )
                .ok()
            })
            .as_ref()?;
        Some(DescriptorAnalysis::with_borrowed_storage_slots(
            &module.types.structural_types,
            rows,
        ))
    }

    /// The actuals at every ordinary arrival may narrow a private input.
    /// A recursive block arrival has no independent incoming call to substitute.
    pub(crate) fn for_each_private_arrival(
        &self,
        module: &terminal_psi::TerminalModule,
        machine: MachineId,
        mut visit: impl FnMut(MachineId, (BlockId, u32), terminal_psi::InvocationOwner) -> Option<()>,
    ) -> Option<()> {
        if self.private.get(machine) != Some(&true) || !self.heads.get(machine)?.is_empty() {
            return None;
        }
        let incoming = self.incoming.get(machine)?;
        if incoming.is_empty() {
            return None;
        }
        for index in incoming {
            let arrival = self.arrivals.get(*index)?;
            let caller = module.machine(arrival.caller)?;
            let (position, owner, callee) = match arrival.position {
                CallPosition::Operation { block, operation } => {
                    let block = caller.blocks.get(block)?;
                    let op = block.operations.get(operation)?;
                    (
                        (block.id, u32::try_from(operation).ok()?),
                        terminal_psi::InvocationOwner::Operation(op.id),
                        op.declared_invocation()?.callee,
                    )
                }
                CallPosition::NoNormal { block } => {
                    let block = caller.blocks.get(block)?;
                    let Terminator::InvokeNoNormal { edge, .. } = &block.terminator else {
                        return None;
                    };
                    (
                        (block.id, u32::try_from(block.operations.len()).ok()?),
                        terminal_psi::InvocationOwner::InvokeNoNormal(*edge),
                        block.terminator.declared_invocation()?.1.callee,
                    )
                }
            };
            if callee != semantic_vocabulary::TargetMachineCallable::Machine(machine) {
                return None;
            }
            visit(arrival.caller, position, owner)?;
        }
        Some(())
    }

    pub(super) fn new(elaboration: &Elaboration) -> Checked<Self> {
        let mut private = elaboration.tables.machines.map(|_, _| false);
        for id in &elaboration.private_inputs {
            *machine_row_mut(&mut private, *id, *id)? = true;
        }
        // A selected cleanup contract must stand on its declared inputs.
        // Generated disposal sites never infer a new demand on their caller.
        for machine in &elaboration.module.machines {
            for (_, actions) in machine
                .blocks
                .iter()
                .flat_map(|block| block.terminator.cleanup_rosters())
            {
                for action in actions {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                    {
                        *machine_row_mut(&mut private, cleanup.cleanup_machine, machine.id)? =
                            false;
                    }
                }
            }
        }
        let mut result = Self {
            borrowed_storage: elaboration.tables.machines.map(|_, _| Default::default()),
            private,
            arrivals: Vec::new(),
            incoming: elaboration.tables.machines.map(|_, _| Vec::new()),
            outgoing: elaboration.tables.machines.map(|_, _| Vec::new()),
            transfers: elaboration.tables.machines.map(|_, _| Vec::new()),
            heads: elaboration.tables.machines.map(|_, _| Vec::new()),
        };
        // Correspondence chooses candidates, never proof premises. Whatever
        // condition it suggests is checked on all ordinary calls and all
        // physical arrivals before any body can use it.
        for (id, sources) in elaboration.sources.iter() {
            if sources.heads.is_empty() {
                continue;
            }
            let machine = terminal_machine(&elaboration.module.machines, id, id)?;
            let tables = terminal_check_tables::row(
                &elaboration.tables.machines,
                id,
                id,
                Construct::Machine,
            )?;
            let mut arrivals = vec![Vec::new(); machine.blocks.len()];
            for (obligation, row) in tables.obligations.iter() {
                let ObligationKind::ArrivalInvariant { edge } = row.kind else {
                    continue;
                };
                let edge_row =
                    terminal_check_tables::row(&tables.edges, edge, id, Construct::Edge(edge))?;
                if let terminal_check_tables::edges::Destination::Block(target) =
                    edge_row.destination
                {
                    let index = usize::try_from(target.get() - 1).map_err(|_| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            id,
                            Construct::Block(target),
                            "block position exceeds usize",
                        )
                    })?;
                    arrivals
                        .get_mut(index)
                        .ok_or_else(|| {
                            refusal(
                                RefusalReason::ForeignIdentity,
                                id,
                                Construct::Block(target),
                                "arrival names no block",
                            )
                        })?
                        .push(terminal_psi::ScalarBlockInvariantArrival { edge, obligation });
                }
            }
            let mut members = vec![None; machine.blocks.len()];
            for &(head, callee) in &sources.heads {
                if result.private.get(callee) != Some(&true) {
                    continue;
                }
                let slot = usize::try_from(head.get() - 1)
                    .ok()
                    .and_then(|index| members.get_mut(index))
                    .ok_or_else(|| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            id,
                            Construct::Block(head),
                            "a loop head is outside its machine",
                        )
                    })?;
                if slot.replace(callee).is_some() {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        Construct::Block(head),
                        "a loop head has two member correspondences",
                    ));
                }
                result
                    .heads
                    .get_mut(callee)
                    .expect("private callee was indexed")
                    .push(LoopHead {
                        caller: id,
                        block: head,
                        arrivals: std::mem::take(&mut arrivals[(head.get() - 1) as usize]),
                    });
            }
            for (edge, row) in tables.edges.iter() {
                let terminal_check_tables::edges::Destination::Block(target) = row.destination
                else {
                    continue;
                };
                let Some(callee) = usize::try_from(target.get() - 1)
                    .ok()
                    .and_then(|index| members.get(index))
                    .copied()
                    .flatten()
                else {
                    continue;
                };
                // The synthetic root-to-head edge is checked against the
                // inferred entry contract; it is not an authored caller.
                if sources.edges.get(edge)
                    == Some(&SourceOrigin::Unpositioned(
                        terminal_check_tables::program::Unpositioned::MachineEntry,
                    ))
                {
                    continue;
                }
                result
                    .transfers
                    .get_mut(id)
                    .expect("caller was indexed")
                    .push((edge, callee));
            }
        }
        for (id, tables) in elaboration.tables.machines.iter() {
            if !tables.invocations.values().any(|call| {
                matches!(call.callee, Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) if result.private.get(callee) == Some(&true))
            }) {
                continue;
            }
            let machine = terminal_machine(&elaboration.module.machines, id, id)?;
            let mut operations: Vec<Option<(CallPosition, ProgramPoint)>> = Vec::new();
            for (block_index, block) in machine.blocks.iter().enumerate() {
                let mut before = ProgramPoint::BlockEntry(block.id);
                for (operation_index, operation) in block.operations.iter().enumerate() {
                    let index = usize::try_from(operation.id.get() - 1).map_err(|_| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            id,
                            Construct::Operation(operation.id),
                            "operation position exceeds usize",
                        )
                    })?;
                    if operations.len() <= index {
                        operations.resize(index + 1, None);
                    }
                    operations[index] = Some((
                        CallPosition::Operation {
                            block: block_index,
                            operation: operation_index,
                        },
                        before,
                    ));
                    before = ProgramPoint::AfterOperation(operation.id);
                }
            }
            for (invocation, call) in tables.invocations.iter() {
                let Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) =
                    call.callee
                else {
                    continue;
                };
                if result.private.get(callee) != Some(&true) {
                    continue;
                }
                let foreign = || {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        Construct::Invocation(invocation),
                        "a private invocation has no call position",
                    )
                };
                let (position, before) = match call.site {
                    InvocationSite::Operation(operation) => usize::try_from(operation.get() - 1)
                        .ok()
                        .and_then(|index| operations.get(index))
                        .copied()
                        .flatten()
                        .ok_or_else(foreign)?,
                    InvocationSite::InvokeNoNormal(edge) => {
                        let row = terminal_check_tables::row(
                            &tables.edges,
                            edge,
                            id,
                            Construct::Edge(edge),
                        )?;
                        let index = usize::try_from(row.source.get() - 1).map_err(|_| foreign())?;
                        let block = machine
                            .blocks
                            .get(index)
                            .filter(|block| block.id == row.source)
                            .ok_or_else(foreign)?;
                        if !matches!(&block.terminator, Terminator::InvokeNoNormal { edge: actual, .. } if *actual == edge)
                        {
                            return Err(foreign());
                        }
                        (
                            CallPosition::NoNormal { block: index },
                            block
                                .operations
                                .last()
                                .map_or(ProgramPoint::BlockEntry(block.id), |operation| {
                                    ProgramPoint::AfterOperation(operation.id)
                                }),
                        )
                    }
                    _ => return Err(foreign()),
                };
                let index = result.arrivals.len();
                result.arrivals.push(Arrival {
                    caller: id,
                    callee,
                    invocation,
                    before,
                    position,
                });
                machine_row_mut(&mut result.incoming, callee, id)?.push(index);
                machine_row_mut(&mut result.outgoing, id, id)?.push(index);
            }
        }
        Ok(result)
    }
}

pub(super) fn machine_row_mut<T>(
    table: &mut IdTable<MachineId, T>,
    id: MachineId,
    from: MachineId,
) -> Checked<&mut T> {
    table.get_mut(id).ok_or_else(|| {
        refusal(
            RefusalReason::ForeignIdentity,
            from,
            Construct::Machine,
            "machine identity is past the end of an entry-inference table",
        )
    })
}
