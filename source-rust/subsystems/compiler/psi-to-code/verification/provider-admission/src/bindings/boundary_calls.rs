// Build-owned and provider-selected calls use the same checked occurrences.
// Keep their original order for callback coverage and index by boundary only
// when a direct syscall needs to verify every occurrence's argument contract.

use super::native_binding_settlements::UniqueKeyLookup;
use crate::terminal_authority_policy::file_handle_release::direct_call_parts;
use abstract_operations::{AbstractFunction, AbstractOperation, AbstractOperationPlan};
use semantic_vocabulary::{BoundaryMachineId, InvocationSite, MachineId, StructuralTypeId};
use std::cell::OnceCell;
use terminal_psi::{BoundaryMachineDeclaration, StructuralArgument, StructuralTypeDeclaration};

pub(crate) struct Invocation<'plan> {
    pub(crate) caller: &'plan AbstractFunction,
    boundary: BoundaryMachineId,
    pub(crate) site: InvocationSite,
    pub(crate) block: semantic_vocabulary::BlockId,
    pub(crate) original_arguments: Option<&'plan [semantic_vocabulary::ValueId]>,
    pub(crate) arguments: &'plan [semantic_vocabulary::ValueId],
    pub(crate) operation: &'plan AbstractOperation,
}

pub(crate) struct BoundaryCalls<'plan> {
    plan: &'plan AbstractOperationPlan,
    rows: Box<[Invocation<'plan>]>,
    unmatched: Box<[BoundaryMachineId]>,
    missing_machine: bool,
    pub(crate) wrapper_calls: Box<[WrapperCall]>,
    by_boundary: OnceCell<Box<[usize]>>,
    declarations: OnceCell<UniqueKeyLookup<'plan, BoundaryMachineDeclaration, BoundaryMachineId>>,
    carriers: OnceCell<UniqueKeyLookup<'plan, StructuralTypeDeclaration, StructuralTypeId>>,
}

pub(crate) struct WrapperCall {
    pub(crate) caller: usize,
    pub(crate) callee: MachineId,
    pub(crate) site: Option<(
        semantic_vocabulary::BlockId,
        semantic_vocabulary::OperationId,
    )>,
}

impl<'plan> BoundaryCalls<'plan> {
    pub(crate) fn scan<Workers: crate::AdmissionWorkers>(
        plan: &'plan AbstractOperationPlan,
        module: &'plan terminal_psi::TerminalModule,
    ) -> (Self, Vec<(MachineId, semantic_vocabulary::OperationId)>) {
        let parts = crate::admission::ordered_ranges::<Workers, _>(plan.functions.len(), |range| {
            let mut rows = Vec::new();
            let mut sites = Vec::new();
            let mut unmatched = Vec::new();
            let mut missing = false;
            let mut wrappers = Vec::new();
            let mut original = Vec::new();
            let mut selected = Vec::new();
            for caller in range {
                let function = &plan.functions[caller];
                let machine = module.machine(function.machine);
                missing |= machine.is_none();
                if let Some(machine) = machine
                    && !plan.boundary_machines.is_empty()
                {
                    for block in &machine.blocks {
                        for operation in &block.operations {
                            if let Some((callee, _)) = direct_call_parts(&operation.kind) {
                                wrappers.push(WrapperCall {
                                    caller,
                                    callee,
                                    site: Some((block.id, operation.id)),
                                });
                            }
                        }
                        if let terminal_psi::Terminator::InvokeNoNormal { callee, .. } =
                            block.terminator
                        {
                            wrappers.push(WrapperCall {
                                caller,
                                callee,
                                site: None,
                            });
                        }
                    }
                }
                for block in &function.blocks {
                    selected.clear();
                    for operation in &block.operations {
                        if let Some(id) = operation.psi_operation() {
                            sites.push((function.machine, id));
                        }
                        if let Some((boundary, site, arguments)) =
                            crate::abstract_boundary_invocation(operation)
                        {
                            selected.push((boundary, rows.len()));
                            rows.push(Invocation {
                                caller: function,
                                boundary,
                                site,
                                block: block.block,
                                operation,
                                arguments,
                                original_arguments: None,
                            });
                        }
                    }
                    // Pair occurrences per boundary in block order. A dropped call must
                    // invalidate even a boundary with no surviving selected occurrence.
                    original.clear();
                    if let Some(source) = machine.and_then(|machine| machine.block(&block.block)) {
                        original.extend(source.boundary_invocations());
                    }
                    original.sort_by_key(|call| call.boundary);
                    selected.sort_unstable();
                    let mut calls = original.iter().peekable();
                    for &(boundary, index) in &selected {
                        while let Some(call) = calls.next_if(|call| call.boundary < boundary) {
                            unmatched.push(call.boundary);
                        }
                        if let Some(call) = calls.next_if(|call| call.boundary == boundary)
                            && call.site == rows[index].site
                            && call.structural_arguments.is_empty()
                        {
                            rows[index].original_arguments = Some(call.arguments);
                        } else {
                            unmatched.push(boundary);
                        }
                    }
                    unmatched.extend(calls.map(|call| call.boundary));
                }
            }
            (rows, sites, unmatched, missing, wrappers)
        });
        let mut rows = Vec::new();
        let mut sites = Vec::new();
        let mut unmatched = Vec::new();
        let mut missing_machine = false;
        let mut wrappers = Vec::new();
        for (calls, reached, invalid, missing, edges) in parts {
            rows.extend(calls);
            sites.extend(reached);
            unmatched.extend(invalid);
            missing_machine |= missing;
            wrappers.extend(edges);
        }
        if !sites.is_sorted() {
            sites.sort_unstable();
        }
        sites.dedup();
        unmatched.sort_unstable();
        unmatched.dedup();
        wrappers.sort_unstable_by_key(|call| (call.callee, call.caller, call.site));
        (
            Self {
                plan,
                rows: rows.into_boxed_slice(),
                unmatched: unmatched.into_boxed_slice(),
                missing_machine,
                wrapper_calls: wrappers.into_boxed_slice(),
                by_boundary: OnceCell::new(),
                declarations: OnceCell::new(),
                carriers: OnceCell::new(),
            },
            sites,
        )
    }

    pub(crate) fn plan(&self) -> &'plan AbstractOperationPlan {
        self.plan
    }

    pub(crate) fn sites(
        &self,
    ) -> impl Iterator<Item = (MachineId, BoundaryMachineId, InvocationSite)> + '_ {
        self.rows
            .iter()
            .map(|row| (row.caller.machine, row.boundary, row.site))
    }

    /// Preserve function and operation order, including distinct functions with
    /// equal IDs. Provider installation must validate the original occurrences.
    pub(crate) fn by_caller(
        &self,
    ) -> impl Iterator<
        Item = (
            &'plan AbstractFunction,
            impl Iterator<Item = &'plan AbstractOperation> + '_,
        ),
    > + '_ {
        self.rows
            .chunk_by(|left, right| std::ptr::eq(left.caller, right.caller))
            .map(|rows| (rows[0].caller, rows.iter().map(|row| row.operation)))
    }

    pub(crate) fn arguments(
        &self,
        boundary: BoundaryMachineId,
    ) -> impl Iterator<Item = (usize, &'plan [StructuralArgument])> + '_ {
        self.for_boundary(boundary)
            .map(|row| (row.arguments.len(), row.operation.invocation_arguments()))
    }
    pub(crate) fn checked_calls(
        &self,
        boundary: BoundaryMachineId,
    ) -> Option<impl Iterator<Item = &Invocation<'plan>>> {
        (!self.missing_machine && self.unmatched.binary_search(&boundary).is_err())
            .then(|| self.for_boundary(boundary))
    }
    fn for_boundary(
        &self,
        boundary: BoundaryMachineId,
    ) -> impl Iterator<Item = &Invocation<'plan>> {
        let order = self.by_boundary.get_or_init(|| {
            let mut order: Vec<usize> = (0..self.rows.len()).collect();
            order.sort_unstable_by_key(|&index| (self.rows[index].boundary, index));
            order.into_boxed_slice()
        });
        let start = order.partition_point(|&index| self.rows[index].boundary < boundary);
        order[start..]
            .iter()
            .copied()
            .take_while(move |&index| self.rows[index].boundary == boundary)
            .map(|index| &self.rows[index])
    }

    pub(crate) fn declaration(
        &self,
        boundary: BoundaryMachineId,
    ) -> Result<&'plan BoundaryMachineDeclaration, usize> {
        self.declarations
            .get_or_init(|| UniqueKeyLookup::new(&self.plan.boundary_machines, true, |row| &row.id))
            .find_counted(&boundary)
    }

    pub(crate) fn carrier(
        &self,
        structural_type: StructuralTypeId,
    ) -> Result<&'plan StructuralTypeDeclaration, usize> {
        self.carriers
            .get_or_init(|| {
                UniqueKeyLookup::new(self.plan.structural_types.as_slice(), true, |row| &row.id)
            })
            .find_counted(&structural_type)
    }
}
