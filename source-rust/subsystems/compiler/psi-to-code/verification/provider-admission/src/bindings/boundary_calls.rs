// Build-owned and provider-selected calls use the same checked occurrences.
// Keep their original order for callback coverage and index by boundary only
// when a direct syscall needs to verify every occurrence's argument contract.

use super::native_binding_settlements::UniqueKeyLookup;
use abstract_operations::{AbstractFunction, AbstractOperation, AbstractOperationPlan};
use semantic_vocabulary::{BoundaryMachineId, InvocationSite, MachineId, StructuralTypeId};
use std::cell::OnceCell;
use terminal_psi::{BoundaryMachineDeclaration, StructuralArgument, StructuralTypeDeclaration};

struct Invocation<'plan> {
    caller: &'plan AbstractFunction,
    boundary: BoundaryMachineId,
    site: InvocationSite,
    scalar_count: usize,
    operation: &'plan AbstractOperation,
}

pub(crate) struct BoundaryCalls<'plan> {
    plan: &'plan AbstractOperationPlan,
    rows: Box<[Invocation<'plan>]>,
    by_boundary: OnceCell<Box<[usize]>>,
    declarations: OnceCell<UniqueKeyLookup<'plan, BoundaryMachineDeclaration, BoundaryMachineId>>,
    carriers: OnceCell<UniqueKeyLookup<'plan, StructuralTypeDeclaration, StructuralTypeId>>,
}

impl<'plan> BoundaryCalls<'plan> {
    pub(crate) fn new(plan: &'plan AbstractOperationPlan) -> Self {
        let rows = plan
            .functions
            .iter()
            .flat_map(|function| {
                function.operations().filter_map(move |operation| {
                    let (boundary, site, arguments) =
                        crate::abstract_boundary_invocation(operation)?;
                    Some(Invocation {
                        caller: function,
                        boundary,
                        site,
                        scalar_count: arguments.len(),
                        operation,
                    })
                })
            })
            .collect();
        Self {
            plan,
            rows,
            by_boundary: OnceCell::new(),
            declarations: OnceCell::new(),
            carriers: OnceCell::new(),
        }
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
            .map(|index| {
                let row = &self.rows[index];
                (row.scalar_count, row.operation.invocation_arguments())
            })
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
