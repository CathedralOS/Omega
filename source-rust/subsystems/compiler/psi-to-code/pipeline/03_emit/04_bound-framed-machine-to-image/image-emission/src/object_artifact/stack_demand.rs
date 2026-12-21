// Support module for `object_artifact`: derives whole-program and callback-closure
// `StackDemand` (including physical-entry overhead) and validates that carried
// `PhysicalStackProgram` facts match the artifact's placed functions and calls.

pub use machine_code::physical_stack::StackDemand;
use machine_code::physical_stack::{
    ForeignStackExtent, LocalStackExtent, PhysicalForeignStackCall, PhysicalStackCall,
    PhysicalStackFunction, PhysicalStackProgram,
};

use semantic_vocabulary::MachineId;

use crate::ObjectArtifact;
use machine_code::callback_stack::{self, CallbackStackBody};
use machine_code::physical_stack::StackDemandError;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObjectStackError {
    Body(StackDemandError),
    PhysicalEntryStackArithmeticOverflow(MachineId),
    PrivateEntryStackArithmeticOverflow(function_identity::MachineFunctionIdentity),
}
diagnostics::debug_display!(ObjectStackError);
impl std::error::Error for ObjectStackError {}

impl ObjectArtifact {
    /// Compose the selected entry using the same call graph as publication.
    pub fn entry_stack_demand(&self) -> Result<StackDemand, ObjectStackError> {
        let entry = self.entry();
        let mut demand = derive_body_stack_demand(self)?;
        if let Some(binding) = self.physical_entry_binding()
            && binding.entry() == entry
        {
            let alignment = demand.stack_alignment();
            demand = demand
                .with_entry_cost(binding.stack_overhead_bytes(), alignment)
                .ok_or(ObjectStackError::PhysicalEntryStackArithmeticOverflow(
                    entry,
                ))?;
        }
        Ok(demand)
    }
}
pub(crate) fn derive_body_stack_demand(
    artifact: &ObjectArtifact,
) -> Result<StackDemand, ObjectStackError> {
    callback_stack::derive(
        describe(artifact, artifact.compiled_root_entry(), 0),
        artifact.cohort_primary_entry.map(|_| artifact.entry()),
        &artifact.private_functions,
        |private| private.identity,
        |private| {
            let cost = private.entry_bridge.as_ref().map_or(0, |bridge| {
                u64::from(bridge.frame_bytes()) + u64::from(bridge.call_stack_bias())
            });
            describe(&private.body, private.body.entry, cost)
        },
    )
    .map_err(|error| match error {
        callback_stack::Error::MissingBody => {
            ObjectStackError::Body(StackDemandError::InvalidPrivateFunctionIdentity)
        }
        callback_stack::Error::Cycle(entry) => {
            ObjectStackError::Body(StackDemandError::TerminalStackCycle(entry))
        }
        callback_stack::Error::EntryCostOverflow(identity) => {
            ObjectStackError::PrivateEntryStackArithmeticOverflow(identity)
        }
        callback_stack::Error::Body(error) => ObjectStackError::Body(error),
    })
}

fn describe(artifact: &ObjectArtifact, entry: MachineId, entry_cost: u64) -> CallbackStackBody<'_> {
    CallbackStackBody {
        program: &artifact.physical_facts().stack,
        entry,
        callbacks: artifact
            .foreign_calls
            .iter()
            .flat_map(|call| &call.callback_addresses)
            .filter(|callback| callback.target.registrar_invokes_callback)
            .map(|callback| callback.target.callback_function)
            .collect(),
        entry_cost,
    }
}

fn is_canonical_stack_program(program: &PhysicalStackProgram) -> bool {
    program
        .functions
        .is_sorted_by_key(|function| function.machine)
        && program.functions.iter().all(|function| {
            function
                .calls
                .is_sorted_by_key(|call| (call.owner, call.target, call.caller_live_bytes))
                && function.foreign_calls.is_sorted_by_key(|call| call.owner)
        })
}

fn canonicalize_stack_program(mut program: PhysicalStackProgram) -> PhysicalStackProgram {
    if !program
        .functions
        .is_sorted_by_key(|function| function.machine)
    {
        program
            .functions
            .sort_unstable_by_key(|function| function.machine);
    }
    for function in &mut program.functions {
        if !function
            .calls
            .is_sorted_by_key(|call| (call.owner, call.target, call.caller_live_bytes))
        {
            function
                .calls
                .sort_unstable_by_key(|call| (call.owner, call.target, call.caller_live_bytes));
        }
        if !function.foreign_calls.is_sorted_by_key(|call| call.owner) {
            function
                .foreign_calls
                .sort_unstable_by_key(|call| call.owner);
        }
    }
    program
}

pub(crate) fn validate_carried_stack_facts(artifact: &ObjectArtifact) -> bool {
    let carried = &artifact.physical_facts().stack;
    if carried.psi != artifact.psi
        || carried.target != artifact.target
        || carried.entry != artifact.compiled_root_entry()
        || carried.functions.len() != artifact.functions.len()
    {
        return false;
    }
    let expected = canonicalize_stack_program(physical_stack_facts(artifact));
    if is_canonical_stack_program(carried) {
        *carried == expected
    } else {
        canonicalize_stack_program(carried.clone()) == expected
    }
}

// Adaptive lookup over rows grouped by `MachineId`: skips indexing for empty,
// tiny (<= 8), or single-query tables, binary-searches in place when sorted,
// and allocates a sorted index vector only for larger unsorted inputs.
const SMALL_LINEAR_SCAN_LIMIT: usize = 8;

enum MachineGroupLookup<'a, T> {
    Empty,
    SmallLinear(&'a [T]),
    DirectSorted(&'a [T]),
    SortedIndex { rows: &'a [T], order: Vec<usize> },
}

impl<'a, T> MachineGroupLookup<'a, T> {
    fn new(rows: &'a [T], query_count: usize, key: fn(&T) -> MachineId) -> Self {
        if rows.is_empty() {
            Self::Empty
        } else if rows.len() <= SMALL_LINEAR_SCAN_LIMIT || query_count <= 1 {
            Self::SmallLinear(rows)
        } else if rows.is_sorted_by_key(key) {
            Self::DirectSorted(rows)
        } else {
            let mut order: Vec<usize> = (0..rows.len()).collect();
            order.sort_unstable_by_key(|&index| key(&rows[index]));
            Self::SortedIndex { rows, order }
        }
    }

    fn collect_mapped<U>(
        &self,
        machine: MachineId,
        key: fn(&T) -> MachineId,
        mut map: impl FnMut(&'a T) -> U,
    ) -> Vec<U> {
        match self {
            Self::Empty => Vec::new(),
            Self::SmallLinear(rows) => rows
                .iter()
                .filter(|row| key(row) == machine)
                .map(map)
                .collect(),
            Self::DirectSorted(rows) => {
                let start = rows.partition_point(|row| key(row) < machine);
                rows[start..]
                    .iter()
                    .take_while(|row| key(row) == machine)
                    .map(map)
                    .collect()
            }
            Self::SortedIndex { rows, order } => {
                let start = order.partition_point(|&index| key(&rows[index]) < machine);
                order[start..]
                    .iter()
                    .take_while(|&&index| key(&rows[index]) == machine)
                    .map(|&index| map(&rows[index]))
                    .collect()
            }
        }
    }

    fn unique(&self, machine: MachineId, key: fn(&T) -> MachineId) -> Option<&'a T> {
        match self {
            Self::Empty => None,
            Self::SmallLinear(rows) => {
                let mut matching = rows.iter().filter(|row| key(row) == machine);
                let first = matching.next()?;
                matching.next().is_none().then_some(first)
            }
            Self::DirectSorted(rows) => {
                let start = rows.partition_point(|row| key(row) < machine);
                let first = rows.get(start)?;
                if key(first) != machine {
                    return None;
                }
                let unique = rows.get(start + 1).is_none_or(|next| key(next) != machine);
                unique.then_some(first)
            }
            Self::SortedIndex { rows, order } => {
                let start = order.partition_point(|&index| key(&rows[index]) < machine);
                let first = &rows[*order.get(start)?];
                if key(first) != machine {
                    return None;
                }
                let unique = order
                    .get(start + 1)
                    .is_none_or(|&next| key(&rows[next]) != machine);
                unique.then_some(first)
            }
        }
    }
}

fn foreign_call_machine(call: &crate::ObjectForeignCall) -> MachineId {
    call.machine
}

fn boundary_settlement_machine(row: &crate::ObjectBoundarySettlement) -> MachineId {
    row.machine
}

fn physical_stack_facts(artifact: &ObjectArtifact) -> PhysicalStackProgram {
    let function_count = artifact.functions.len();
    let foreign_lookup = MachineGroupLookup::new(
        artifact.foreign_calls.as_slice(),
        function_count,
        foreign_call_machine,
    );
    let mut settlement_lookup: Option<MachineGroupLookup<'_, crate::ObjectBoundarySettlement>> =
        None;
    let build_foreign_call = |call: &crate::ObjectForeignCall| PhysicalForeignStackCall {
        owner: call.owner,
        caller_live_bytes: call.caller_live_bytes,
        extent: ForeignStackExtent::from_binding(&call.binding),
        invoked_callbacks: call
            .callback_addresses
            .iter()
            .filter(|callback| callback.target.registrar_invokes_callback)
            .map(|callback| callback.target.callback_function)
            .collect(),
    };
    // The object can omit machines or reorder them, so use the placed
    // instruction identities to avoid searching the roster for each machine.
    let mut hosted_probes = Vec::new();
    if artifact.target.architecture == target::Architecture::Aarch64 {
        for placed in &artifact.publication().text().functions {
            if placed.instructions().any(|span| {
                span.alternative.family
                    == selected_instructions::MachineAlternativeFamily::CpuFeatureProbe
            }) {
                hosted_probes.push(placed.machine);
            }
        }
        if !hosted_probes.is_sorted() {
            hosted_probes.sort_unstable();
        }
    }
    PhysicalStackProgram {
        psi: artifact.psi,
        target: artifact.target,
        entry: artifact.compiled_root_entry(),
        functions: artifact
            .functions
            .iter()
            .map(|function| {
                let local = match (function.unit_stack, function.scalar_stack) {
                    (Some(_), Some(_)) => LocalStackExtent::Conflicting,
                    (Some(stack), None) => {
                        LocalStackExtent::Finite(u64::from(stack.local_peak_bytes))
                    }
                    (None, Some(stack)) => {
                        LocalStackExtent::Finite(u64::from(stack.local_peak_bytes))
                    }
                    (None, None) => {
                        if artifact.boundary_settlements.is_empty() {
                            LocalStackExtent::Unaccounted
                        } else {
                            let lookup = settlement_lookup.get_or_insert_with(|| {
                                MachineGroupLookup::new(
                                    artifact.boundary_settlements.as_slice(),
                                    function_count,
                                    boundary_settlement_machine,
                                )
                            });
                            // A function whose entire body is a single
                            // `HostedExitProcessI32` stub allocates no frame
                            // and exits directly, so its local stack extent is 0.
                            let stackless = lookup
                                .unique(function.machine, boundary_settlement_machine)
                                .is_some_and(|row| {
                                    matches!(
                                        row.settlement.realization,
                                        target_vocabulary::BoundaryRealization::HostedExitProcessI32(_)
                                    ) && row.settlement.code_offset == 0
                                        && row.settlement.byte_count == function.byte_count
                                });
                            if stackless {
                                LocalStackExtent::Finite(0)
                            } else {
                                LocalStackExtent::Unaccounted
                            }
                        }
                    }
                };
                // On AArch64, CPU feature probes call into OS/hosted helpers
                // whose stack usage is external to the compiled frame, so we
                // mark those functions as `HostedInstruction` rather than `Finite`.
                let local = match local {
                    LocalStackExtent::Finite(known_bytes)
                        if hosted_probes.binary_search(&function.machine).is_ok() =>
                    {
                        LocalStackExtent::HostedInstruction { known_bytes }
                    }
                    other @ LocalStackExtent::Finite(_)
                    | other @ LocalStackExtent::HostedInstruction { .. }
                    | other @ LocalStackExtent::Conflicting
                    | other @ LocalStackExtent::Unaccounted => other,
                };
                let mut calls = Vec::with_capacity(
                    function.unit_call_stacks.len() + function.scalar_call_stacks.len(),
                );
                calls.extend(
                    function
                        .unit_call_stacks
                        .iter()
                        .map(|call| PhysicalStackCall {
                            target: call.target,
                            owner: call.owner,
                            caller_live_bytes: call.caller_live_bytes,
                        }),
                );
                calls.extend(
                    function
                        .scalar_call_stacks
                        .iter()
                        .map(|call| PhysicalStackCall {
                            target: call.target,
                            owner: call.owner,
                            caller_live_bytes: call.caller_live_bytes,
                        }),
                );
                let function_foreign_calls = foreign_lookup.collect_mapped(
                    function.machine,
                    foreign_call_machine,
                    build_foreign_call,
                );
                PhysicalStackFunction {
                    machine: function.machine,
                    local,
                    calls,
                    foreign_calls: function_foreign_calls,
                }
            })
            .collect(),
    }
}

#[cfg(test)]
mod machine_group_lookup_tests {
    use super::*;

    fn m(id: u32) -> MachineId {
        MachineId::new(u64::from(id)).expect("nonzero machine id")
    }

    fn row_machine(row: &(MachineId, u32)) -> MachineId {
        row.0
    }

    #[test]
    fn lookup_modes_agree_on_unique_and_grouped_queries() {
        let small: Vec<(MachineId, u32)> = vec![(m(3), 30), (m(1), 10), (m(3), 31)];
        let small_lookup = MachineGroupLookup::new(&small, 4, row_machine);
        assert!(matches!(small_lookup, MachineGroupLookup::SmallLinear(_)));
        assert_eq!(small_lookup.unique(m(1), row_machine), Some(&(m(1), 10)));
        assert_eq!(small_lookup.unique(m(3), row_machine), None);
        assert_eq!(small_lookup.unique(m(9), row_machine), None);
        assert_eq!(
            small_lookup.collect_mapped(m(3), row_machine, |r| r.1),
            vec![30, 31]
        );

        let mut sorted: Vec<(MachineId, u32)> =
            (1u32..=12).map(|id| (m(id * 2), id * 100)).collect();
        sorted.insert(4, (m(8), 401));
        let sorted_lookup = MachineGroupLookup::new(&sorted, 10, row_machine);
        assert!(matches!(sorted_lookup, MachineGroupLookup::DirectSorted(_)));
        assert_eq!(sorted_lookup.unique(m(2), row_machine), Some(&(m(2), 100)));
        assert_eq!(
            sorted_lookup.unique(m(24), row_machine),
            Some(&(m(24), 1200))
        );
        assert_eq!(sorted_lookup.unique(m(8), row_machine), None);
        assert_eq!(sorted_lookup.unique(m(7), row_machine), None);
        let mut group = sorted_lookup.collect_mapped(m(8), row_machine, |r| r.1);
        group.sort_unstable();
        assert_eq!(group, vec![400, 401]);

        let mut unsorted = sorted.clone();
        unsorted.reverse();
        let unsorted_lookup = MachineGroupLookup::new(&unsorted, 10, row_machine);
        assert!(matches!(
            unsorted_lookup,
            MachineGroupLookup::SortedIndex { .. }
        ));
        assert_eq!(
            unsorted_lookup.unique(m(2), row_machine),
            Some(&(m(2), 100))
        );
        assert_eq!(
            unsorted_lookup.unique(m(24), row_machine),
            Some(&(m(24), 1200))
        );
        assert_eq!(unsorted_lookup.unique(m(8), row_machine), None);
        assert_eq!(unsorted_lookup.unique(m(7), row_machine), None);
        let mut ugroup = unsorted_lookup.collect_mapped(m(8), row_machine, |r| r.1);
        ugroup.sort_unstable();
        assert_eq!(ugroup, vec![400, 401]);
    }
}
