// Traces placed-access boundary receivers backward through descriptor dataflow and reverse call edges to their establishing RAM, provider, or private-entry origins.

use crate::descriptors::descriptor_lifetimes::{DescriptorLocation, DescriptorPosition};
use crate::descriptors::descriptor_results::{
    DescriptorAnalysis, DescriptorCallOrigin, DescriptorDefinition, DescriptorInvocationOwner,
    DescriptorMachine, DescriptorSourceOrigin,
};
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId, PlaceId, StructuralTypeId};
use terminal_psi::{
    OperationKind, StructuralArgument, StructuralPathSegment, StructuralTypeShape, TerminalModule,
};

/// Keep the first accessor prefix, but validate the whole receiver in the
/// same walk. A case leaves its owner unchanged until the payload field.
pub(crate) fn select_descriptor_prefix<'types, 'path>(
    types: impl crate::StructuralDeclarations<'types>,
    root: StructuralTypeId,
    path: &'path [StructuralPathSegment],
    field_accessor: StructuralTypeId,
    formal_type: StructuralTypeId,
) -> Option<&'path [StructuralPathSegment]> {
    let mut accessor_length = None;
    let mut position = 0;
    let leaf = crate::structural::primitive_place::projection_tip_with_policy(
        types.clone(),
        root,
        path,
        |current, segment| {
            if accessor_length.is_none() && current == Some(field_accessor) {
                accessor_length = Some(position);
            }
            position += 1;
            crate::structural::structural_window::structural_window_step_admitted(
                &types, current, segment,
            )
        },
    )??;
    match accessor_length {
        Some(length) => (leaf == formal_type).then_some(&path[..length]),
        None if leaf == field_accessor && leaf != formal_type => None,
        None => Some(path),
    }
}

type OriginQuery<'a> = (
    MachineId,
    DescriptorPosition,
    Option<DescriptorInvocationOwner>,
    &'a DescriptorSourceOrigin,
);

// Only incoming substitutions recurse. Borrow their full queries from
// the active calls so sibling branches can revisit the same source.
enum ActiveOriginQueries<'a> {
    Root,
    Incoming {
        query: OriginQuery<'a>,
        parent: &'a Self,
    },
}

impl<'a> ActiveOriginQueries<'a> {
    fn descend(&'a self, query: OriginQuery<'a>) -> Option<Self> {
        let mut ancestors = self;
        while let Self::Incoming {
            query: active,
            parent,
        } = ancestors
        {
            if *active == query {
                return None;
            }
            ancestors = parent;
        }
        Some(Self::Incoming {
            query,
            parent: self,
        })
    }
}

type CalleeCallerEdge = (
    MachineId,
    MachineId,
    DescriptorPosition,
    DescriptorInvocationOwner,
);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct AccessRamFormation {
    pub machine: MachineId,
    pub operation: OperationId,
    pub place: PlaceId,
    pub carrier: StructuralTypeId,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum AccessRamOrigin {
    Formation(AccessRamFormation),
    ProviderFormation(AccessRamFormation),
    PrivateEntry {
        input: terminal_psi::TerminalAccessViewInput,
        carrier: StructuralTypeId,
    },
}
impl AccessRamOrigin {
    fn carrier(&self) -> StructuralTypeId {
        match self {
            Self::Formation(formation) | Self::ProviderFormation(formation) => formation.carrier,
            Self::PrivateEntry { carrier, .. } => *carrier,
        }
    }
}

/// One bit per row of an admitted, identity-ordered machine catalog.
/// Sparse machine IDs never determine the allocation size.
pub struct MachineReachability<'a> {
    module: &'a TerminalModule,
    words: std::sync::Arc<[u64]>,
}

impl<'a> MachineReachability<'a> {
    pub fn new(module: &'a TerminalModule) -> Self {
        Self {
            module,
            words: std::sync::Arc::from(vec![0; module.machines.len().div_ceil(64)]),
        }
    }

    fn position(&self, id: MachineId) -> Option<usize> {
        let machines = &self.module.machines;
        if let Ok(slot) = usize::try_from(id.get() - 1)
            && machines.get(slot).is_some_and(|machine| machine.id == id)
        {
            return Some(slot);
        }
        machines
            .binary_search_by_key(&id, |machine| machine.id)
            .ok()
    }

    /// Return the resolved body and whether this was its first visit.
    pub fn visit(&mut self, id: MachineId) -> Option<(&'a terminal_psi::TerminalMachine, bool)> {
        let slot = self.position(id)?;
        let word = &mut std::sync::Arc::get_mut(&mut self.words)
            .expect("MachineReachability words uniquely owned")[slot / 64];
        let mask = 1u64 << (slot % 64);
        let first_visit = *word & mask == 0;
        *word |= mask;
        Some((&self.module.machines[slot], first_visit))
    }

    fn reached(&self, slot: usize) -> bool {
        self.words[slot / 64] & (1u64 << (slot % 64)) != 0
    }

    pub fn contains(&self, id: MachineId) -> bool {
        self.position(id).is_some_and(|slot| self.reached(slot))
    }

    pub fn machines(&self) -> impl Iterator<Item = &'a terminal_psi::TerminalMachine> + '_ {
        self.module
            .machines
            .iter()
            .enumerate()
            .filter_map(|(slot, machine)| self.reached(slot).then_some(machine))
    }
}

pub struct AccessRamOriginAnalysis<'a> {
    module: &'a TerminalModule,
    graph: &'a [DescriptorMachine],
    analysis: DescriptorAnalysis<'a>,
    reachable: &'a MachineReachability<'a>,
    entry: MachineId,
    private_entry_roots: Vec<terminal_psi::TerminalAccessViewInput>, // Entry parameters allowed to resolve as `PrivateEntry` if also in `module.access.access_view_inputs`.
    callers_by_callee: Option<Vec<CalleeCallerEdge>>, // Lazily built from reachable callers and sorted by callee `MachineId` for `callee_caller_range` binary search.
}
impl<'a> AccessRamOriginAnalysis<'a> {
    pub fn new(
        reachable: &'a MachineReachability<'a>,
        graph: &'a [DescriptorMachine],
        entry: MachineId,
    ) -> Self {
        let module = reachable.module;
        Self {
            module,
            graph,
            analysis: DescriptorAnalysis::with_access_origins(
                &module.types.structural_types,
                graph,
            ),
            reachable,
            entry,
            private_entry_roots: Vec::new(),
            callers_by_callee: None,
        }
    }
    pub fn with_private_entry_roots(
        mut self,
        roots: impl IntoIterator<Item = terminal_psi::TerminalAccessViewInput>,
    ) -> Self {
        self.private_entry_roots = roots.into_iter().collect();
        self
    }

    pub fn boundary_formations(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        boundary: BoundaryMachineId,
        arguments: &[StructuralArgument],
    ) -> Option<Vec<AccessRamOrigin>> {
        // The receiver establishes the location. An owned replacement value, when
        // present, is a distinct argument and supplies no authority for that location.
        if self.module.access.access_view_plans.is_empty() {
            return None;
        }
        let declaration = self.module.boundary_machine(boundary)?;
        if arguments.len() != declaration.structural_parameters.len() {
            return None;
        }
        let argument = arguments.first()?;
        let mut accesses = self
            .module
            .access
            .access_view_plans
            .iter()
            .flat_map(|plan| {
                plan.fields.iter().flat_map(move |field| {
                    field
                        .operations
                        .iter()
                        .filter(move |operation| operation.boundary == boundary)
                        .map(move |_| (plan, field))
                })
            });
        let (Some((plan, field)), None) = (accesses.next(), accesses.next()) else {
            return None;
        };
        let current = self.module.machine(machine)?;
        let root = current.structural_place(argument.place)?;
        let root_type = match root.kind {
            semantic_vocabulary::StructuralPlaceKind::OperationResult {
                structural_type, ..
            } => structural_type,
            _ => {
                current
                    .structural_parameters
                    .iter()
                    .chain(
                        current
                            .blocks
                            .iter()
                            .flat_map(|block| block.structural_parameters.iter()),
                    )
                    .find(|parameter| parameter.place == argument.place)?
                    .structural_type
            }
        };
        let types = self.analysis.type_index();
        let descriptor_prefix = select_descriptor_prefix(
            types,
            root_type,
            &argument.path,
            field.accessor,
            declaration.structural_parameters.first()?.structural_type,
        )?;
        let location =
            types.descriptor_location(argument.place, root_type, descriptor_prefix, None)?;
        let formations = self.resolve(machine, position, location)?;
        if formations
            .iter()
            .any(|origin| !matches!(origin, AccessRamOrigin::ProviderFormation(_)))
        {
            super::access_ram_correspondence::validate_access_ram_plan_correspondence(
                self.analysis.type_index(),
                &self.module.access.access_view_plans,
                plan,
                plan.schema,
            )
            .ok()?;
        }
        (!formations.is_empty()
            && formations
                .iter()
                .all(|formation| formation.carrier() == plan.carrier))
        .then_some(formations)
    }
    fn resolve(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        location: DescriptorLocation,
    ) -> Option<Vec<AccessRamOrigin>> {
        let origins = self
            .analysis
            .symbolic_source_origins(machine, position, &location)?;
        let mut complete = Vec::new();
        self.resolve_origins(
            machine,
            position,
            None,
            origins,
            &ActiveOriginQueries::Root,
            &mut complete,
        )?;
        canonicalize_origins(complete)
    }
    fn ensure_callers_by_callee(&mut self) -> &[CalleeCallerEdge] {
        let graph = self.graph;
        let reachable = self.reachable;
        self.callers_by_callee.get_or_insert_with(|| {
            let mut edges = Vec::new();
            for caller in graph {
                if !reachable.contains(caller.id) {
                    continue;
                }
                for (position, call) in caller.known_invocations() {
                    if let Some(callee) = call.callee() {
                        edges.push((callee, caller.id, *position, call.owner));
                    }
                }
            }
            if edges.len() > 1 && !edges.is_sorted_by_key(|&(callee, _, _, _)| callee) {
                edges.sort_unstable_by_key(|&(callee, _, _, _)| callee);
            }
            edges
        })
    }
    fn resolve_origins(
        &mut self,
        machine: MachineId,
        position: DescriptorPosition,
        owner: Option<DescriptorInvocationOwner>,
        origins: Vec<DescriptorSourceOrigin>,
        ancestors: &ActiveOriginQueries<'_>,
        complete: &mut Vec<AccessRamOrigin>,
    ) -> Option<()> {
        if origins.is_empty() {
            return None;
        }
        let start_len = complete.len();
        for origin in origins {
            match origin {
                DescriptorSourceOrigin::Backing(DescriptorCallOrigin::AccessFormation {
                    machine,
                    operation,
                    place,
                    carrier,
                    projection: _,
                }) => {
                    let source = self
                        .module
                        .machine(machine)?
                        .blocks
                        .iter()
                        .flat_map(|block| block.operations.iter())
                        .find(|row| row.id == operation)?;
                    let result = source.result.structural()?;
                    if result.place != place {
                        return None;
                    }
                    let provider_backing = match source.kind {
                        OperationKind::EstablishAccessReference { resident, .. } => {
                            if !matches!(self.analysis.type_index().find(result.structural_type)?.shape,
                                StructuralTypeShape::Reference { referent, .. } if referent == carrier)
                            {
                                return None;
                            }
                            resident.is_some()
                        }
                        OperationKind::BoundaryCall { boundary, .. } => {
                            let plan = self
                                .module
                                .access
                                .access_lifecycle_plans
                                .iter()
                                .find(|plan| plan.boundary == boundary)?;
                            let crate::AccessResultContract::View {
                                carrier: formed, ..
                            } = crate::access_result_contract(self.module, plan).ok()?;
                            if formed != carrier {
                                return None;
                            }
                            true
                        }
                        _ => return None,
                    };
                    let formation = AccessRamFormation {
                        machine,
                        operation,
                        place,
                        carrier,
                    };
                    complete.push(if provider_backing {
                        AccessRamOrigin::ProviderFormation(formation)
                    } else {
                        AccessRamOrigin::Formation(formation)
                    });
                }
                incoming @ (DescriptorSourceOrigin::IncomingSlot(_)
                | DescriptorSourceOrigin::IncomingContents { .. }
                | DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                    ..
                })) => {
                    let (incoming_root, require_borrowed_parameter) = match &incoming {
                        DescriptorSourceOrigin::IncomingSlot(location) => (location.root, false),
                        DescriptorSourceOrigin::IncomingContents { query, .. } => {
                            (query.root, false)
                        }
                        DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                            source,
                            ..
                        }) => (*source, true),
                        _ => return None,
                    };
                    let callback_entry =
                        self.module
                            .machine(machine)?
                            .declaration
                            .as_ref()
                            .is_some_and(|declaration| {
                                self.module.interfaces.callback_applications.iter().any(
                                    |application| {
                                        declaration.same_identity_as(
                                            &self.module.identities,
                                            &application.body,
                                            &self.module.identities,
                                        ) && !is_static_interrupt_work_callback(
                                            self.module,
                                            application,
                                        )
                                    },
                                )
                            });
                    if callback_entry {
                        return None;
                    }
                    if machine == self.entry {
                        if let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                            projection,
                            ..
                        }) = &incoming
                            && !projection.path.is_empty()
                        {
                            return None;
                        }
                        let (row, parameter) = self.private_entry_roots.iter().find_map(|row| {
                            if row.machine != machine {
                                return None;
                            }
                            let parameter =
                                crate::access_view_input_parameter(self.module, row).ok()?;
                            (parameter.place == incoming_root).then_some((row, parameter))
                        })?;
                        if !self.module.access.access_view_inputs.contains(row) {
                            return None;
                        }
                        complete.push(AccessRamOrigin::PrivateEntry {
                            input: row.clone(),
                            carrier: parameter.structural_type,
                        });
                        continue;
                    }
                    let active = ancestors.descend((machine, position, owner, &incoming))?;
                    let current = self.graph.iter().find(|row| row.id == machine)?;
                    let parameter = current
                        .places
                        .iter()
                        .find(|row| row.place == incoming_root)?;
                    let DescriptorDefinition::Parameter { access, .. } = parameter.definition
                    else {
                        return None;
                    };
                    if require_borrowed_parameter && access == terminal_psi::StructuralAccess::Owned
                    {
                        return None;
                    }
                    let (caller_start, caller_end) = {
                        let index = self.ensure_callers_by_callee();
                        callee_caller_range(index, machine)
                    };
                    if caller_start == caller_end {
                        return None;
                    }
                    for edge_index in caller_start..caller_end {
                        let (_, caller, position, owner) =
                            self.callers_by_callee.as_ref()?[edge_index];
                        // The symbolic result already records the actual
                        // source at this owner's prestate. Recursive
                        // incoming substitution needs no reread at the
                        // containing terminator's earlier state.
                        let actual = self
                            .analysis
                            .substitute_call_source_at(caller, position, owner, &incoming)?;
                        self.resolve_origins(
                            caller,
                            position,
                            Some(owner),
                            actual,
                            &active,
                            complete,
                        )?;
                    }
                }
                _ => return None,
            }
        }
        (complete.len() > start_len).then_some(())
    }
}

fn is_static_interrupt_work_callback(
    module: &TerminalModule,
    application: &terminal_psi::TerminalCallbackApplication,
) -> bool {
    if application.static_machine_ordinal != 2
        || application.entry_admitted
        || application.boundary.is_some()
    {
        return false;
    }
    let Some(registrar_machine) = module.machine(application.registrar_machine) else {
        return false;
    };
    let Some(operation) = registrar_machine
        .blocks
        .iter()
        .flat_map(|block| block.operations.iter())
        .find(|operation| operation.id == application.registrar)
    else {
        return false;
    };
    let OperationKind::BoundaryCall {
        boundary,
        structural_arguments,
        ..
    } = &operation.kind
    else {
        return false;
    };
    matches!(structural_arguments.len(), 6 | 7)
        && module
            .boundary_machine(*boundary)
            .and_then(|declaration| declaration.declaration.as_ref())
            .and_then(|declaration| declaration.execution.static_interrupt_operation())
            == Some(language_core::static_interrupts::StaticInterruptOperation::Install)
}

fn canonicalize_origins(mut origins: Vec<AccessRamOrigin>) -> Option<Vec<AccessRamOrigin>> {
    if origins.is_empty() {
        return None;
    }
    if origins.len() > 1 && !origins.windows(2).all(|pair| pair[0] < pair[1]) {
        // Equal origins are interchangeable after deduplication.
        origins.sort_unstable();
        origins.dedup();
    }
    Some(origins)
}

fn callee_caller_range(edges: &[CalleeCallerEdge], callee: MachineId) -> (usize, usize) {
    let Some(&(first, _, _, _)) = edges.first() else {
        return (0, 0);
    };
    if callee < first {
        return (0, 0);
    }
    let last_index = edges.len() - 1;
    let last = edges[last_index].0;
    if callee > last {
        return (edges.len(), edges.len());
    }
    let start = if callee == first {
        0
    } else {
        1 + edges[1..last_index].partition_point(|edge| edge.0 < callee)
    };
    if callee == last {
        return (start, edges.len());
    }
    if edges[start].0 != callee {
        return (start, start);
    }
    if edges[start + 1].0 != callee {
        return (start, start + 1);
    }
    let end = start + 2 + edges[start + 2..last_index].partition_point(|edge| edge.0 == callee);
    (start, end)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::BlockId;

    fn formation(machine: u64, operation: u64, place: u64, carrier: u64) -> AccessRamOrigin {
        AccessRamOrigin::Formation(AccessRamFormation {
            machine: MachineId::new(machine).unwrap(),
            operation: OperationId::new(operation).unwrap(),
            place: PlaceId::new(place).unwrap(),
            carrier: StructuralTypeId::new(carrier).unwrap(),
        })
    }

    #[test]
    fn canonicalize_origins_sorts_dedups_and_rejects_empty() {
        assert!(canonicalize_origins(Vec::new()).is_none());
        let a = formation(1, 1, 1, 7);
        let b = formation(2, 1, 1, 7);
        let deduped = canonicalize_origins(vec![b.clone(), a.clone(), b.clone(), a.clone()])
            .expect("non-empty origins must canonicalize");
        assert_eq!(deduped, vec![a, b]);
    }

    #[test]
    fn origin_cycles_require_a_repeated_query_on_the_active_path() {
        fn follow(ancestors: &ActiveOriginQueries<'_>, first: OriginQuery<'_>, step: u32) {
            let (machine, (block, _), owner, source) = first;
            let query = (machine, (block, step), owner, source);
            let child = ancestors.descend(query).unwrap();
            if step == 65 {
                let same_source = source.clone();
                assert!(
                    child
                        .descend((machine, (block, 0), owner, &same_source))
                        .is_none()
                );
                let other_source = DescriptorSourceOrigin::IncomingSlot(DescriptorLocation {
                    root: PlaceId::new(2).unwrap(),
                    path: Vec::new(),
                });
                assert!(
                    child
                        .descend((machine, (block, step), owner, &other_source))
                        .is_some()
                );
                assert!(
                    child
                        .descend((machine, (block, step), None, source))
                        .is_some()
                );
            } else {
                follow(&child, first, step + 1);
            }
            assert!(ancestors.descend(query).is_some());
        }

        let machine = MachineId::new(u64::MAX).unwrap();
        let block = BlockId::new(1).unwrap();
        let owner = DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap());
        let source = DescriptorSourceOrigin::IncomingSlot(DescriptorLocation {
            root: PlaceId::new(1).unwrap(),
            path: Vec::new(),
        });
        follow(
            &ActiveOriginQueries::Root,
            (machine, (block, 0), Some(owner), &source),
            0,
        );
    }

    #[test]
    fn canonicalize_origins_keeps_full_width_formation_ids() {
        let high = (1u64 << 32) + 1;
        let ordered = [
            formation(1, 1, 1, 1),
            formation(1, 1, 1, high),
            formation(1, 1, high, 1),
            formation(1, high, 1, 1),
            formation(high, 1, 1, 1),
            formation(u64::MAX, 1, 1, 1),
        ];
        for rotation in 0..ordered.len() {
            let mut origins = [ordered.as_slice(), ordered.as_slice()].concat();
            origins.rotate_left(rotation);
            origins.reverse();
            let storage = origins.as_ptr();
            let unique = canonicalize_origins(origins).unwrap();
            assert_eq!(unique, ordered);
            assert_eq!(unique.as_ptr(), storage);
        }
    }

    #[test]
    fn callee_caller_range_matches_partition_points_for_every_subslice() {
        let high = (1u64 << 32) + 1;
        let caller = MachineId::new(u64::MAX).unwrap();
        let position = (BlockId::new(high).unwrap(), u32::MAX);
        let owner = DescriptorInvocationOwner::Operation(OperationId::new(high).unwrap());
        let edges = [1, 1, 1, 3, high, high, high, high, u64::MAX, u64::MAX]
            .map(|raw| (MachineId::new(raw).unwrap(), caller, position, owner));
        for start in 0..=edges.len() {
            for end in start..=edges.len() {
                let span = &edges[start..end];
                for raw in [1, 2, 3, high - 1, high, high + 1, u64::MAX] {
                    let callee = MachineId::new(raw).unwrap();
                    let first = span.partition_point(|edge| edge.0 < callee);
                    let after = span.partition_point(|edge| edge.0 <= callee);
                    assert_eq!(callee_caller_range(span, callee), (first, after));
                }
            }
        }
    }

    #[test]
    fn caller_range_preserves_distinct_cleanup_actions_on_one_edge() {
        let machine = MachineId::new(1).unwrap();
        let position = (BlockId::new(1).unwrap(), 0);
        let edge = semantic_vocabulary::EdgeId::new(u64::MAX).unwrap();
        let edges = [0, u32::MAX].map(|action_ordinal| {
            (
                machine,
                machine,
                position,
                DescriptorInvocationOwner::Cleanup {
                    edge,
                    action_ordinal,
                },
            )
        });
        let (start, end) = callee_caller_range(&edges, machine);
        assert_eq!(&edges[start..end], &edges);
        assert_ne!(edges[start].3, edges[end - 1].3);
    }

    #[test]
    fn callee_caller_range_returns_exact_contiguous_slice() {
        let machine_1 = MachineId::new(1).unwrap();
        let machine_2 = MachineId::new(2).unwrap();
        let machine_3 = MachineId::new(3).unwrap();
        let machine_9 = MachineId::new(9).unwrap();
        let pos = (BlockId::new(1).unwrap(), 0u32);
        let owner = DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap());
        let mut edges = vec![
            (machine_3, machine_1, pos, owner),
            (machine_2, machine_1, pos, owner),
            (machine_2, machine_3, pos, owner),
            (machine_1, machine_3, pos, owner),
        ];
        edges.sort_unstable_by_key(|&(callee, _, _, _)| callee);
        assert_eq!(callee_caller_range(&edges, machine_1), (0, 1));
        assert_eq!(callee_caller_range(&edges, machine_2), (1, 3));
        assert_eq!(callee_caller_range(&edges, machine_3), (3, 4));
        assert_eq!(callee_caller_range(&edges, machine_9), (4, 4));
    }

    #[test]
    fn is_static_interrupt_work_callback_accepts_only_install_work_ordinal() {
        use semantic_vocabulary::{
            BlockId, BoundaryCompletion, BoundaryRequirementKind, ContractId, EdgeId,
        };
        use terminal_psi::{
            Block, BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
            CheckedBoundaryCallable, CheckedBoundaryExecution, CheckedMachineDeclaration,
            MachineContract, NominalDeclarationIdentity, Operation, OperationResult,
            RegisterTargetApplicability, StructuralAccess, StructuralArgument,
            TerminalCallbackApplication, TerminalMachine, Terminator,
        };

        let make_module = |execution: CheckedBoundaryExecution, arg_count: usize| {
            let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
            let installer_name = identities.intern("X86StaticInterruptScope::run_with_state");
            let work_name = identities.intern("Work::run");
            let boundary_id = BoundaryMachineId::new(1).unwrap();
            let registrar_machine = MachineId::new(1).unwrap();
            let registrar_op = OperationId::new(1).unwrap();
            let block_id = BlockId::new(1).unwrap();
            let structural_arguments = (0..arg_count)
                .map(|index| StructuralArgument {
                    place: PlaceId::new((index + 1) as u64).unwrap(),
                    path: Vec::new().into(),
                    access: StructuralAccess::SharedBorrow,
                })
                .collect();
            let checked_decl = |name| CheckedMachineDeclaration {
                crypto_round: None,
                machine: NominalDeclarationIdentity::new(name),
                state: NominalDeclarationIdentity::new(name),
                semantic_declaration: name,
                parameter_types: Vec::new(),
                callable: name,
                result_type: name,
                contract: [0u8; 32],
                published_may_suspend: false,
                published_may_block: false,
                specialization: None,
            };
            let mut module = TerminalModule::declarations();
            module.identities = identities.build();
            module
                .interfaces
                .boundary_machines
                .push(BoundaryMachineDeclaration {
                    id: boundary_id,
                    declaration: Some(CheckedBoundaryCallable {
                        service_declaration: [0u8; 32],
                        source: checked_decl(installer_name),
                        execution,
                        method_arguments: Vec::new(),
                        operational_dependencies: None,
                    }),
                    numeric_intrinsic: None,
                    role: BoundaryDeclarationRole::Callable,
                    kind: BoundaryRequirementKind::Machine,
                    completion: BoundaryCompletion::NormalReturn,
                    unconditional_termination: false,
                    identity: installer_name,
                    owner: NominalDeclarationIdentity::new(installer_name),
                    attachment: None,
                    parameter_order: Vec::new(),
                    scalar_parameters: Vec::new(),
                    crash_routes: Vec::new(),
                    structural_parameters: Vec::new(),
                    result: BoundaryMachineResult::Unit,
                    result_reference_regions: Vec::new(),
                    result_lifetimes: None,
                    requires: Vec::new(),
                    normal_qualifications: Vec::new(),
                    scalar_domain_requirements: Vec::new(),
                    membership_requires: Vec::new(),
                    membership_ensures: Vec::new(),
                    scalar_requires: Vec::new(),
                    scalar_ensures: Vec::new(),
                    reference_outputs: Vec::new(),
                    program_local_root_introductions: Vec::new(),
                    content_guarantees: Vec::new(),
                    fixed_service_reach: Vec::new(),
                    service_reach_is_installation_bound: false,
                    owning_service: None,
                    published_service_ceiling: Vec::new(),
                    published_synchronous_entries: Vec::new(),
                });
            let mut block = Block::plain(
                block_id,
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new().into(),
                },
            );
            block.operations.push(Operation::unsuspended(
                registrar_op,
                OperationResult::Unit,
                OperationKind::BoundaryCall {
                    boundary: boundary_id,
                    arguments: Vec::new().into(),
                    structural_arguments,
                    completion_receipts: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                },
            ));
            module.machines.push(TerminalMachine {
                id: registrar_machine,
                assembly_target_requirement: RegisterTargetApplicability::Any,
                assembly_verbatim: false,
                attachment: None,
                ranked_scc: None,
                structural_places: Default::default(),
                call_formations: Default::default(),
                block_entry_claims: Default::default(),
                loan_completions: Default::default(),
                content_identity_reshuffles: Default::default(),
                content_partition_compositions: Default::default(),
                entry: block_id,
                blocks: vec![block].into(),
                contract: MachineContract::empty(ContractId::new(1).unwrap()),
            });
            let app = TerminalCallbackApplication {
                application_index: 0,
                registrar_machine,
                registrar: registrar_op,
                static_machine_ordinal: 2,
                requirement: "".into(),
                calling_owner_application: "".into(),
                boundary: None,
                published_contract: [0u8; 32],
                entry_admitted: false,
                body: checked_decl(work_name),
            };
            (module, app, boundary_id)
        };

        let (module7, app, boundary_id) =
            make_module(CheckedBoundaryExecution::StaticInterruptInstall, 7);
        assert!(is_static_interrupt_work_callback(&module7, &app));

        let (module6, app6, _) = make_module(CheckedBoundaryExecution::StaticInterruptInstall, 6);
        assert!(is_static_interrupt_work_callback(&module6, &app6));

        let mut wrong_ordinal = app.clone();
        wrong_ordinal.static_machine_ordinal = 1;
        assert!(!is_static_interrupt_work_callback(&module7, &wrong_ordinal));

        let mut handler_entry = app.clone();
        handler_entry.entry_admitted = true;
        assert!(!is_static_interrupt_work_callback(&module7, &handler_entry));

        let mut with_boundary = app.clone();
        with_boundary.boundary = Some(boundary_id);
        assert!(!is_static_interrupt_work_callback(&module7, &with_boundary));

        let (module5, app5, _) = make_module(CheckedBoundaryExecution::StaticInterruptInstall, 5);
        assert!(!is_static_interrupt_work_callback(&module5, &app5));

        let (module_ctx, app_ctx, _) =
            make_module(CheckedBoundaryExecution::StaticInterruptContext, 7);
        assert!(!is_static_interrupt_work_callback(&module_ctx, &app_ctx));
    }
}
