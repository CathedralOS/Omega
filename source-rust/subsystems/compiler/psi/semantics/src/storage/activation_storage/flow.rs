use semantic_vocabulary::{
    ClaimId, MachineId, OperationId, PlaceId, StructuralCaseId, StructuralTypeId,
};
use terminal_psi::StructuralResultClaimBinding;
use terminal_psi::{
    OperationKind as O, StructuralAccess, StructuralArgument, StructuralPathSegment as P,
    StructuralTypeShape, TerminalMachine, TerminalModule, Terminator,
};

type Place = terminal_psi::types::descriptor_locations::DescriptorLocation<PlaceId, P>;
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Live {
    site: OperationId,
    bound: u64,
    place: Place,
    claim: ClaimId,
    pending: Option<(Place, StructuralCaseId)>,
    counts_demand: bool,
    split_origin: Option<OperationId>,
    split_role: u8,
}
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Loan {
    site: OperationId,
    place: Place,
    origin: OperationId,
    parents: Vec<OperationId>,
}
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
struct State {
    live: Vec<Live>,
    loans: Vec<Loan>,
}

trait PlaceExt {
    fn argument(argument: &StructuralArgument) -> Self;
    fn under(&self, parent: &Self) -> bool;
    fn relocated(&self, source: &Self, destination: &Self) -> Self;
}

impl PlaceExt for Place {
    fn argument(argument: &StructuralArgument) -> Self {
        Self {
            root: argument.place,
            path: argument.path.clone(),
        }
    }
    fn under(&self, parent: &Self) -> bool {
        parent.contains(self)
    }
    fn relocated(&self, source: &Self, destination: &Self) -> Self {
        self.transported(source, destination)
            .expect("relocated place must lie under source")
    }
}

impl State {
    fn validate_paths(
        &self,
        types: &[terminal_psi::StructuralTypeDeclaration],
        roots: &[(PlaceId, StructuralTypeId)],
        claim_types: &[StructuralTypeId],
    ) -> Result<(), &'static str> {
        if self.live.is_empty() && self.loans.is_empty() {
            return Ok(());
        }
        let tip = |place: &Place| -> Result<StructuralTypeId, &'static str> {
            if place.path.len() > types.len().saturating_mul(2)
                || place
                    .path
                    .iter()
                    .any(|segment| !matches!(segment, P::Field(_) | P::Case(_) | P::FixedIndex(_)))
            {
                return Err("activation transport requires a finite inline carrier path");
            }
            let root = roots
                .binary_search_by_key(&place.root, |(id, _)| *id)
                .ok()
                .map(|index| roots[index].1)
                .ok_or("activation carrier has no typed root declaration")?;
            crate::runtime_structural_path_tip(types.iter(), root, &place.path)
                .map(|row| row.id)
                .ok_or("activation transport has an invalid typed carrier path")
        };
        for live in &self.live {
            let mut id = tip(&live.place)?;
            let mut seen = Vec::new();
            while claim_types.binary_search(&id).is_err() {
                if seen.contains(&id) {
                    return Err("activation carrier alias contains a cycle");
                }
                seen.push(id);
                id = terminal_psi::find_structural_type(types, id)
                    .and_then(|row| row.quotient_carrier)
                    .ok_or("activation custody no longer names its exact claim carrier")?;
            }
            if let Some((subject, _)) = &live.pending {
                tip(subject)?;
            }
        }
        for loan in &self.loans {
            tip(&loan.place)?;
        }
        Ok(())
    }
    fn select(&mut self, place: &Place, case: StructuralCaseId, positive: bool) {
        self.live.retain_mut(|live| {
            let Some((subject, established)) = &live.pending else {
                return true;
            };
            if subject != place {
                return true;
            }
            let active = (*established == case) == positive;
            if active {
                live.pending = None;
                live.counts_demand = true;
            }
            active
        });
    }
    fn has_site(&self, place: &Place) -> bool {
        self.live
            .iter()
            .any(|live| live.place.under(place) || place.under(&live.place))
            || self
                .loans
                .iter()
                .any(|loan| loan.place.under(place) || place.under(&loan.place))
    }
    fn sites(&self, place: &Place) -> Vec<OperationId> {
        let mut sites: Vec<_> = self
            .live
            .iter()
            .filter(|live| live.place.under(place) || place.under(&live.place))
            .map(|live| live.site)
            .chain(
                self.loans
                    .iter()
                    .filter(|loan| loan.place.under(place) || place.under(&loan.place))
                    .map(|loan| loan.site),
            )
            .collect();
        if sites.len() > 1 {
            sites.sort_unstable();
            sites.dedup();
        }
        sites
    }
    fn assemble(&mut self, source: &Place, destination: &Place) {
        if self.loans.is_empty() {
            self.relocate(source, destination);
            return;
        }
        let originals: Vec<_> = self
            .loans
            .iter()
            .filter(|loan| loan.place.under(source))
            .cloned()
            .collect();
        self.relocate(source, destination);
        self.loans.extend(originals);
    }
    fn copy_value(&mut self, source: &Place, destination: &Place) -> Result<(), &'static str> {
        if !self.live.is_empty() || !self.loans.is_empty() {
            let mut prefix = Place {
                root: source.root,
                path: Vec::with_capacity(source.path.len()),
            };
            let mut inline = true;
            for segment in &source.path {
                if matches!(segment, P::Referent) && self.has_site(&prefix) {
                    return Err(
                        "activation-bearing copy needs exact reference backing correspondence",
                    );
                }
                if inline {
                    match segment {
                        P::Field(_) | P::Case(_) | P::FixedIndex(_) => {
                            prefix.path.push(segment.clone());
                        }
                        _ => inline = false,
                    }
                }
            }
        }
        if self.live.iter().any(|live| live.place.under(source)) {
            return Err("activation claim cannot be copied");
        }
        if self.loans.is_empty() {
            return Ok(());
        }
        let copies: Vec<_> = self
            .loans
            .iter()
            .filter(|loan| loan.place.under(source))
            .map(|loan| Loan {
                site: loan.site,
                place: loan.place.relocated(source, destination),
                origin: loan.origin,
                parents: loan.parents.clone(),
            })
            .collect();
        self.loans.extend(copies);
        Ok(())
    }
    fn relocate(&mut self, source: &Place, destination: &Place) {
        for live in &mut self.live {
            if live.place.under(source) {
                live.place = live.place.relocated(source, destination);
            }
            if let Some((subject, _)) = &mut live.pending
                && subject.under(source)
            {
                *subject = subject.relocated(source, destination);
            }
        }
        for loan in &mut self.loans {
            if loan.place.under(source) {
                loan.place = loan.place.relocated(source, destination);
            }
        }
    }
    fn parents(&self, source: &Place) -> Vec<OperationId> {
        let mut parents: Vec<_> = self
            .loans
            .iter()
            .filter(|loan| loan.place.under(source) || source.under(&loan.place))
            .flat_map(|loan| std::iter::once(loan.origin).chain(loan.parents.iter().copied()))
            .collect();
        if parents.len() > 1 {
            parents.sort_unstable();
            parents.dedup();
        }
        parents
    }
    fn formation_is_live(&self, origin: OperationId) -> bool {
        self.loans
            .iter()
            .any(|loan| loan.origin == origin || loan.parents.contains(&origin))
    }
    fn retire_carriers(&mut self, place: &Place) {
        self.loans.retain(|loan| !loan.place.under(place));
    }
    fn close_loans(&mut self, place: &Place) -> Result<(), &'static str> {
        if self.loans.is_empty() {
            return Ok(());
        }
        let mut ended: Vec<_> = self
            .loans
            .iter()
            .filter(|loan| loan.place.under(place))
            .map(|loan| loan.origin)
            .filter(|origin| {
                !self
                    .loans
                    .iter()
                    .any(|loan| loan.origin == *origin && !loan.place.under(place))
            })
            .collect();
        if ended.is_empty() {
            self.retire_carriers(place);
            return Ok(());
        }
        if ended.len() > 1 {
            ended.sort_unstable();
            ended.dedup();
        }
        if self
            .loans
            .iter()
            .filter(|loan| !loan.place.under(place))
            .any(|loan| {
                loan.parents
                    .iter()
                    .any(|parent| ended.binary_search(parent).is_ok())
            })
        {
            return Err("activation parent loan cannot end before its derived child loan");
        }
        self.retire_carriers(place);
        Ok(())
    }
    fn rebind_claims(&mut self, claims: &[StructuralResultClaimBinding], root: PlaceId) {
        for live in &mut self.live {
            if live.place.root == root
                && let Some(binding) = claims
                    .iter()
                    .find(|binding| binding.path == live.place.path)
            {
                live.claim = binding.claim;
            }
        }
    }
}

fn contains_claim(
    types: &[terminal_psi::StructuralTypeDeclaration],
    ty: StructuralTypeId,
    claim_types: &[StructuralTypeId],
    visiting: &mut Vec<StructuralTypeId>,
) -> bool {
    if visiting.contains(&ty) {
        return false;
    }
    let Some(row) = terminal_psi::find_structural_type(types, ty) else {
        return false;
    };
    if claim_types.binary_search(&ty).is_ok() {
        return true;
    }
    visiting.push(ty);
    let result = row
        .quotient_carrier
        .is_some_and(|carrier| contains_claim(types, carrier, claim_types, visiting))
        || row
            .shape
            .fields()
            .filter_map(|field| field.field_type.as_structural())
            .any(|ty| contains_claim(types, ty, claim_types, visiting))
        || matches!(&row.shape, StructuralTypeShape::FixedArray {element, length} if *length != terminal_psi::ArrayExtent::Literal(0) && contains_claim(types, *element, claim_types, visiting));
    visiting.pop();
    result
}

fn field_segment(
    types: &[terminal_psi::StructuralTypeDeclaration],
    id: semantic_vocabulary::StructuralFieldId,
) -> Result<P, &'static str> {
    let mut identity = None;
    for ty in types {
        for field in ty.shape.fields().filter(|field| field.id == id) {
            if identity.is_some_and(|found| found != field.identity) {
                return Err("activation field identity is ambiguous");
            }
            identity = Some(field.identity);
        }
    }
    identity
        .map(P::Field)
        .ok_or("activation transport field is absent")
}

fn referenced_subject(blocks: &[terminal_psi::Block], mut place: Place) -> Place {
    let formations = blocks
        .iter()
        .map(|block| block.operations.len())
        .sum::<usize>();
    for _ in 0..formations {
        let Some((P::Referent, rest)) = place.path.split_first() else {
            break;
        };
        let source = blocks
            .iter()
            .flat_map(|block| &block.operations)
            .find_map(|operation| match &operation.kind {
                O::EstablishReference {
                    source,
                    storage: None,
                } if operation
                    .result
                    .structural()
                    .is_some_and(|result| result.place == place.root) =>
                {
                    Some(source)
                }
                _ => None,
            });
        let Some(source) = source else {
            break;
        };
        let mut path = source.path.clone();
        path.extend_from_slice(rest);
        place = Place {
            root: source.place,
            path,
        };
    }
    place
}

fn call_arguments(kind: &O) -> Option<&[StructuralArgument]> {
    match kind {
        O::CallUnit {
            structural_arguments,
            ..
        }
        | O::CallStructuralScalar {
            structural_arguments,
            ..
        }
        | O::CallStructural {
            structural_arguments,
            ..
        }
        | O::CallStructuralWithScalarArguments {
            structural_arguments,
            ..
        }
        | O::BoundaryCall {
            structural_arguments,
            ..
        } => Some(structural_arguments),
        _ => None,
    }
}

pub fn validate_machine(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Result<u64, &'static str> {
    ModuleActivation::new(module)?.validate_machine(machine)
}

pub fn validate_module(module: &TerminalModule) -> Result<(), &'static str> {
    let prepared = ModuleActivation::new(module)?;
    for machine in &module.machines {
        prepared.validate_machine(machine)?;
    }
    Ok(())
}

struct ModuleActivation<'module> {
    module: &'module TerminalModule,
    claim_types: Vec<StructuralTypeId>,
    known: Vec<MachineId>,
    suspending: Vec<MachineId>,
}

fn may_suspend(
    operation: &terminal_psi::Operation,
    known: &[MachineId],
    machines: &[MachineId],
) -> bool {
    operation.suspension_crossing.is_some()
        || matches!(operation.kind, O::BoundaryCall { .. })
        || operation.kind.direct_callee().is_some_and(|callee| {
            known.binary_search(&callee).is_err() || machines.binary_search(&callee).is_ok()
        })
}

impl<'module> ModuleActivation<'module> {
    fn new(module: &'module TerminalModule) -> Result<Self, &'static str> {
        let mut claim_types = module
            .machines
            .iter()
            .flat_map(|machine| &machine.blocks)
            .flat_map(|block| &block.operations)
            .filter(|operation| matches!(operation.kind, O::EstablishActivationClaim { .. }))
            .map(|operation| {
                super::activation_claim_shape(module, operation).map(|shape| shape.claim_type)
            })
            .collect::<Result<Vec<_>, _>>()?;
        if claim_types.len() > 1 {
            claim_types.sort_unstable();
            claim_types.dedup();
        }
        let mut known: Vec<_> = module.machines.iter().map(|machine| machine.id).collect();
        if known.len() > 1 {
            if !known.is_sorted() {
                known.sort_unstable();
            }
            known.dedup();
        }
        let mut suspending: Vec<MachineId> = Vec::new();
        loop {
            let additions: Vec<_> = module
                .machines
                .iter()
                .filter(|machine| {
                    suspending.binary_search(&machine.id).is_err()
                        && (machine
                            .blocks
                            .iter()
                            .flat_map(|block| &block.operations)
                            .any(|operation| may_suspend(operation, &known, &suspending))
                            || machine.blocks.iter().any(|block| {
                                block.terminator.cleanup_rosters().flat_map(|(_, actions)| actions).any(|action| {
                                    matches!(action, terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup)
                                        if known.binary_search(&cleanup.cleanup_machine).is_err()
                                            || suspending.binary_search(&cleanup.cleanup_machine).is_ok())
                                })
                            }))
                })
                .map(|machine| machine.id)
                .collect();
            if additions.is_empty() {
                break;
            }
            suspending.extend(additions);
            if suspending.len() > 1 {
                suspending.sort_unstable();
                suspending.dedup();
            }
        }
        Ok(Self {
            module,
            claim_types,
            known,
            suspending,
        })
    }

    fn validate_machine(&self, machine: &TerminalMachine) -> Result<u64, &'static str> {
        let mut crossings: Vec<_> = machine
            .blocks
            .iter()
            .flat_map(|block| &block.operations)
            .filter(|operation| may_suspend(operation, &self.known, &self.suspending))
            .map(|operation| operation.id)
            .collect();
        crossings.sort_unstable();
        crossings.dedup();
        validate_flow(
            &self.module.types.structural_types,
            &machine.structural_parameters,
            &machine.block_entry_claims,
            machine.entry,
            &machine.blocks,
            &self.claim_types,
            &|operation| crossings.binary_search(&operation).is_ok(),
            &|callee| {
                self.known.binary_search(&callee).is_err()
                    || self.suspending.binary_search(&callee).is_ok()
            },
        )
    }
}
pub(crate) fn validate_flow(
    types: &[terminal_psi::StructuralTypeDeclaration],
    structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
    block_entry_claims: &[terminal_psi::EntryClaim],
    entry: semantic_vocabulary::BlockId,
    blocks: &[terminal_psi::Block],
    claim_types: &[StructuralTypeId],
    may_suspend: &dyn Fn(OperationId) -> bool,
    machine_may_suspend: &dyn Fn(MachineId) -> bool,
) -> Result<u64, &'static str> {
    if !claim_types.is_empty()
        && structural_parameters.iter().any(|parameter| {
            parameter.access == StructuralAccess::Owned
                && contains_claim(
                    types,
                    parameter.structural_type,
                    claim_types,
                    &mut Vec::new(),
                )
        })
    {
        return Err("an owned activation claim cannot enter another activation");
    }
    let mut roots: Vec<(PlaceId, StructuralTypeId)> = structural_parameters
        .iter()
        .map(|parameter| (parameter.place, parameter.structural_type))
        .chain(blocks.iter().flat_map(|block| {
            block
                .structural_parameters
                .iter()
                .map(|parameter| (parameter.place, parameter.structural_type))
        }))
        .chain(
            blocks
                .iter()
                .flat_map(|block| &block.operations)
                .filter_map(|operation| operation.result.structural())
                .map(|result| (result.place, result.structural_type)),
        )
        .collect();
    if !roots.is_sorted_by_key(|(id, _)| *id) {
        roots.sort_unstable_by_key(|(id, _)| *id);
    }
    if roots
        .windows(2)
        .any(|pair| pair[0].0 == pair[1].0 && pair[0].1 != pair[1].1)
    {
        return Err("activation carrier root has inconsistent structural types");
    }
    roots.dedup_by_key(|(id, _)| *id);
    let mut locals: Vec<_> = blocks
        .iter()
        .flat_map(|block| &block.operations)
        .filter(|operation| matches!(operation.kind, O::EstablishStructuralLocal { .. }))
        .filter_map(|operation| operation.result.structural())
        .map(|result| result.place)
        .collect();
    locals.sort_unstable();
    locals.dedup();
    let mut blocks_by_id: Vec<&terminal_psi::Block> = blocks.iter().collect();
    if !blocks_by_id.is_sorted_by_key(|row| row.id) {
        blocks_by_id.sort_unstable_by_key(|row| row.id);
    }
    let mut work = vec![(entry, State::default())];
    let mut seen: Vec<(semantic_vocabulary::BlockId, State)> = Vec::new();
    let mut maximum = 0;
    let mut observations: Vec<_> = blocks
        .iter()
        .flat_map(|block| &block.operations)
        .filter_map(|op| {
            let O::StructuralCaseMembership { source, path, case } = &op.kind else {
                return None;
            };
            Some((
                op.result.scalar()?.id,
                (
                    referenced_subject(
                        blocks,
                        Place {
                            root: *source,
                            path: path.clone(),
                        },
                    ),
                    *case,
                ),
            ))
        })
        .collect();
    observations.sort_unstable_by_key(|(value, _)| *value);
    while let Some((block, mut state)) = work.pop() {
        state.validate_paths(types, &roots, claim_types)?;
        let key = (block, state.clone());
        if seen.last().is_some_and(|last| *last < key) {
            seen.push(key);
        } else {
            match seen.binary_search(&key) {
                Ok(_) => continue,
                Err(position) => seen.insert(position, key),
            }
        }
        let block = blocks_by_id
            .binary_search_by_key(&block, |row| row.id)
            .map(|block_index| blocks_by_id[block_index])
            .map_err(|_| "activation control target is absent")?;
        for operation in &block.operations {
            if !state.live.is_empty()
                && (operation.suspension_crossing.is_some() || may_suspend(operation.id))
                && state.live.iter().any(|live| live.pending.is_some())
            {
                return Err("live activation claims at suspension exceed this serial realization");
            }
            if (!state.live.is_empty() || !state.loans.is_empty())
                && let Some(arguments) = call_arguments(&operation.kind)
            {
                if operation.result.structural().is_some()
                    && arguments.iter().any(|argument| {
                        let from = Place::argument(argument);
                        state.live.iter().any(|live| live.place.under(&from))
                            || state.loans.iter().any(|loan| loan.place.under(&from))
                    })
                {
                    return Err(
                        "activation-derived structural call result needs a retained origin mapping",
                    );
                }
                if arguments.iter().any(|argument| {
                    argument.access == StructuralAccess::Owned
                        && state
                            .live
                            .iter()
                            .any(|live| live.place.under(&Place::argument(argument)))
                }) {
                    return Err(
                        "an owned activation claim cannot transfer to another activation or provider",
                    );
                }
            }
            match &operation.kind {
                O::EstablishActivationClaim {
                    bound,
                    established_case,
                    ..
                } => {
                    super::activation_claim_shape_in(types, operation)?;
                    if state.live.iter().any(|live| live.site == operation.id) {
                        return Err(
                            "simultaneous live instances of one activation site exceed this serial realization",
                        );
                    }
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation result is missing")?;
                    let [binding] = result.claims.as_slice() else {
                        return Err("activation result has no unique claim");
                    };
                    state.live.push(Live {
                        site: operation.id,
                        bound: *bound,
                        claim: binding.claim,
                        place: Place {
                            root: result.place,
                            path: binding.path.clone(),
                        },
                        pending: Some((
                            Place {
                                root: result.place,
                                path: Vec::new(),
                            },
                            *established_case,
                        )),
                        counts_demand: true,
                        split_origin: None,
                        split_role: 0,
                    });
                }
                O::SplitActivationClaim {
                    source,
                    bound_at,
                    covered_case,
                    rejected_case,
                    ..
                } => {
                    let place = Place::argument(source);
                    let position = state
                        .live
                        .iter()
                        .position(|live| live.place == place && live.pending.is_none())
                        .ok_or("activation claim split has no established parent")?;
                    let parent = state.live.remove(position);
                    if state.loans.iter().any(|loan| loan.site == parent.site) {
                        return Err(
                            "activation claim cannot split while a captured loan remains live",
                        );
                    }
                    if *bound_at == 0 || *bound_at >= parent.bound {
                        return Err("activation claim split does not cover its parent");
                    }
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation split result is missing")?;
                    let root = Place {
                        root: result.place,
                        path: Vec::new(),
                    };
                    let binding = |role: u8| {
                        result.claims.iter().find(|binding| {
                            let covered = binding.path.iter().any(
                                |segment| matches!(segment, P::Case(case) if case == covered_case),
                            );
                            match role {
                                1 | 2 => covered,
                                _ => !covered,
                            }
                        })
                    };
                    let Some(lower_binding) = binding(1) else {
                        return Err("activation split result has no lower child");
                    };
                    let Some(upper_binding) = result.claims.iter().find(|candidate| {
                        candidate.claim != lower_binding.claim
                            && candidate.path.iter().any(
                                |segment| matches!(segment, P::Case(case) if case == covered_case),
                            )
                    }) else {
                        return Err("activation split result has no upper child");
                    };
                    let Some(restored) = result.claims.iter().find(|candidate| {
                        candidate.path.iter().any(
                            |segment| matches!(segment, P::Case(case) if case == rejected_case),
                        )
                    }) else {
                        return Err("activation split result has no restored parent");
                    };
                    let child = |bound, binding: &StructuralResultClaimBinding, role| Live {
                        site: parent.site,
                        bound,
                        claim: binding.claim,
                        place: Place {
                            root: result.place,
                            path: binding.path.clone(),
                        },
                        pending: Some((root.clone(), *covered_case)),
                        counts_demand: true,
                        split_origin: Some(operation.id),
                        split_role: role,
                    };
                    state.live.push(child(*bound_at, lower_binding, 1));
                    state
                        .live
                        .push(child(parent.bound - *bound_at, upper_binding, 2));
                    state.live.push(Live {
                        site: parent.site,
                        bound: parent.bound,
                        claim: restored.claim,
                        place: Place {
                            root: result.place,
                            path: restored.path.clone(),
                        },
                        pending: Some((root, *rejected_case)),
                        counts_demand: false,
                        split_origin: parent.split_origin,
                        split_role: parent.split_role,
                    });
                }
                O::MergeActivationClaim {
                    lower,
                    upper,
                    covered_case,
                    rejected_case,
                    ..
                } => {
                    let lower_place = Place::argument(lower);
                    let upper_place = Place::argument(upper);
                    if state.live.len() < 2 {
                        return Err("activation claim merge is not that split");
                    }
                    let upper_live = state.live.pop().expect("upper child");
                    let lower_live = state.live.pop().expect("lower child");
                    if lower_live.place != lower_place
                        || upper_live.place != upper_place
                        || lower_live.pending.is_some()
                        || upper_live.pending.is_some()
                        || lower_live.split_role != 1
                        || upper_live.split_role != 2
                        || lower_live.split_origin.is_none()
                        || lower_live.split_origin != upper_live.split_origin
                        || lower_live.bound + upper_live.bound == 0
                    {
                        return Err("activation claim merge is not that split");
                    }
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation merge result is missing")?;
                    let root = Place {
                        root: result.place,
                        path: Vec::new(),
                    };
                    let covered = result
                        .claims
                        .iter()
                        .find(|binding| {
                            binding.path.iter().any(
                                |segment| matches!(segment, P::Case(case) if case == covered_case),
                            )
                        })
                        .ok_or("activation merge result has no restored parent")?;
                    let rejected = result
                        .claims
                        .iter()
                        .filter(|binding| {
                            binding.path.iter().any(
                                |segment| matches!(segment, P::Case(case) if case == rejected_case),
                            )
                        })
                        .collect::<Vec<_>>();
                    let [rejected_lower, rejected_upper] = rejected.as_slice() else {
                        return Err("activation merge result has no returned children");
                    };
                    state.live.push(Live {
                        site: lower_live.site,
                        bound: lower_live.bound + upper_live.bound,
                        claim: covered.claim,
                        place: Place {
                            root: result.place,
                            path: covered.path.clone(),
                        },
                        pending: Some((root.clone(), *covered_case)),
                        counts_demand: true,
                        split_origin: None,
                        split_role: 0,
                    });
                    for (child, binding) in
                        [(&lower_live, rejected_lower), (&upper_live, rejected_upper)]
                    {
                        state.live.push(Live {
                            site: child.site,
                            bound: child.bound,
                            claim: binding.claim,
                            place: Place {
                                root: result.place,
                                path: binding.path.clone(),
                            },
                            pending: Some((root.clone(), *rejected_case)),
                            counts_demand: false,
                            split_origin: child.split_origin,
                            split_role: child.split_role,
                        });
                    }
                }
                O::ReleaseActivationClaim { source, claim } => {
                    let place = Place::argument(source);
                    let Some(live) = state.live.last() else {
                        return Err("activation release has no claim owned by this activation");
                    };
                    let same_home = live.claim == *claim
                        || !state.live.iter().any(|other| other.claim == *claim);
                    if live.place != place || live.pending.is_some() || !same_home {
                        return Err(
                            "activation claims must release in reverse establishment order in their owning activation",
                        );
                    }
                    if state.loans.iter().any(|loan| loan.site == live.site) {
                        return Err(
                            "activation claim cannot release while a captured loan remains live",
                        );
                    }
                    state.live.pop();
                }
                O::EstablishRecord { fields } | O::EstablishStructuralCase { fields, .. } => {
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation aggregate lost its result")?;
                    for field in fields {
                        if let terminal_psi::RecordFieldValue::Structural(argument) = &field.value {
                            let mut path = Vec::new();
                            if let O::EstablishStructuralCase { result_case, .. } = operation.kind {
                                path.push(P::Case(result_case));
                            }
                            path.push(field_segment(types, field.field)?);
                            state.assemble(
                                &Place::argument(argument),
                                &Place {
                                    root: result.place,
                                    path,
                                },
                            );
                        }
                    }
                    state.rebind_claims(&result.claims, result.place);
                }
                O::EstablishStructuralArray { elements } => {
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation array lost its result")?;
                    for (index, argument) in elements.iter().enumerate() {
                        state.assemble(
                            &Place::argument(argument),
                            &Place {
                                root: result.place,
                                path: vec![P::FixedIndex(index as u64)],
                            },
                        );
                    }
                    state.rebind_claims(&result.claims, result.place);
                }
                O::MoveStructuralField {
                    source,
                    path,
                    field,
                } => {
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation field move lost its result")?;
                    let mut path = path.clone();
                    if let Some(field) = field {
                        path.push(field_segment(types, *field)?);
                    }
                    state.relocate(
                        &Place {
                            root: *source,
                            path,
                        },
                        &Place {
                            root: result.place,
                            path: Vec::new(),
                        },
                    );
                    state.rebind_claims(&result.claims, result.place);
                }
                O::StoreStructuralField {
                    destination,
                    path,
                    field,
                    value,
                    ..
                } => {
                    // A local this activation established is activation-local
                    // storage; a store through a referent may reach survivor
                    // or provider storage (activation_storage.md, "Custody").
                    if !state.sites(&Place::argument(value)).is_empty()
                        && (locals.binary_search(destination).is_err()
                            || path.iter().any(|segment| matches!(segment, P::Referent)))
                    {
                        return Err(
                            "activation-bearing store needs proof of activation-local destination storage",
                        );
                    }
                    let mut path = path.clone();
                    if let Some(field) = field {
                        path.push(field_segment(types, *field)?);
                    }
                    state.relocate(
                        &Place::argument(value),
                        &Place {
                            root: *destination,
                            path,
                        },
                    );
                }
                O::StructuralLeafCopy { source, .. } | O::StructuralCaseLeafCopy { source, .. } => {
                    let path = match &operation.kind {
                        O::StructuralLeafCopy { path, .. } => path.clone(),
                        O::StructuralCaseLeafCopy { path, .. } => {
                            let root = roots
                                .binary_search_by_key(source, |(id, _)| *id)
                                .ok()
                                .map(|index| roots[index].1)
                                .ok_or("activation copy has no typed source root")?;
                            crate::canonical_structural_storage_path(types.iter(), root, path)
                                .ok_or("activation copy has an invalid canonical source path")?
                        }
                        _ => return Err("activation copy lost its source path"),
                    };
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation loan copy lost its result")?;
                    state.copy_value(
                        &Place {
                            root: *source,
                            path,
                        },
                        &Place {
                            root: result.place,
                            path: Vec::new(),
                        },
                    )?;
                }
                O::TransformContent {
                    source, parents, ..
                } => {
                    if std::iter::once(source).chain(parents).any(|argument| {
                        let from = Place::argument(argument);
                        state.live.iter().any(|live| live.place.under(&from))
                            || state.loans.iter().any(|loan| loan.place.under(&from))
                    }) {
                        return Err(
                            "activation-bearing content transformation exceeds this serial realization",
                        );
                    }
                }
                O::StructuralByteViewFieldStore {
                    destination,
                    path,
                    field,
                    source,
                    ..
                } => {
                    let mut path = path.clone();
                    if let Some(field) = field {
                        path.push(field_segment(types, *field)?);
                    }
                    let destination = Place {
                        root: *destination,
                        path,
                    };
                    let source = Place {
                        root: *source,
                        path: Vec::new(),
                    };
                    let parents = state.parents(&source);
                    let captured: Vec<_> = state
                        .sites(&source)
                        .into_iter()
                        .map(|site| Loan {
                            site,
                            place: destination.clone(),
                            origin: operation.id,
                            parents: parents.clone(),
                        })
                        .collect();
                    if state.formation_is_live(operation.id) {
                        return Err(
                            "serial activation replay cannot conflate live occurrences of one loan formation",
                        );
                    }
                    state.retire_carriers(&destination);
                    state.loans.extend(captured);
                }
                // Decomposition retires only the nominal wrapper.
                // Activation claims and captured loans stay at their
                // exact component paths until an ordinary transfer.
                O::DecomposeStructuralValue { subject } => {
                    if operation.result != terminal_psi::OperationResult::Unit
                        || subject.access != StructuralAccess::Owned
                        || subject.path.contains(&P::Referent)
                    {
                        return Err("activation decomposition has no exact owned subject");
                    }
                }
                O::MoveStructuralValue { source } => {
                    let result = operation
                        .result
                        .structural()
                        .ok_or("activation transport lost its result")?;
                    state.relocate(
                        &Place::argument(source),
                        &Place {
                            root: result.place,
                            path: Vec::new(),
                        },
                    );
                    state.rebind_claims(&result.claims, result.place);
                }
                O::ByteSequenceSubslice { source, .. }
                | O::ElementViewSubslice { source, .. }
                | O::ElementViewFixedArray { source, .. }
                | O::EstablishReference { source, .. }
                | O::EstablishAccessReference { source, .. }
                | O::EstablishElementView { source, .. }
                | O::EstablishMutableElementView { source, .. } => {
                    if state.formation_is_live(operation.id) {
                        return Err(
                            "serial activation replay cannot conflate live occurrences of one loan formation",
                        );
                    }
                    let parents = state.parents(&Place::argument(source));
                    for site in state.sites(&Place::argument(source)) {
                        let result = operation
                            .result
                            .structural()
                            .ok_or("activation loan lost its descriptor")?;
                        state.loans.push(Loan {
                            site,
                            place: Place {
                                root: result.place,
                                path: Vec::new(),
                            },
                            origin: operation.id,
                            parents: parents.clone(),
                        });
                    }
                }
                O::ReleaseReference { source, path } => {
                    let place = Place {
                        root: *source,
                        path: path.clone(),
                    };
                    state.close_loans(&place)?;
                }
                _ => {}
            }
            state.validate_paths(types, &roots, claim_types)?;
            if let Some(result) = operation.result.structural()
                && contains_claim(types, result.structural_type, claim_types, &mut Vec::new())
                && !matches!(
                    operation.kind,
                    O::EstablishActivationClaim { .. }
                        | O::SplitActivationClaim { .. }
                        | O::MergeActivationClaim { .. }
                        | O::EstablishRecord { .. }
                        | O::EstablishStructuralCase { .. }
                        | O::EstablishStructuralArray { .. }
                        | O::MoveStructuralValue { .. }
                        | O::MoveStructuralField { .. }
                        | O::EstablishStructuralLocal { .. }
                )
            {
                return Err(
                    "activation-bearing result has no authenticated establishment or owned transport",
                );
            }
            let branch = crate::resource_bounds::ActivationClaimBranch::trunk();
            let demand = crate::resource_bounds::compose_claim_bounds(
                state
                    .live
                    .iter()
                    .filter(|live| live.counts_demand)
                    .map(|live| crate::resource_bounds::ClaimBoundRow {
                        bound: Some(live.bound),
                        alignment: 1,
                        branch: &branch,
                    }),
            )
            .map_err(|_| "activation co-live bound leaves closed stack demand open")?;
            maximum = maximum.max(demand);
        }
        let edges = block.terminator.successor_edges();
        let arguments = block.terminator.successor_block_arguments();
        if edges.is_empty() && !state.live.is_empty() {
            return Err(
                "activation claims cannot escape or remain live when their activation unwinds",
            );
        }
        for (index, (edge, target)) in edges.into_iter().enumerate() {
            let arguments = arguments.get(index).copied().unwrap_or(&[]);
            let mut next = state.clone();
            match &block.terminator {
                Terminator::StructuralCase {
                    source,
                    path,
                    cases,
                } => {
                    let case = cases
                        .iter()
                        .find(|case| case.edge == edge)
                        .ok_or("activation case edge is absent")?;
                    next.select(
                        &referenced_subject(
                            blocks,
                            Place {
                                root: *source,
                                path: path.clone(),
                            },
                        ),
                        case.case,
                        true,
                    );
                }
                Terminator::Conditional {
                    condition,
                    when_true,
                    ..
                } => {
                    if let Ok(index) =
                        observations.binary_search_by_key(condition, |(value, _)| *value)
                    {
                        let (place, case) = &observations[index].1;
                        next.select(place, *case, when_true.edge == edge);
                    }
                }
                _ => {}
            }
            let target_block = blocks
                .iter()
                .find(|block| block.id == target)
                .ok_or("activation target block is absent")?;
            let before = next.clone();
            let mut captured = Vec::new();
            for (argument, parameter) in arguments.iter().zip(&target_block.structural_parameters) {
                let source = Place::argument(argument);
                let destination = Place {
                    root: parameter.place,
                    path: Vec::new(),
                };
                captured.extend(
                    before
                        .loans
                        .iter()
                        .filter(|loan| loan.place.under(&source))
                        .map(|loan| Loan {
                            place: loan.place.relocated(&source, &destination),
                            ..loan.clone()
                        }),
                );
            }
            for (argument, parameter) in arguments.iter().zip(&target_block.structural_parameters) {
                if parameter.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted {
                    next.retire_carriers(&Place::argument(argument));
                }
            }
            let actions = block
                .terminator
                .cleanup_rosters()
                .find(|(candidate, _)| *candidate == edge)
                .map_or(&[][..], |(_, actions)| actions);
            for action in actions {
                use terminal_psi::TerminalAffineCleanupAction as C;
                let retired = match action {
                    C::RetireHome(root) | C::DiscardRoot(root) => Place {
                        root: *root,
                        path: Vec::new(),
                    },
                    C::DiscardResidual(discard) => Place {
                        root: discard.place,
                        path: discard.path.clone(),
                    },
                    C::InvokeOwned(cleanup) => {
                        if machine_may_suspend(cleanup.cleanup_machine)
                            && next.live.iter().any(|live| live.pending.is_some())
                        {
                            return Err(
                                "activation claim cannot remain live across a possible suspension in nominal cleanup",
                            );
                        }
                        let root = Place::argument(&cleanup.subject);
                        if !next.sites(&root).is_empty() {
                            return Err(
                                "activation-bearing nominal cleanup needs explicit claim and loan disposition",
                            );
                        }
                        root
                    }
                };
                next.retire_carriers(&retired);
            }
            for (argument, parameter) in arguments.iter().zip(&target_block.structural_parameters) {
                let source = Place::argument(argument);
                let destination = Place {
                    root: parameter.place,
                    path: Vec::new(),
                };
                for (index, live) in before.live.iter().enumerate() {
                    if live.place.under(&source) {
                        next.live[index].place = live.place.relocated(&source, &destination);
                    }
                    if let Some((subject, case)) = &live.pending
                        && subject.under(&source)
                    {
                        next.live[index].pending =
                            Some((subject.relocated(&source, &destination), *case));
                    }
                }
            }
            next.loans.extend(captured);
            for live in &mut next.live {
                if let Some(binding) = block_entry_claims.iter().find(|binding| {
                    binding.input == live.place.root && binding.path == live.place.path
                }) {
                    live.claim = binding.claim;
                }
            }
            next.loans.sort();
            next.loans.dedup();
            next.validate_paths(types, &roots, claim_types)?;
            work.push((target, next));
        }
    }
    Ok(maximum)
}

#[cfg(test)]
mod batch_tests;
