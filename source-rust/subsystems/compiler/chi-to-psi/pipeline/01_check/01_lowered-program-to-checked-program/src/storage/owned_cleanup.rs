// Materializes owned `dropped by` cleanup invocations and requirement rows, computes their write ceilings, and classifies descriptor-graph refusal reasons.

use arena::IdTable;
use semantic_vocabulary::{EdgeId, InvocationSite, MachineId, StructuralTypeId};
use terminal_check_tables::edges::{Actual, Callee, InvocationRow};
use terminal_check_tables::obligations::{ObligationKind, ObligationRow};
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{
    Checked, Construct, ExactPlaceId, MachineTables, ProgramPoint, RefusalReason,
};
use terminal_psi::{OwnedCleanupInvocation, StructuralArgument, TerminalAffineCleanupAction};

pub(crate) struct Catalog<'a> {
    machines: IdTable<MachineId, &'a terminal_psi::TerminalMachine>, // Dense machine lookup for validating cleanup targets.
    types: IdTable<StructuralTypeId, &'a terminal_psi::StructuralTypeDeclaration>, // Dense structural-type lookup for cleanup subjects.
}
impl<'a> Catalog<'a> {
    pub(crate) fn new(module: &'a terminal_psi::TerminalModule) -> Result<Self, &'static str> {
        let machines =
            IdTable::from_rows(module.machines.iter().map(|machine| (machine.id, machine)))
                .map_err(|_| "cleanup machines do not have unique dense declaration identities")?;
        let types = IdTable::from_rows(
            module
                .types
                .structural_types
                .iter()
                .map(|declaration| (declaration.id, declaration)),
        )
        .map_err(|_| "cleanup types do not have unique dense declaration identities")?;
        Ok(Self { machines, types })
    }
    pub(crate) fn target(
        &self,
        cleanup: &OwnedCleanupInvocation,
    ) -> Result<&'a terminal_psi::TerminalMachine, &'static str> {
        let declaration = self
            .types
            .get(cleanup.structural_type)
            .copied()
            .ok_or("cleanup subject type is absent")?;
        let target = self
            .machines
            .get(cleanup.cleanup_machine)
            .copied()
            .ok_or("cleanup selected target is absent")?;
        terminal_semantics::nominal_cleanup::owned_target(
            std::iter::once(declaration),
            std::iter::once(target),
            cleanup,
        )
    }
}

pub(crate) fn inputs(
    cleanup: &OwnedCleanupInvocation,
) -> terminal_psi::ModuleInvocationInputs<'_, semantic_vocabulary::TargetMachineCallable> {
    cleanup.module_invocation().declared()
}

fn subject_path<'a, T>(
    types: T,
    machine: &terminal_psi::TerminalMachine,
    argument: &StructuralArgument,
) -> Checked<Vec<terminal_check_tables::bindings::Segment>>
where
    T: terminal_semantics::StructuralDeclarations<'a>,
{
    let fail = || {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            machine.id,
            Construct::Machine,
            "cleanup actual has no exact inline owned path",
        )
    };
    let root = machine
        .structural_place_type(argument.place)
        .ok_or_else(fail)?;
    terminal_semantics::canonical_inline_region(types, root, &argument.path)
        .ok_or_else(fail)?
        .into_iter()
        .map(|segment| {
            use semantic_vocabulary::CanonicalStructuralPathSegment as C;
            use terminal_check_tables::bindings::Segment;
            match segment {
                C::Field(field) => Ok(Segment::Field(field)),
                C::Case(case) => Ok(Segment::Case(case)),
                C::FixedIndex(index) => Ok(Segment::FixedIndex(index)),
                C::Referent => Err(fail()),
            }
        })
        .collect()
}

pub(crate) fn exact_place(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    tables: &MachineTables,
    argument: &StructuralArgument,
) -> Checked<ExactPlaceId> {
    let fail = || {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            machine.id,
            Construct::Machine,
            "cleanup actual has no exact interned owned place",
        )
    };
    let mut place = *tables.roots.get(argument.place).ok_or_else(fail)?;
    for segment in subject_path(module.types.structural_types.iter(), machine, argument)? {
        let row = tables.places.get(place).ok_or_else(fail)?;
        place = row.child(&tables.places, segment).ok_or_else(fail)?;
    }
    Ok(place)
}

fn intern_actual(
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &terminal_psi::TerminalMachine,
    tables: &mut MachineTables,
    argument: &StructuralArgument,
) -> Checked<ExactPlaceId> {
    let mut place = *tables.roots.get(argument.place).ok_or_else(|| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            machine.id,
            Construct::Machine,
            "cleanup actual has no owned root",
        )
    })?;
    for segment in subject_path(type_index, machine, argument)? {
        place = terminal_check_tables::bindings::intern_projection(
            machine.id,
            &mut tables.places,
            place,
            segment,
        )?;
    }
    Ok(place)
}

/// Per-machine cleanup invocation site index, rebuilt lazily only for machines
/// that actually have pending owned cleanups rather than scanning every machine
/// in the module. Newly materialized sites are tracked in an open-addressed set
/// to avoid O(S^2) `Vec::insert` shifts.
#[derive(Default)]
struct MachineCleanupSiteIndex {
    active_machine: Option<semantic_vocabulary::MachineId>, // Machine whose `existing_counts` and `minted_slots` are currently loaded.
    raw_sites: Vec<InvocationSite>, // Reusable scratch buffer for sorting existing cleanup sites.
    existing_counts: Vec<(InvocationSite, usize)>, // Sorted run-length counts of pre-existing cleanup invocation rows.
    minted_slots: Vec<Option<(u64, u32)>>, // Power-of-two open-addressed set of `(edge_raw, action_ordinal)` minted in this pass.
    dirty_minted_slots: Vec<usize>, // Occupied indices in `minted_slots` so switching machines resets in O(minted) instead of O(capacity).
    minted_count: usize,
}

impl MachineCleanupSiteIndex {
    fn prepare_for_machine(
        &mut self,
        machine: semantic_vocabulary::MachineId,
        invocations: &terminal_check_tables::CheckingRows<
            terminal_check_tables::InvocationId,
            InvocationRow,
        >,
    ) {
        if self.active_machine == Some(machine) {
            return;
        }
        self.active_machine = Some(machine);
        self.raw_sites.clear();
        self.existing_counts.clear();
        if self.minted_count > 0 {
            for slot_index in self.dirty_minted_slots.drain(..) {
                self.minted_slots[slot_index] = None;
            }
            self.minted_count = 0;
        }

        self.raw_sites
            .extend(invocations.values().filter_map(|call| {
                matches!(call.site, InvocationSite::Cleanup { .. }).then_some(call.site)
            }));
        if self.raw_sites.len() > 1 && !self.raw_sites.is_sorted() {
            self.raw_sites.sort_unstable();
        }
        for &site in &self.raw_sites {
            if let Some((last_site, last_count)) = self.existing_counts.last_mut()
                && *last_site == site
            {
                *last_count += 1;
            } else {
                self.existing_counts.push((site, 1));
            }
        }
    }

    fn existing_count(&self, site: InvocationSite) -> usize {
        if self.existing_counts.len() <= 8 {
            self.existing_counts
                .iter()
                .find(|(key, _)| *key == site)
                .map(|(_, count)| *count)
                .unwrap_or(0)
        } else {
            self.existing_counts
                .binary_search_by_key(&site, |(key, _)| *key)
                .ok()
                .map(|entry_index| self.existing_counts[entry_index].1)
                .unwrap_or(0)
        }
    }

    #[inline]
    fn site_slot_hash(edge_raw: u64, action_ordinal: u32) -> usize {
        let mixed_a = edge_raw ^ ((action_ordinal as u64) << 17) ^ ((action_ordinal as u64) >> 5);
        let mixed_b = mixed_a ^ (mixed_a >> 33);
        (mixed_b ^ (mixed_b >> 16)) as usize
    }

    fn contains_minted(&self, edge_raw: u64, action_ordinal: u32) -> bool {
        if self.minted_count == 0 {
            return false;
        }
        let mask = self.minted_slots.len() - 1;
        let mut slot_index = Self::site_slot_hash(edge_raw, action_ordinal) & mask;
        loop {
            match self.minted_slots[slot_index] {
                None => return false,
                Some((existing_edge, existing_ordinal))
                    if existing_edge == edge_raw && existing_ordinal == action_ordinal =>
                {
                    return true;
                }
                Some(_) => {
                    slot_index = (slot_index + 1) & mask;
                }
            }
        }
    }

    fn record_minted(&mut self, edge_raw: u64, action_ordinal: u32) -> bool {
        if self.minted_slots.is_empty() {
            self.rehash_minted(8);
        } else if (self.minted_count + 1) * 2 > self.minted_slots.len() {
            self.rehash_minted(self.minted_slots.len() * 2);
        }
        let mask = self.minted_slots.len() - 1;
        let mut slot_index = Self::site_slot_hash(edge_raw, action_ordinal) & mask;
        loop {
            match self.minted_slots[slot_index] {
                None => {
                    self.minted_slots[slot_index] = Some((edge_raw, action_ordinal));
                    self.dirty_minted_slots.push(slot_index);
                    self.minted_count += 1;
                    return true;
                }
                Some((existing_edge, existing_ordinal))
                    if existing_edge == edge_raw && existing_ordinal == action_ordinal =>
                {
                    return false;
                }
                Some(_) => {
                    slot_index = (slot_index + 1) & mask;
                }
            }
        }
    }

    fn rehash_minted(&mut self, new_slot_count: usize) {
        let mut next_slots = vec![None; new_slot_count];
        self.dirty_minted_slots.clear();
        let mask = new_slot_count - 1;
        for (edge_raw, action_ordinal) in self.minted_slots.drain(..).flatten() {
            let mut slot_index = Self::site_slot_hash(edge_raw, action_ordinal) & mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = Some((edge_raw, action_ordinal));
            self.dirty_minted_slots.push(slot_index);
        }
        self.minted_slots = next_slots;
    }
}

/// Source-side completion of generated rows, before private inference. A
/// partially supplied invocation is never repaired; the receiving checker
/// validates the same rows without calling this producer routine.
pub(crate) fn materialize(elaboration: &mut Elaboration) -> Checked<()> {
    let mut catalog: Option<Catalog<'_>> = None;
    let mut pending = Vec::new();
    for (machine_index, machine) in elaboration.module.machines.iter().enumerate() {
        for (block_index, block) in machine.blocks.iter().enumerate() {
            for (edge, actions) in block.terminator.cleanup_rosters() {
                for (ordinal, action) in actions.iter().enumerate() {
                    let TerminalAffineCleanupAction::InvokeOwned(cleanup) = action else {
                        continue;
                    };
                    let catalog_ref = match &catalog {
                        Some(existing) => existing,
                        None => {
                            let built = Catalog::new(&elaboration.module).map_err(|detail| {
                                crate::refusal(
                                    RefusalReason::ForeignIdentity,
                                    elaboration
                                        .module
                                        .machines
                                        .first()
                                        .map(|first| first.id)
                                        .unwrap_or_else(|| {
                                            semantic_vocabulary::MachineId::new(1)
                                                .expect("one is nonzero")
                                        }),
                                    Construct::Machine,
                                    detail,
                                )
                            })?;
                            catalog.insert(built)
                        }
                    };
                    let ordinal = crate::position(ordinal, machine.id)?;
                    let target = catalog_ref.target(cleanup).map_err(|detail| {
                        crate::refusal(
                            RefusalReason::ForeignIdentity,
                            machine.id,
                            Construct::Edge(edge),
                            detail,
                        )
                    })?;
                    if !target.contract.erased_scalar_formals.is_empty()
                        || !target.contract.erased_proof_formals.is_empty()
                    {
                        return Err(crate::refusal(
                            RefusalReason::ForeignIdentity,
                            machine.id,
                            Construct::Edge(edge),
                            "owned cleanup cannot require erased parameters",
                        ));
                    }
                    pending.push((
                        machine_index,
                        machine.id,
                        block_index,
                        edge,
                        ordinal,
                        cleanup.clone(),
                        target.contract.requires.len(),
                    ));
                }
            }
        }
    }
    drop(catalog);
    if pending.is_empty() {
        return Ok(());
    }
    let mut site_index = MachineCleanupSiteIndex::default();
    let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
        &elaboration.module.types.structural_types,
    );
    for (machine_index, id, block, edge, action_ordinal, cleanup, clauses) in pending {
        let site = InvocationSite::Cleanup {
            edge,
            action_ordinal,
        };
        let tables = elaboration.tables.machines.get_mut(id).ok_or_else(|| {
            crate::refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                "cleanup caller has no tables",
            )
        })?;
        site_index.prepare_for_machine(id, &tables.invocations);
        let existing = site_index.existing_count(site);
        if existing != 0 {
            if existing != 1 {
                return Err(crate::refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Edge(edge),
                    "cleanup has duplicate invocation rows",
                ));
            }
            continue;
        }
        if site_index.contains_minted(edge.get(), action_ordinal) {
            continue;
        }
        if !cleanup.requirement_obligations.is_empty() {
            return Err(crate::refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Edge(edge),
                "cleanup requirements have no owning invocation row",
            ));
        }
        let caller = elaboration
            .module
            .machines
            .get(machine_index)
            .filter(|caller| caller.id == id)
            .ok_or_else(|| {
                crate::refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Machine,
                    "cleanup caller lost its exact source position",
                )
            })?;
        let actual = intern_actual(&type_index, caller, tables, &cleanup.subject)?;
        site_index.record_minted(edge.get(), action_ordinal);
        let invocation = tables.invocations.push(InvocationRow {
            site,
            callee: Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(
                cleanup.cleanup_machine,
            )),
            required_contract: None,
            actuals: vec![Actual::Place(actual)].into(),
            requirements: Default::default(),
        });
        let sources = elaboration.sources.get_mut(id).ok_or_else(|| {
            crate::refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Edge(edge),
                "cleanup caller has no source correspondence",
            )
        })?;
        let source = sources.edges.row(edge, id, Construct::Edge(edge))?;
        let mut requirements = Vec::new();
        for clause in 0..clauses {
            let obligation = tables.obligations.push(ObligationRow {
                kind: ObligationKind::CallRequirement {
                    invocation,
                    clause: crate::position(clause, id)?,
                },
                created_at: ProgramPoint::BeforeCleanup {
                    edge,
                    action_ordinal,
                },
            });
            if sources.obligations.push(source) != obligation {
                return Err(crate::refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Edge(edge),
                    "cleanup obligation lost its source correspondence",
                ));
            }
            requirements.push(obligation);
        }
        tables
            .invocations
            .get_mut(invocation)
            .expect("the invocation was minted")
            .requirements = requirements.clone().into();
        let caller = &mut elaboration.module.machines[machine_index];
        let actions = caller.blocks[block]
            .terminator
            .cleanup_rosters_mut()
            .find_map(|(selected, actions)| (selected == edge).then_some(actions))
            .ok_or_else(|| {
                crate::refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Edge(edge),
                    "cleanup edge disappeared",
                )
            })?;
        let TerminalAffineCleanupAction::InvokeOwned(actual) =
            &mut actions[action_ordinal as usize]
        else {
            return Err(crate::refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Edge(edge),
                "cleanup owner changed while minting its call",
            ));
        };
        actual.requirement_obligations = requirements;
    }
    Ok(())
}

#[derive(Clone)]
pub(crate) struct Write {
    pub edge: semantic_vocabulary::EdgeId, // Outgoing edge whose cleanup roster performs this write.
    pub action_ordinal: u32,               // 0-based index within the edge's cleanup roster.
    pub captured: terminal_semantics::descriptor_lifetimes::DescriptorLocation, // Carrier-relative location through which the cleanup writes.
    pub backing: terminal_semantics::descriptor_lifetimes::DescriptorLocation, // Resolved caller backing storage invalidated by this write.
    pub content: terminal_check_tables::bindings::Content, // `Vacated` for the owned subject itself; `Overwritten` for carried mutable views/refs.
}

/// A by-value consumer can write through mutable references its value carries.
/// Without a representable narrower frame, their exact backing is the ordinary
/// ownership ceiling. An unresolved backing is never an empty set of writes.
pub(crate) fn writes_with_catalog(
    module: &terminal_psi::TerminalModule,
    caller: &terminal_psi::TerminalMachine,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    shared_catalog: Option<&Result<Catalog<'_>, &'static str>>,
    analysis: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'_>,
) -> Checked<Vec<Write>> {
    use terminal_check_tables::bindings::Content;
    use terminal_semantics::descriptor_results::DescriptorSlotKind;
    let mut writes = Vec::new();
    if !caller
        .blocks
        .iter()
        .flat_map(|block| block.terminator.cleanup_rosters())
        .flat_map(|(_, actions)| actions)
        .any(|action| matches!(action, TerminalAffineCleanupAction::InvokeOwned(_)))
    {
        return Ok(writes);
    }
    let own_catalog;
    let catalog = match shared_catalog {
        Some(shared) => shared.as_ref(),
        None => {
            own_catalog = Catalog::new(module);
            own_catalog.as_ref()
        }
    }
    .map_err(|detail| {
        crate::refusal(
            RefusalReason::ForeignIdentity,
            caller.id,
            Construct::Machine,
            detail,
        )
    })?;
    for block in &caller.blocks {
        let point = (
            block.id,
            crate::position(block.operations.len(), caller.id)?,
        );
        for (edge, actions) in block.terminator.cleanup_rosters() {
            let foreign = |detail: &str| {
                crate::refusal(
                    RefusalReason::ForeignIdentity,
                    caller.id,
                    Construct::Edge(edge),
                    detail,
                )
            };
            let unsupported = |detail| {
                crate::refusal(
                    RefusalReason::Unsupported,
                    caller.id,
                    Construct::Edge(edge),
                    detail,
                )
            };
            for (ordinal, action) in actions.iter().enumerate() {
                let TerminalAffineCleanupAction::InvokeOwned(cleanup) = action else {
                    continue;
                };
                let action_ordinal = crate::position(ordinal, caller.id)?;
                let owner = terminal_psi::InvocationOwner::Cleanup {
                    edge,
                    action_ordinal,
                };
                let root = caller
                    .structural_place_type(cleanup.subject.place)
                    .ok_or_else(|| foreign("cleanup subject has no type"))?;
                let subject = type_index
                    .descriptor_location(cleanup.subject.place, root, &cleanup.subject.path, None)
                    .ok_or_else(|| foreign("cleanup subject has no exact inline storage"))?;
                writes.push(Write {
                    edge,
                    action_ordinal,
                    captured: subject.clone(),
                    backing: subject,
                    content: Content::Vacated,
                });
                let target = catalog.target(cleanup).map_err(foreign)?;
                if target
                    .contract
                    .published_writes
                    .as_ref()
                    .is_some_and(Vec::is_empty)
                {
                    continue;
                }
                let views = DescriptorSlotKind::Views
                    .inventory_indexed(type_index, cleanup.subject.place, cleanup.structural_type)
                    .ok_or_else(|| {
                        if catalog.types.get(cleanup.structural_type).is_none() {
                            foreign("cleanup subject type is absent")
                        } else {
                            unsupported("cleanup has no finite borrowed-payload inventory")
                        }
                    })?;
                for unknown in &views.unknown_contents {
                    if unknown.kind
                        == terminal_semantics::descriptor_results::UnknownContentsKind::Value
                    {
                        return Err(unsupported(
                            "cleanup write ceiling reaches unknown parameter contents",
                        ));
                    }
                    let path = type_index
                        .descriptor_path(cleanup.structural_type, &unknown.location.path)
                        .ok_or_else(|| {
                            foreign("cleanup opaque backing has no typed permission path")
                        })?;
                    if [
                        terminal_psi::StructuralAccess::MutableBorrow,
                        terminal_psi::StructuralAccess::WriteOnlyBorrow,
                    ]
                    .into_iter()
                    .any(|access| {
                        terminal_semantics::reference_source_projection_accessible(
                            type_index,
                            cleanup.structural_type,
                            terminal_psi::StructuralMultiplicity::Affine,
                            terminal_psi::StructuralAccess::Owned,
                            &path,
                            access,
                        )
                    }) {
                        return Err(unsupported(
                            "cleanup write ceiling reaches unresolved view storage",
                        ));
                    }
                }
                for leaf in views.slots {
                    let path = type_index
                        .descriptor_path(cleanup.structural_type, &leaf.path)
                        .ok_or_else(|| foreign("cleanup view has no typed permission path"))?;
                    let leaf_type = terminal_semantics::runtime_structural_path_tip(
                        type_index,
                        cleanup.structural_type,
                        &path,
                    )
                    .ok_or_else(|| foreign("cleanup view has no declared leaf type"))?
                    .id;
                    let declaration = catalog
                        .types
                        .get(leaf_type)
                        .copied()
                        .ok_or_else(|| foreign("cleanup carried view type is absent"))?;
                    let access = match declaration.shape {
                        terminal_psi::StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { access }
                            | terminal_psi::ByteSequenceCarrier::BoundedView { access, .. },
                        )
                        | terminal_psi::StructuralTypeShape::ElementView { access, .. } => {
                            match access {
                                None | Some(terminal_psi::StructuralAccess::SharedBorrow) => {
                                    continue;
                                }
                                Some(
                                    access @ (terminal_psi::StructuralAccess::MutableBorrow
                                    | terminal_psi::StructuralAccess::WriteOnlyBorrow),
                                ) => access,
                                Some(terminal_psi::StructuralAccess::Owned) => {
                                    return Err(foreign(
                                        "cleanup view leaf has invalid owned access",
                                    ));
                                }
                            }
                        }
                        terminal_psi::StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BoundedOwned { .. },
                        ) => continue,
                        terminal_psi::StructuralTypeShape::Opaque
                        | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                        | terminal_psi::StructuralTypeShape::Reference { .. }
                        | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                        | terminal_psi::StructuralTypeShape::Record { .. }
                        | terminal_psi::StructuralTypeShape::FixedArray { .. }
                        | terminal_psi::StructuralTypeShape::Sum { .. }
                        | terminal_psi::StructuralTypeShape::Mixed { .. }
                        | terminal_psi::StructuralTypeShape::TargetSum { .. }
                        | terminal_psi::StructuralTypeShape::AtomicCell(_)
                        | terminal_psi::StructuralTypeShape::TypeParameter => {
                            return Err(foreign("cleanup carried view inventory changed type"));
                        }
                    };
                    let mut actual_path = cleanup.subject.path.clone();
                    actual_path.extend(path);
                    if !terminal_semantics::reference_source_projection_accessible(
                        type_index,
                        root,
                        terminal_psi::StructuralMultiplicity::Affine,
                        terminal_psi::StructuralAccess::Owned,
                        &actual_path,
                        access,
                    ) {
                        continue;
                    }
                    let captured = type_index
                        .descriptor_location(cleanup.subject.place, root, &actual_path, None)
                        .ok_or_else(|| foreign("cleanup view write has no exact source path"))?;
                    let origins = analysis
                        .symbolic_source_origins(caller.id, point, &captured)
                        .filter(|origins| !origins.is_empty())
                        .ok_or_else(|| {
                            crate::refusal(
                                RefusalReason::Unestablished,
                                caller.id,
                                Construct::Edge(edge),
                                "cleanup view write has no captured backing origins",
                            )
                        })?;
                    // Mark the referent behind the view descriptor so loan
                    // conflict checking recognizes writes authorized through
                    // this carried view's own descriptor cohort.
                    let mut write_captured = captured;
                    write_captured
                        .path
                        .push(terminal_psi::ResolvedStructuralPathSegment::Referent);
                    let mut pending = origins;
                    while let Some(origin) = pending.pop() {
                        use terminal_semantics::descriptor_results::{
                            DescriptorCallOrigin, DescriptorSourceOrigin,
                        };
                        match origin {
                            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                                source,
                                projection,
                            }) => {
                                let backing = cleanup_argument_backing(
                                    type_index,
                                    caller,
                                    edge,
                                    source,
                                    &projection,
                                    "cleanup view write backing place has no type",
                                    "cleanup view write backing path is untyped",
                                    &foreign,
                                )?;
                                writes.push(Write {
                                    edge,
                                    action_ordinal,
                                    captured: write_captured.clone(),
                                    backing,
                                    content: Content::Overwritten,
                                });
                            }
                            DescriptorSourceOrigin::IncomingSlot(backing) => {
                                writes.push(Write {
                                    edge,
                                    action_ordinal,
                                    captured: write_captured.clone(),
                                    backing,
                                    content: Content::Overwritten,
                                });
                            }
                            DescriptorSourceOrigin::OwnerBacking(_)
                            | DescriptorSourceOrigin::IncomingContents { .. } => {
                                let backing = incoming_view_write_backing(
                                    module, type_index, caller, &origin, &foreign,
                                )?;
                                writes.push(Write {
                                    edge,
                                    action_ordinal,
                                    captured: write_captured.clone(),
                                    backing,
                                    content: Content::Overwritten,
                                });
                            }
                            DescriptorSourceOrigin::Provider(provider) => {
                                pending.extend(
                                    provider
                                        .lifetime_dependencies
                                        .into_iter()
                                        .map(|debt| debt.origin),
                                );
                            }
                            DescriptorSourceOrigin::Backing(
                                DescriptorCallOrigin::Empty | DescriptorCallOrigin::Literal { .. },
                            ) => {}
                            DescriptorSourceOrigin::Backing(
                                DescriptorCallOrigin::AccessFormation {
                                    machine,
                                    operation,
                                    place,
                                    projection,
                                    ..
                                },
                            ) => {
                                if let Some(backing) = local_access_formation_backing(
                                    type_index,
                                    caller,
                                    edge,
                                    machine,
                                    operation,
                                    place,
                                    &projection,
                                    &foreign,
                                )? {
                                    writes.push(Write {
                                        edge,
                                        action_ordinal,
                                        captured: write_captured.clone(),
                                        backing,
                                        content: Content::Overwritten,
                                    });
                                }
                            }
                            DescriptorSourceOrigin::Backing(
                                DescriptorCallOrigin::NativeAddress {
                                    machine,
                                    place,
                                    projection,
                                    ..
                                },
                            ) => {
                                if let Some(backing) = local_native_reference_backing(
                                    type_index,
                                    caller,
                                    edge,
                                    machine,
                                    place,
                                    &projection,
                                    &foreign,
                                )? {
                                    writes.push(Write {
                                        edge,
                                        action_ordinal,
                                        captured: write_captured.clone(),
                                        backing,
                                        content: Content::Overwritten,
                                    });
                                }
                            }
                            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Invocation {
                                ..
                            }) => {
                                return Err(crate::refusal(
                                    RefusalReason::Violation,
                                    caller.id,
                                    Construct::Edge(edge),
                                    "cleanup view write refers to invocation-local storage",
                                ));
                            }
                        }
                    }
                }
                let inventory = DescriptorSlotKind::References
                    .inventory_indexed(type_index, cleanup.subject.place, cleanup.structural_type)
                    .ok_or_else(|| {
                        if catalog.types.get(cleanup.structural_type).is_none() {
                            foreign("cleanup subject type is absent")
                        } else {
                            unsupported("cleanup has no finite reachable-reference inventory")
                        }
                    })?;
                for unknown in &inventory.unknown_contents {
                    if unknown.kind
                        == terminal_semantics::descriptor_results::UnknownContentsKind::Value
                    {
                        return Err(unsupported(
                            "cleanup write ceiling reaches unknown parameter contents",
                        ));
                    }
                    let path = type_index
                        .descriptor_path(cleanup.structural_type, &unknown.location.path)
                        .ok_or_else(|| {
                            foreign("cleanup opaque backing has no typed permission path")
                        })?;
                    if [
                        terminal_psi::StructuralAccess::MutableBorrow,
                        terminal_psi::StructuralAccess::WriteOnlyBorrow,
                    ]
                    .into_iter()
                    .any(|access| {
                        terminal_semantics::reference_source_projection_accessible(
                            type_index,
                            cleanup.structural_type,
                            terminal_psi::StructuralMultiplicity::Affine,
                            terminal_psi::StructuralAccess::Owned,
                            &path,
                            access,
                        )
                    }) {
                        return Err(unsupported(
                            "cleanup write ceiling reaches unresolved reference storage",
                        ));
                    }
                }
                for leaf in inventory.slots {
                    let path = type_index
                        .descriptor_path(cleanup.structural_type, &leaf.path)
                        .ok_or_else(|| foreign("cleanup reference has no typed permission path"))?;
                    let leaf_type = terminal_semantics::runtime_structural_path_tip(
                        type_index,
                        cleanup.structural_type,
                        &path,
                    )
                    .ok_or_else(|| foreign("cleanup reference has no declared leaf type"))?
                    .id;
                    let declaration = catalog
                        .types
                        .get(leaf_type)
                        .copied()
                        .ok_or_else(|| foreign("cleanup carried reference type is absent"))?;
                    let terminal_psi::StructuralTypeShape::Reference { access, .. } =
                        declaration.shape
                    else {
                        return Err(foreign("cleanup carried reference inventory changed type"));
                    };
                    if access == terminal_psi::StructuralAccess::SharedBorrow {
                        continue;
                    }
                    if access == terminal_psi::StructuralAccess::Owned {
                        return Err(foreign("cleanup reference leaf has invalid owned access"));
                    }
                    let mut actual_path = cleanup.subject.path.clone();
                    actual_path.extend(path);
                    let mut path = actual_path;
                    path.push(terminal_psi::StructuralPathSegment::Referent);
                    if !terminal_semantics::reference_source_projection_accessible(
                        type_index,
                        root,
                        terminal_psi::StructuralMultiplicity::Affine,
                        terminal_psi::StructuralAccess::Owned,
                        &path,
                        access,
                    ) {
                        continue;
                    }
                    let captured = type_index
                        .descriptor_location(cleanup.subject.place, root, &path, None)
                        .ok_or_else(|| {
                            foreign("cleanup reference write has no exact source path")
                        })?;
                    if let Some(backing) = analysis.location_at(caller.id, point, owner, &captured)
                    {
                        writes.push(Write {
                            edge,
                            action_ordinal,
                            captured,
                            backing,
                            content: Content::Overwritten,
                        });
                    } else {
                        let family = match analysis
                            .captured_storage_family_at(caller.id, point, owner, &captured)
                        {
                            Ok(family) => family,
                            Err("captured storage family is empty") => continue,
                            Err(detail) => {
                                let descriptor = captured
                                    .path
                                    .split_last()
                                    .filter(|(last, _)| {
                                        **last
                                            == terminal_psi::ResolvedStructuralPathSegment::Referent
                                    })
                                    .map(|(_, carrier)| {
                                        terminal_semantics::descriptor_lifetimes::DescriptorLocation {
                                            root: captured.root,
                                            path: carrier.to_vec(),
                                        }
                                    });
                                if let Some(descriptor) = descriptor
                                    && let Some(provider_family) =
                                        terminal_semantics::provider_write_footprint(
                                            module,
                                            caller,
                                            analysis,
                                            point,
                                            &descriptor,
                                        )
                                {
                                    provider_family
                                } else {
                                    return Err(crate::refusal(
                                        storage_family_refusal_reason(detail),
                                        caller.id,
                                        Construct::Edge(edge),
                                        detail,
                                    ));
                                }
                            }
                        };
                        for origin in family {
                            use terminal_semantics::descriptor_results::DescriptorCallOrigin;
                            match origin {
                                DescriptorCallOrigin::Argument { source, projection } => {
                                    let backing = cleanup_argument_backing(
                                        type_index,
                                        caller,
                                        edge,
                                        source,
                                        &projection,
                                        "cleanup reference write backing place has no type",
                                        "cleanup reference write backing path is untyped",
                                        &foreign,
                                    )?;
                                    writes.push(Write {
                                        edge,
                                        action_ordinal,
                                        captured: captured.clone(),
                                        backing,
                                        content: Content::Overwritten,
                                    });
                                }
                                DescriptorCallOrigin::Empty
                                | DescriptorCallOrigin::Literal { .. } => {}
                                DescriptorCallOrigin::AccessFormation {
                                    machine,
                                    operation,
                                    place,
                                    projection,
                                    ..
                                } => {
                                    if let Some(backing) = local_access_formation_backing(
                                        type_index,
                                        caller,
                                        edge,
                                        machine,
                                        operation,
                                        place,
                                        &projection,
                                        &foreign,
                                    )? {
                                        writes.push(Write {
                                            edge,
                                            action_ordinal,
                                            captured: captured.clone(),
                                            backing,
                                            content: Content::Overwritten,
                                        });
                                    }
                                }
                                DescriptorCallOrigin::NativeAddress {
                                    machine,
                                    place,
                                    projection,
                                    ..
                                } => {
                                    if let Some(backing) = local_native_reference_backing(
                                        type_index,
                                        caller,
                                        edge,
                                        machine,
                                        place,
                                        &projection,
                                        &foreign,
                                    )? {
                                        writes.push(Write {
                                            edge,
                                            action_ordinal,
                                            captured: captured.clone(),
                                            backing,
                                            content: Content::Overwritten,
                                        });
                                    }
                                }
                                DescriptorCallOrigin::Invocation { .. } => {
                                    return Err(crate::refusal(
                                        RefusalReason::Violation,
                                        caller.id,
                                        Construct::Edge(edge),
                                        "cleanup reference write refers to invocation-local storage",
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(writes)
}

fn cleanup_argument_backing(
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    caller: &terminal_psi::TerminalMachine,
    edge: EdgeId,
    source: semantic_vocabulary::PlaceId,
    projection: &terminal_semantics::borrowed_storage::Projection,
    missing_type: &str,
    untyped_path: &str,
    foreign: &impl Fn(&str) -> terminal_check_tables::Refusal,
) -> Checked<terminal_semantics::descriptor_lifetimes::DescriptorLocation> {
    let source_type = caller
        .structural_place_type(source)
        .ok_or_else(|| foreign(missing_type))?;
    let segments = match projection.validate_captured_storage_address(|_| true) {
        Ok(Some(path)) => path,
        Ok(None) => projection
            .enclosing_storage()
            .map(|owner| owner.path.clone())
            .unwrap_or_default(),
        Err(_) if projection.stripped_reference_origin_path().is_some() => Vec::new(),
        Err(detail) => {
            return Err(crate::refusal(
                storage_family_refusal_reason(detail),
                caller.id,
                Construct::Edge(edge),
                detail,
            ));
        }
    };
    type_index
        .descriptor_location(source, source_type, &segments, None)
        .ok_or_else(|| foreign(untyped_path))
}

fn incoming_view_write_backing(
    module: &terminal_psi::TerminalModule,
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    caller: &terminal_psi::TerminalMachine,
    origin: &terminal_semantics::descriptor_results::DescriptorSourceOrigin,
    foreign: &impl Fn(&str) -> terminal_check_tables::Refusal,
) -> Checked<terminal_semantics::descriptor_lifetimes::DescriptorLocation> {
    use terminal_semantics::descriptor_lifetimes::DescriptorLocation;
    use terminal_semantics::descriptor_results::{DescriptorContentsStep, DescriptorSourceOrigin};
    match terminal_semantics::incoming_view_query(module, caller, std::slice::from_ref(origin)) {
        Ok(original) => {
            if let Some(location) = original.exact_location() {
                return Ok(location);
            }
            let path = original
                .steps
                .into_iter()
                .map_while(|step| match step {
                    DescriptorContentsStep::Address(segment) => Some(segment),
                    DescriptorContentsStep::Element { .. } => None,
                })
                .collect();
            Ok(DescriptorLocation {
                root: original.root,
                path,
            })
        }
        Err(detail) => {
            if let DescriptorSourceOrigin::IncomingContents { query, .. } = origin
                && let Some(mut location) = query.exact_location()
                && caller.structural_parameter(location.root).is_some()
                && let Some(root_type) = caller.structural_place_type(location.root)
                && let Some(path) = type_index.descriptor_path(root_type, &location.path)
                && terminal_semantics::runtime_structural_path_tip(type_index, root_type, &path)
                    .is_some_and(|declaration| {
                        matches!(
                            declaration.shape,
                            terminal_psi::StructuralTypeShape::Reference { .. }
                        )
                    })
            {
                location
                    .path
                    .push(terminal_psi::ResolvedStructuralPathSegment::Referent);
                return Ok(location);
            }
            Err(foreign(detail))
        }
    }
}

fn local_access_formation_backing(
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    caller: &terminal_psi::TerminalMachine,
    edge: EdgeId,
    machine: MachineId,
    operation: semantic_vocabulary::OperationId,
    place: semantic_vocabulary::PlaceId,
    projection: &terminal_semantics::borrowed_storage::Projection,
    foreign: &impl Fn(&str) -> terminal_check_tables::Refusal,
) -> Checked<Option<terminal_semantics::descriptor_lifetimes::DescriptorLocation>> {
    if machine == caller.id
        && let Some(source) = caller.blocks.iter().find_map(|block| {
            block.operations.iter().find_map(|candidate_operation| {
                match &candidate_operation.kind {
                    terminal_psi::OperationKind::EstablishAccessReference {
                        source,
                        resident: None,
                    } if candidate_operation.id == operation => Some(source),
                    terminal_psi::OperationKind::CpuSupports { .. }
                    | terminal_psi::OperationKind::ActivateTaskRegister { .. }
                    | terminal_psi::OperationKind::PackedIntegerUnary { .. }
                    | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                    | terminal_psi::OperationKind::PackedIntegerTernary { .. }
                    | terminal_psi::OperationKind::PackedFloatUnary { .. }
                    | terminal_psi::OperationKind::PackedFloatBinary { .. }
                    | terminal_psi::OperationKind::PackedFloatTernary { .. }
                    | terminal_psi::OperationKind::ReadTaskRegister { .. }
                    | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
                    | terminal_psi::OperationKind::ReadSegmentSelector { .. }
                    | terminal_psi::OperationKind::ReadScalarApplication { .. }
                    | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
                    | terminal_psi::OperationKind::MachineAddress { .. }
                    | terminal_psi::OperationKind::BorrowAt { .. }
                    | terminal_psi::OperationKind::UpgradeMutability { .. }
                    | terminal_psi::OperationKind::StorageAddress { .. }
                    | terminal_psi::OperationKind::StorageAlignment { .. }
                    | terminal_psi::OperationKind::FixedArrayLength { .. }
                    | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
                    | terminal_psi::OperationKind::FxState { .. }
                    | terminal_psi::OperationKind::EstablishAccessReference { .. }
                    | terminal_psi::OperationKind::EstablishReference { .. }
                    | terminal_psi::OperationKind::ReleaseReference { .. }
                    | terminal_psi::OperationKind::EstablishScalarArray { .. }
                    | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                    | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                    | terminal_psi::OperationKind::SplitActivationClaim { .. }
                    | terminal_psi::OperationKind::MergeActivationClaim { .. }
                    | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                    | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                    | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                    | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
                    | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldLength { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
                    | terminal_psi::OperationKind::ByteSequenceStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteViewFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldRead { .. }
                    | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
                    | terminal_psi::OperationKind::MoveStructuralField { .. }
                    | terminal_psi::OperationKind::StoreStructuralField { .. }
                    | terminal_psi::OperationKind::EstablishScalarCase { .. }
                    | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                    | terminal_psi::OperationKind::StructuralCaseMembership { .. }
                    | terminal_psi::OperationKind::MoveStructuralValue { .. }
                    | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                    | terminal_psi::OperationKind::TransformContent { .. }
                    | terminal_psi::OperationKind::StructuralLeafCopy { .. }
                    | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceConcatenation { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. }
                    | terminal_psi::OperationKind::ByteSequenceLength { .. }
                    | terminal_psi::OperationKind::ByteSequenceRead { .. }
                    | terminal_psi::OperationKind::ByteSequenceWrite { .. }
                    | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
                    | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                    | terminal_psi::OperationKind::ByteSequenceEqual { .. }
                    | terminal_psi::OperationKind::EstablishElementView { .. }
                    | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                    | terminal_psi::OperationKind::ElementViewLength { .. }
                    | terminal_psi::OperationKind::ElementViewRead { .. }
                    | terminal_psi::OperationKind::ElementViewSubslice { .. }
                    | terminal_psi::OperationKind::ElementViewFixedArray { .. }
                    | terminal_psi::OperationKind::ElementViewWrite { .. }
                    | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                    | terminal_psi::OperationKind::EstablishRecord { .. }
                    | terminal_psi::OperationKind::SelectMachine { .. }
                    | terminal_psi::OperationKind::CallMachine { .. }
                    | terminal_psi::OperationKind::Call { .. }
                    | terminal_psi::OperationKind::CallUnit { .. }
                    | terminal_psi::OperationKind::CallStructuralScalar { .. }
                    | terminal_psi::OperationKind::CallStructural { .. }
                    | terminal_psi::OperationKind::CallStructuralWithScalarArguments { .. }
                    | terminal_psi::OperationKind::BoundaryCall { .. }
                    | terminal_psi::OperationKind::PortWrite { .. }
                    | terminal_psi::OperationKind::RegisterAccess { .. }
                    | terminal_psi::OperationKind::IntegerConstant { .. }
                    | terminal_psi::OperationKind::BooleanConstant { .. }
                    | terminal_psi::OperationKind::IeeeFloatConstant { .. }
                    | terminal_psi::OperationKind::FloatResultPolicy { .. }
                    | terminal_psi::OperationKind::IeeeFloatCompare { .. }
                    | terminal_psi::OperationKind::ScalarRepresentationView { .. }
                    | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | terminal_psi::OperationKind::ScalarStructuralField { .. }
                    | terminal_psi::OperationKind::BooleanNot { .. }
                    | terminal_psi::OperationKind::BooleanEqual { .. }
                    | terminal_psi::OperationKind::IntegerEqual { .. }
                    | terminal_psi::OperationKind::IntegerLessThan { .. }
                    | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
                    | terminal_psi::OperationKind::IntegerBitOp { .. }
                    | terminal_psi::OperationKind::IntegerWiden { .. }
                    | terminal_psi::OperationKind::IntegerExactCast { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerAdd { .. }
                    | terminal_psi::OperationKind::ExactIntegerSubtract { .. }
                    | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
                    | terminal_psi::OperationKind::ExactIntegerDivide { .. }
                    | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
                    | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
                    | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::TrappingInteger { .. }
                    | terminal_psi::OperationKind::AtomicAccess { .. }
                    | terminal_psi::OperationKind::ScalarSelect { .. }
                    | terminal_psi::OperationKind::ScalarClassify { .. }
                    | terminal_psi::OperationKind::ScalarDeclassify { .. }
                    | terminal_psi::OperationKind::ReclassifyStorage { .. }
                    | terminal_psi::OperationKind::AtomicFence { .. } => None,
                }
            })
        })
    {
        let source_type = caller
            .structural_place_type(source.place)
            .ok_or_else(|| foreign("cleanup access-view source has no type"))?;
        let backing = type_index
            .descriptor_location(source.place, source_type, &source.path, None)
            .ok_or_else(|| foreign("cleanup access-view source path is untyped"))?;
        return Ok(Some(backing));
    }
    local_native_reference_backing(
        type_index, caller, edge, machine, place, projection, foreign,
    )
}

fn local_native_reference_backing(
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    caller: &terminal_psi::TerminalMachine,
    edge: EdgeId,
    machine: MachineId,
    place: semantic_vocabulary::PlaceId,
    projection: &terminal_semantics::borrowed_storage::Projection,
    foreign: &impl Fn(&str) -> terminal_check_tables::Refusal,
) -> Checked<Option<terminal_semantics::descriptor_lifetimes::DescriptorLocation>> {
    if machine != caller.id {
        return Ok(None);
    }
    let Some(place_type) = caller.structural_place_type(place) else {
        return Ok(None);
    };
    let is_reference = type_index.find(place_type).is_some_and(|decl| {
        matches!(
            decl.shape,
            terminal_psi::StructuralTypeShape::Reference { .. }
        )
    });
    if !is_reference {
        return Ok(None);
    }
    let mut path = vec![terminal_psi::StructuralPathSegment::Referent];
    match projection.validate_captured_storage_address(|_| true) {
        Ok(Some(segments)) => path.extend(segments),
        Ok(None) => {}
        Err(detail) => {
            return Err(crate::refusal(
                storage_family_refusal_reason(detail),
                caller.id,
                Construct::Edge(edge),
                detail,
            ));
        }
    }
    let backing = type_index
        .descriptor_location(place, place_type, &path, None)
        .ok_or_else(|| foreign("cleanup native reference backing path is untyped"))?;
    Ok(Some(backing))
}

pub(crate) fn edge_entry_points(
    machine: &terminal_psi::TerminalMachine,
    tables: &MachineTables,
) -> Checked<IdTable<EdgeId, ProgramPoint>> {
    let mut entries = tables.edges.map(|_, _| None);
    for block in &machine.blocks {
        for (edge, actions) in block.terminator.cleanup_rosters() {
            let fail = |detail| {
                crate::refusal(
                    RefusalReason::ForeignIdentity,
                    machine.id,
                    Construct::Edge(edge),
                    detail,
                )
            };
            let row = tables
                .edges
                .get(edge)
                .ok_or_else(|| fail("cleanup edge is outside the caller tables"))?;
            if row.source != block.id {
                return Err(fail("cleanup edge belongs to another source block"));
            }
            let point = if actions.is_empty() {
                ProgramPoint::Edge(edge)
            } else {
                ProgramPoint::BeforeCleanup {
                    edge,
                    action_ordinal: 0,
                }
            };
            let entry = entries
                .get_mut(edge)
                .ok_or_else(|| fail("cleanup edge has no exact point row"))?;
            if entry.replace(point).is_some() {
                return Err(fail("two cleanup rosters own the same source edge"));
            }
        }
    }
    Ok(entries.map(|edge, point| point.unwrap_or(ProgramPoint::Edge(edge))))
}

// @Volatile: the literal detail strings below must stay in sync with
// `terminal_semantics::descriptor_results` error messages so IR/correspondence
// defects stay classified as `ForeignIdentity` rather than `Unsupported`.
/// Separate broken IR/correspondence defects from genuine replay or analysis
/// limits when `terminal_semantics` descriptor graph preparation or call
/// lifetime reconstruction fails.
pub(in crate::storage) fn descriptor_graph_refusal_reason(
    error: &terminal_semantics::descriptor_results::DescriptorGraphError,
) -> RefusalReason {
    use terminal_semantics::descriptor_results::DescriptorGraphError;
    match error {
        DescriptorGraphError::MissingOrAmbiguousMachine(_) => RefusalReason::ForeignIdentity,
        DescriptorGraphError::IncompleteMachine {
            detail: Some(detail),
            ..
        } if matches!(
            *detail,
            "call ordinal overflows"
                | "returned reference has no exact caller operation"
                | "returned reference has ambiguous caller operation coordinates"
                | "returned value dependency names no input formal"
                | "returned value dependency names no actual argument"
                | "returned value dependency has no typed input formal"
                | "returned value differs from its input contract"
                | "returned value dependency changes its input access"
                | "stored reference effect differs from its input contract"
                | "stored reference input has no typed formal"
                | "stored reference input has no actual argument"
                | "stored view input has no typed formal"
                | "stored view input has no actual argument"
                | "returned runtime value has no exact public contract"
                | "returned runtime value changes its public result carrier"
                | "returned boundary borrow has no exact declaration"
                | "returned borrow has no structural boundary result"
                | "returned borrow differs from its boundary result contract"
                | "returned reference call has no actual callee body"
                | "returned reference call has no structural result contract"
                | "returned reference call changes its declared result carrier"
                | "returned reference header differs from its actual body origins"
                | "selected reference input ordinal exceeds host positions"
                | "returned reference binding lost its body mapping"
                | "returned reference names no formal input"
                | "returned reference binding differs from its exact source ordinals"
                | "returned reference has no exact result descriptor path"
                | "returned reference binding changes its origin"
                | "returned reference input has no actual argument"
                | "returned view slot has no typed result leaf"
                | "upgraded view result has no actual input"
                | "returned view input has no typed formal"
                | "returned view input has no actual argument"
                | "returned borrow dependency has no input position"
                | "stored borrow dependency has no input position"
                | "captured residence machine is absent"
                | "captured residence has no flow step"
                | "captured residence has no local storage type"
                | "captured reference has no local destination"
                | "descriptor case graph or invocation owners are incomplete"
                | "descriptor invocation order or cleanup edge is incomplete"
                | "descriptor flow point has no exact incoming state"
                | "descriptor case establishment has no exact storage subject"
                | "descriptor origination has no exact completion coordinate"
                | "descriptor case successors differ from actual control flow"
                | "descriptor successor has no actual target flow point"
        ) =>
        {
            RefusalReason::ForeignIdentity
        }
        DescriptorGraphError::IncompleteMachine { .. }
        | DescriptorGraphError::InexactReferenceBacking { .. } => RefusalReason::Unsupported,
    }
}

// @Volatile: keep these detail strings in sync with `terminal_semantics`
// captured-storage-family validation errors.
/// Separate broken IR/stale coordinate defects from genuine analysis limits
/// when captured storage family resolution or address validation fails.
pub(in crate::storage) fn storage_family_refusal_reason(detail: &str) -> RefusalReason {
    match detail {
        "captured storage machine is absent or stale"
        | "captured storage action has no reachable prestate"
        | "captured storage location has no exact declared path"
        | "captured storage source is absent or stale"
        | "captured storage source has no current declaration"
        | "captured storage source has no exact declared path"
        | "captured storage selector has no formation position"
        | "captured storage selector formation position is stale"
        | "captured storage window formation position is stale"
        | "native reference formation lost its machine"
        | "native reference formation lost its typed descriptor"
        | "native reference type is absent"
        | "native formation does not have reference type"
        | "native reference projection does not follow its pointee type"
        | "access view formation lost its machine"
        | "access view formation lost its typed descriptor"
        | "access view projection does not follow its carrier type"
        | "reference backing changes its declared referee type" => RefusalReason::ForeignIdentity,
        _ => RefusalReason::Unsupported,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::MachineId;
    use terminal_semantics::descriptor_results::DescriptorGraphError;

    #[test]
    fn descriptor_graph_and_storage_family_refusals_separate_ir_defects() {
        let machine = MachineId::new(1).expect("1 is nonzero");
        assert_eq!(
            descriptor_graph_refusal_reason(&DescriptorGraphError::MissingOrAmbiguousMachine(
                machine
            )),
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            descriptor_graph_refusal_reason(&DescriptorGraphError::IncompleteMachine {
                machine,
                position: None,
                successor: None,
                detail: Some("returned boundary borrow has no exact declaration"),
            }),
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            descriptor_graph_refusal_reason(&DescriptorGraphError::IncompleteMachine {
                machine,
                position: None,
                successor: None,
                detail: Some("descriptor state preparation reached its depth bound"),
            }),
            RefusalReason::Unsupported
        );
        assert_eq!(
            storage_family_refusal_reason("captured storage machine is absent or stale"),
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            storage_family_refusal_reason("captured storage selector formation position is stale"),
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            storage_family_refusal_reason("captured storage address was forgotten"),
            RefusalReason::Unsupported
        );
    }

    fn judge_source(source: &str) -> Vec<crate::RouteVerdict> {
        crate::test_pipeline::judge_compilation_source(source, None)
    }

    #[test]
    fn dropped_by_sum_with_inactive_mutable_view_and_reference_cases_is_judged() {
        // Inactive case of a `dropped by` value carrying a mutable byte view
        // must compile cleanly and preserve caller backing facts, while the
        // active case must invalidate them.
        let view_sum = r#"
            use {omega}/language/core/memory/layout.omg;
            use {omega}/language/core/types/reflect.omg;
            data MaybeBuf<'a> {
                case Holding(bytes: @'a mutable [u8]);
                case Empty;
            }
            data BufGuard<'a> access |layout|::DroppedBy<|reflect|::callable(release_buf)> {
                inner: MaybeBuf<'a>;
            }
            machine release_buf<'a>(guard: BufGuard<'a>) {
                let { inner } = move guard;
                match move inner {
                    MaybeBuf::Holding { bytes } -> {
                        match bytes.length > 0 {
                            true -> write_first(bytes),
                            false -> finish(),
                        }
                    },
                    MaybeBuf::Empty -> {},
                };
                machine write_first(target: @mutable [u8]) requires target.length > 0 {
                    target[0] = 99u8;
                }
                machine finish() {}
            }
            machine require_ten(value: u8) -> u8 requires value == 10u8 { value }
            machine entry(flag: bool8) -> u8 {
                mutable bytes: [u8; 2] = [10u8, 20u8];
                let _: u8 = match flag {
                    true -> {
                        let _guard: BufGuard = BufGuard { inner: BODY };
                        0u8
                    },
                    false -> 0u8,
                };
                CHECK
            }
        "#;
        let inactive_view = view_sum
            .replace("BODY", "MaybeBuf::Empty")
            .replace("CHECK", "require_ten(bytes[0])");
        let verdicts = judge_source(&inactive_view);
        assert!(
            verdicts
                .iter()
                .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "dropping inactive MaybeBuf::Empty must accept and keep backing facts: {verdicts:?}"
        );

        let active_view_fresh = view_sum
            .replace("BODY", "MaybeBuf::Holding { bytes: @mutable bytes[..] }")
            .replace("CHECK", "bytes[0]");
        let verdicts = judge_source(&active_view_fresh);
        assert!(
            verdicts
                .iter()
                .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "dropping active MaybeBuf::Holding and reading freshly must accept: {verdicts:?}"
        );

        let active_view_stale = view_sum
            .replace("BODY", "MaybeBuf::Holding { bytes: @mutable bytes[..] }")
            .replace("CHECK", "require_ten(bytes[0])");
        let verdicts = judge_source(&active_view_stale);
        assert!(
            verdicts.iter().any(|verdict| matches!(
                verdict,
                crate::RouteVerdict::Rejected { unproved, .. } if !unproved.is_empty()
            )),
            "dropping active MaybeBuf::Holding must reject stale pre-drop backing fact: {verdicts:?}"
        );

        // Same positive and negative twins for a `dropped by` value carrying a
        // mutable reference in one sum case and no reference in another.
        let ref_sum = r#"
            use {omega}/language/core/memory/layout.omg;
            use {omega}/language/core/types/reflect.omg;
            data Counter { value: u64; }
            data MaybeRef<'a> {
                case Holding(target: @'a mutable Counter);
                case Inert;
            }
            data RefGuard<'a> access |layout|::DroppedBy<|reflect|::callable(release_ref)> {
                inner: MaybeRef<'a>;
            }
            machine release_ref<'a>(guard: RefGuard<'a>) {
                let { inner } = move guard;
                transition move inner {
                    MaybeRef::Holding { target } -> set_target(target),
                    MaybeRef::Inert -> {},
                }
                machine set_target(target: @mutable Counter) {
                    target.value = 99u64;
                }
            }
            machine require_ten(value: u64) -> u64 requires value == 10u64 { value }
            machine entry(flag: bool8) -> u64 {
                mutable counter: Counter = Counter { value: 10u64 };
                let _: u64 = match flag {
                    true -> {
                        let _guard: RefGuard = RefGuard { inner: BODY };
                        0u64
                    },
                    false -> 0u64,
                };
                CHECK
            }
        "#;
        let inactive_ref = ref_sum
            .replace("BODY", "MaybeRef::Inert")
            .replace("CHECK", "require_ten(counter.value)");
        let verdicts = judge_source(&inactive_ref);
        assert!(
            verdicts
                .iter()
                .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "dropping inactive MaybeRef::Inert must accept and keep backing facts: {verdicts:?}"
        );

        let active_ref_fresh = ref_sum
            .replace("BODY", "MaybeRef::Holding { target: @mutable counter }")
            .replace("CHECK", "counter.value");
        let verdicts = judge_source(&active_ref_fresh);
        assert!(
            verdicts
                .iter()
                .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "dropping active MaybeRef::Holding and reading freshly must accept: {verdicts:?}"
        );

        let active_ref_stale = ref_sum
            .replace("BODY", "MaybeRef::Holding { target: @mutable counter }")
            .replace("CHECK", "require_ten(counter.value)");
        let verdicts = judge_source(&active_ref_stale);
        assert!(
            verdicts.iter().any(|verdict| matches!(
                verdict,
                crate::RouteVerdict::Rejected { unproved, .. } if !unproved.is_empty()
            )),
            "dropping active MaybeRef::Holding must reject stale pre-drop backing fact: {verdicts:?}"
        );
    }

    #[test]
    fn machine_cleanup_site_index_tracks_existing_and_minted_sites_across_machines() {
        use super::{Callee, InvocationRow, InvocationSite, MachineCleanupSiteIndex};
        use semantic_vocabulary::{EdgeId, MachineId, TargetMachineCallable};
        use terminal_check_tables::InvocationId;

        let machine_1 = MachineId::new(1).expect("m1");
        let machine_2 = MachineId::new(2).expect("m2");
        let edge_10 = EdgeId::new(10).expect("e10");
        let edge_11 = EdgeId::new(11).expect("e11");
        let edge_12 = EdgeId::new(12).expect("e12");

        let make_row = |edge: EdgeId, action_ordinal: u32| InvocationRow {
            site: InvocationSite::Cleanup {
                edge,
                action_ordinal,
            },
            callee: Callee::Declared(TargetMachineCallable::Machine(machine_2)),
            required_contract: None,
            actuals: Default::default(),
            requirements: Default::default(),
        };

        let mut inv1: terminal_check_tables::CheckingRows<InvocationId, InvocationRow> =
            terminal_check_tables::CheckingRows::default();
        inv1.push(make_row(edge_11, 0));
        inv1.push(make_row(edge_10, 0));
        inv1.push(make_row(edge_11, 0));

        let mut index = MachineCleanupSiteIndex::default();
        index.prepare_for_machine(machine_1, &inv1);
        assert_eq!(
            index.existing_count(InvocationSite::Cleanup {
                edge: edge_10,
                action_ordinal: 0,
            }),
            1
        );
        assert_eq!(
            index.existing_count(InvocationSite::Cleanup {
                edge: edge_11,
                action_ordinal: 0,
            }),
            2
        );
        assert_eq!(
            index.existing_count(InvocationSite::Cleanup {
                edge: edge_12,
                action_ordinal: 1,
            }),
            0
        );
        assert!(!index.contains_minted(edge_12.get(), 1));
        assert!(index.record_minted(edge_12.get(), 1));
        assert!(index.contains_minted(edge_12.get(), 1));
        assert!(!index.record_minted(edge_12.get(), 1));

        // Switching machines clears both existing counts and minted sites cleanly.
        let inv2: terminal_check_tables::CheckingRows<InvocationId, InvocationRow> =
            terminal_check_tables::CheckingRows::default();
        index.prepare_for_machine(machine_2, &inv2);
        assert_eq!(
            index.existing_count(InvocationSite::Cleanup {
                edge: edge_10,
                action_ordinal: 0,
            }),
            0
        );
        assert!(!index.contains_minted(edge_12.get(), 1));
    }
}

#[cfg(test)]
mod dirty_reset_tests {
    use super::*;

    #[test]
    fn cleanup_site_index_resets_dirty_minted_slots_across_machines() {
        let mut index = MachineCleanupSiteIndex::default();
        let empty_invocations = terminal_check_tables::CheckingRows::default();
        let machine_a = semantic_vocabulary::MachineId::new(1).expect("nonzero");
        let machine_b = semantic_vocabulary::MachineId::new(2).expect("nonzero");

        index.prepare_for_machine(machine_a, &empty_invocations);
        for ordinal in 0..40u32 {
            assert!(index.record_minted(7, ordinal));
        }
        assert!(!index.record_minted(7, 0));
        let warm_capacity = index.minted_slots.len();
        assert!(warm_capacity >= 64);

        // Switching to machine B clears only the dirty slots and keeps capacity warm.
        index.prepare_for_machine(machine_b, &empty_invocations);
        assert_eq!(index.minted_slots.len(), warm_capacity);
        assert_eq!(index.minted_count, 0);
        assert!(index.dirty_minted_slots.is_empty());
        assert!(index.minted_slots.iter().all(Option::is_none));
        for ordinal in 0..40u32 {
            assert!(!index.contains_minted(7, ordinal));
        }
        assert!(index.record_minted(7, 0));
        assert_eq!(index.dirty_minted_slots.len(), 1);
    }
}
