// Anchor for `content_transformations::ancestry`: authenticates content-claim
// lineage from consumed inputs back to their entry roots across
// `TransformContent` operations, direct calls, boundary calls, block-parameter
// arrivals (`arrivals.rs`), and nominal retirements (`retirement.rs`).
//
// How it works: `validate_frontier` replays `lineage_roots` through `ancestry`
// steps using `LiveClaimFrontier` to ensure each step replaces a complete
// known parent roster and lands on the exact consumed inputs. `validate_producers`
// checks that every producer dominates the consuming operation and matches its
// actual `TransformContent` or call/retirement origins. `local_roots` walks
// backwards to entry claims, memoizing `(MachineId, ClaimId, projection)`
// results in `OriginTraversal` under a 65,536-visit work budget and 128-frame
// depth cap to keep cyclic or adversarial artifacts bounded.

// Scope boundary: boundary calls only relate an output claim to an input claim
// for compiler run/access primitives or declared unchanged-projection equations
// (`boundary_calls::compositions_with`); opaque or ungrounded calls fail closed
// rather than inferring conservation.

// Submodules: `arrivals.rs` traces block-entry claims across CFG predecessors,
// `retirement.rs` verifies nominal retirement of unreturned inputs, and inline
// `traversal_table_tests` cover the inline-16-to-open-addressed `TraversalTable`.

use semantic_vocabulary::{
    ClaimId, ContentProjectionIdentity, ContentTerm, MachineId, OperationId,
};
use terminal_psi::{
    ContentLineageStep, ContentTransformationDerivation, Operation, OperationKind, TerminalMachine,
    TerminalModule,
};

pub(crate) mod arrivals;
pub(crate) mod retirement;

type OriginKey = (MachineId, ClaimId, ContentProjectionIdentity);

const TRAVERSAL_TABLE_INLINE_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

/// Flat inline-16-to-open-addressed table for ancestry & retirement traversals.
pub(super) struct TraversalTable<K, V> {
    entries: Vec<(K, V)>, // Insertion-ordered (key, value) pairs; scanned linearly while <= 16 entries.
    slots: Option<Box<[u32]>>, // Power-of-two linear-probing index into `entries` once > 16 entries; EMPTY_SLOT = u32::MAX.
}

impl<K, V> Default for TraversalTable<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: None,
        }
    }
}

impl<K: Copy + Eq + std::hash::Hash, V> TraversalTable<K, V> {
    fn key_hash(target_key: &K) -> u64 {
        std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, target_key)
    }

    fn find_entry(&self, target_key: &K) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|(existing_key, _)| existing_key == target_key);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (Self::key_hash(target_key) as usize) & slot_mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_SLOT {
                return None;
            }
            let entry_index = slot_value as usize;
            if self.entries[entry_index].0 == *target_key {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, (existing_key, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (Self::key_hash(existing_key) as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = entry_index as u32;
        }
        self.slots = Some(slots);
    }

    pub(super) fn get(&self, target_key: &K) -> Option<&V> {
        let entry_index = self.find_entry(target_key)?;
        Some(&self.entries[entry_index].1)
    }

    pub(super) fn get_mut(&mut self, target_key: &K) -> Option<&mut V> {
        let entry_index = self.find_entry(target_key)?;
        Some(&mut self.entries[entry_index].1)
    }

    pub(super) fn insert_if_absent(&mut self, target_key: K, value: V) -> bool {
        if self.find_entry(&target_key).is_some() {
            return false;
        }
        let entry_index = self.entries.len();
        self.entries.push((target_key, value));
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_mask = slots.len() - 1;
                let mut slot_position = (Self::key_hash(&target_key) as usize) & slot_mask;
                while slots[slot_position] != EMPTY_SLOT {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = entry_index as u32;
            }
        } else if self.entries.len() > TRAVERSAL_TABLE_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
        true
    }
}

/// Live-claim frontier set backed by `TraversalTable` (inline-16 to open-addressed).
struct LiveClaimFrontier {
    states: TraversalTable<ClaimId, bool>, // Maps each seen ClaimId to whether it is currently live in the frontier.
    live_count: usize, // Exact count of entries in `states` whose value is `true`.
}

impl LiveClaimFrontier {
    fn from_roots(roots: &[ClaimId]) -> Self {
        let mut states = TraversalTable::default();
        for &claim in roots {
            states.insert_if_absent(claim, true);
        }
        Self {
            states,
            live_count: roots.len(),
        }
    }

    fn insert_live(&mut self, claim: ClaimId) -> bool {
        if let Some(live) = self.states.get_mut(&claim) {
            if *live {
                return false;
            }
            *live = true;
            self.live_count += 1;
            true
        } else {
            self.states.insert_if_absent(claim, true);
            self.live_count += 1;
            true
        }
    }

    fn remove_live(&mut self, claim: ClaimId) -> bool {
        let Some(live) = self.states.get_mut(&claim) else {
            return false;
        };
        if !*live {
            return false;
        }
        *live = false;
        self.live_count -= 1;
        true
    }
}

/// `'a` borrows the bundle whose affine walks check each callee's claims;
/// `'m` is that bundle's module.
pub(crate) struct OriginTraversal<'a, 'm> {
    forwarding: bool, // True when checking unchanged-content forwarding rather than arbitrary transformations.
    /// A bundle over the traversed module, so each callee's claim walk reuses
    /// its shared descriptor rows (`forwarding::validate_claims`).
    analyses: Option<&'a crate::module_analyses::ModuleAnalyses<'m>>,
    active: Vec<OriginKey>, // DFS recursion stack for cycle detection (capped at 128).
    completed: TraversalTable<OriginKey, Vec<ClaimId>>, // Memoized canonical root rosters per `(machine, claim, projection)`.
    remaining: usize, // Shared visit budget across all ancestry/arrival/retirement walks (starts at 65_536).
    retirement_active: Vec<(MachineId, ClaimId)>, // Active stack for nominal-retirement cycle detection (capped at 128).
    retired: TraversalTable<(MachineId, ClaimId), bool>, // Memoized retirement verdicts per `(machine, entry_claim)`.
}

impl<'a, 'm> OriginTraversal<'a, 'm> {
    pub(super) fn new() -> Self {
        Self {
            forwarding: false,
            analyses: None,
            active: Vec::new(),
            completed: TraversalTable::default(),
            remaining: 65_536,
            retirement_active: Vec::new(),
            retired: TraversalTable::default(),
        }
    }

    pub(super) fn unchanged_content() -> Self {
        Self {
            forwarding: true,
            ..Self::new()
        }
    }

    /// Check callee claims with `analyses`' walks; `None` walks each alone.
    pub(super) fn with_analyses(
        self,
        analyses: Option<&'a crate::module_analyses::ModuleAnalyses<'m>>,
    ) -> Self {
        Self { analyses, ..self }
    }

    pub(super) fn analyses(&self) -> Option<&'a crate::module_analyses::ModuleAnalyses<'m>> {
        self.analyses
    }

    pub(super) fn types<'s>(
        &'s self,
        module: &'s TerminalModule,
    ) -> crate::descriptor_lifetimes::locations::IndexedOrSlice<'s> {
        crate::descriptor_lifetimes::locations::IndexedOrSlice::new(
            self.analyses
                .map(crate::module_analyses::ModuleAnalyses::types),
            &module.types.structural_types,
        )
    }

    fn visit(&mut self) -> Result<(), &'static str> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or("content ancestry receiving work budget exhausted")?;
        Ok(())
    }
}

pub(crate) fn validate_frontier(
    derived: &ContentTransformationDerivation,
) -> Result<(), &'static str> {
    if derived.lineage_roots.is_empty()
        || derived
            .lineage_roots
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
    {
        return Err("content ancestry root roster is empty or not strictly canonical");
    }
    let mut frontier = LiveClaimFrontier::from_roots(&derived.lineage_roots);
    let mut producers: TraversalTable<OperationId, ()> = TraversalTable::default();
    for step in &derived.ancestry {
        if step.inputs.is_empty()
            || step.outputs.is_empty()
            || step.inputs.windows(2).any(|pair| pair[0] >= pair[1])
            || step.outputs.windows(2).any(|pair| pair[0] >= pair[1])
            || !producers.insert_if_absent(step.producer_operation, ())
            || !step.inputs.iter().all(|&input| frontier.remove_live(input))
        {
            return Err("content ancestry does not replace a complete known parent roster");
        }
        if !step
            .outputs
            .iter()
            .all(|&output| frontier.insert_live(output))
        {
            return Err("content ancestry duplicates a live descendant");
        }
    }
    if frontier.live_count != derived.inputs.len()
        || !derived
            .inputs
            .iter()
            .all(|input| frontier.remove_live(input.claim))
    {
        return Err("content ancestry does not end at the consumed claim frontier");
    }
    Ok(())
}

pub(crate) fn validate_producers(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    derivations: &[ContentTransformationDerivation],
) -> Result<(), &'static str> {
    let has_ancestry = derivations
        .iter()
        .any(|derived| !derived.ancestry.is_empty());
    let mut consumer_position = None;
    let mut operation_index: Vec<(OperationId, semantic_vocabulary::BlockId, usize, &Operation)> =
        if has_ancestry {
            Vec::with_capacity(
                machine
                    .blocks
                    .iter()
                    .map(|block| block.operations.len())
                    .sum(),
            )
        } else {
            Vec::new()
        };
    for block in &machine.blocks {
        for (ordinal, candidate) in block.operations.iter().enumerate() {
            if candidate.id == operation.id && consumer_position.is_none() {
                consumer_position = Some((block.id, ordinal));
            }
            if has_ancestry {
                operation_index.push((candidate.id, block.id, ordinal, candidate));
            }
        }
    }
    let (consumer_block, consumer_ord) =
        consumer_position.ok_or("content consumer position is absent")?;
    if !has_ancestry {
        return Ok(());
    }
    if operation_index.len() > 1
        && !operation_index.is_sorted_by_key(|(identity, _, _, _)| *identity)
    {
        operation_index.sort_unstable_by_key(|(identity, _, _, _)| *identity);
    }
    let dominators = crate::control_graph::dominators(machine);
    let mut traversal = OriginTraversal::new();
    for derived in derivations {
        let projection = derived
            .inputs
            .first()
            .ok_or("content ancestry has no input")?
            .projection;
        for step in &derived.ancestry {
            let entry_index = operation_index
                .binary_search_by_key(&step.producer_operation, |(identity, _, _, _)| *identity)
                .map_err(|_| "content ancestry producer is absent")?;
            let (_, producer_block, producer_ord, producer) = operation_index[entry_index];
            if (producer_block == consumer_block && producer_ord >= consumer_ord)
                || !dominators.dominates(producer_block, consumer_block)
            {
                return Err("content ancestry producer does not precede the consuming completion");
            }
            authenticate_step(module, producer, projection, step, &mut traversal)?;
        }
    }
    Ok(())
}

fn authenticate_step(
    module: &TerminalModule,
    producer: &Operation,
    projection: ContentProjectionIdentity,
    step: &ContentLineageStep,
    traversal: &mut OriginTraversal,
) -> Result<(), &'static str> {
    if let OperationKind::TransformContent { derivations, .. } = &producer.kind {
        if derivations.iter().any(|derived| {
            let mut inputs = derived
                .inputs
                .iter()
                .filter(|input| input.projection == projection)
                .map(|input| input.claim)
                .collect::<Vec<_>>();
            let mut outputs = derived
                .outputs
                .iter()
                .filter(|output| output.projection == projection)
                .map(|output| output.claim)
                .collect::<Vec<_>>();
            if inputs.len() > 1 && !inputs.is_sorted() {
                inputs.sort_unstable();
            }
            if outputs.len() > 1 && !outputs.is_sorted() {
                outputs.sort_unstable();
            }
            inputs == step.inputs && outputs == step.outputs
        }) {
            return Ok(());
        }
        return Err("content ancestry differs from its completed transformation");
    }
    let mut inputs = Vec::new();
    for output in &step.outputs {
        inputs.extend(call_input_origins(
            module, producer, *output, projection, traversal,
        )?);
    }
    if inputs.len() > 1 {
        if !inputs.is_sorted() {
            inputs.sort_unstable();
        }
        inputs.dedup();
    }
    let initial_len = inputs.len();
    for input in &step.inputs {
        if inputs[..initial_len].binary_search(input).is_err()
            && retirement::call_input_is_retired(module, producer, *input, projection, traversal)?
        {
            inputs.push(*input);
        }
    }
    if inputs.len() > initial_len && inputs.len() > 1 && !inputs.is_sorted() {
        inputs.sort_unstable();
    }
    if inputs != step.inputs {
        return Err("content ancestry call inputs differ from its exact returned claim origins");
    }
    Ok(())
}

fn call_input_origins(
    module: &TerminalModule,
    operation: &Operation,
    output: ClaimId,
    projection: ContentProjectionIdentity,
    traversal: &mut OriginTraversal,
) -> Result<Vec<ClaimId>, &'static str> {
    let callee = operation
        .kind
        .direct_callee()
        .and_then(|identity| module.machine(identity))
        .ok_or("content ancestry requires an authenticated returning callable")?;
    let result = operation
        .result
        .as_structural()
        .ok_or("content ancestry call has no structural result")?;
    let output = result
        .claims
        .iter()
        .find(|binding| binding.claim == output)
        .ok_or("content ancestry output is absent from its call result")?;
    if traversal.forwarding {
        let input =
            super::forwarding::call_input(module, callee, &output.path, projection, traversal)?;
        return Ok(vec![transferred_input(callee, operation, input)?]);
    }
    let mut origin = None;
    for block in &callee.blocks {
        traversal.visit()?;
        let terminal_psi::Terminator::ReturnStructural {
            returned_claims, ..
        } = &block.terminator
        else {
            continue;
        };
        let returned = returned_claims
            .iter()
            .find(|binding| binding.path == output.path)
            .ok_or("content ancestry result lacks an exact returned-claim correspondence")?;
        let roots = local_roots(module, callee, returned.claim, projection, traversal)?;
        let mut candidate = Vec::with_capacity(roots.len());
        for root in roots {
            candidate.push(transferred_input(callee, operation, root)?);
        }
        if candidate.len() > 1 {
            if !candidate.is_sorted() {
                candidate.sort_unstable();
            }
            candidate.dedup();
        }
        if candidate.is_empty()
            || origin
                .as_ref()
                .is_some_and(|previous| previous != &candidate)
        {
            return Err("content ancestry has ambiguous normal-return input rosters");
        }
        origin = Some(candidate);
    }
    origin.ok_or("content ancestry callee has no grounded normal result")
}

/// A boundary call's result claim descends from the claim it consumed only
/// where the boundary declares that this projection is unchanged: an
/// equation `P(old(@input)) == P(@result)` instantiated at this call
/// (`boundary_calls::compositions`). The equation is the boundary's
/// published contract; its provider is checked against it separately. A
/// call with no such equation for this projection and result claim relates
/// nothing, so the caller cannot restate the content as conserved.
fn boundary_input_origins(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    output: ClaimId,
    projection: ContentProjectionIdentity,
    traversal: &OriginTraversal<'_, '_>,
) -> Result<Vec<ClaimId>, &'static str> {
    let result = operation
        .result
        .as_structural()
        .ok_or("content ancestry call has no structural result")?;
    let binding = result
        .claims
        .iter()
        .find(|binding| binding.claim == output)
        .ok_or("content ancestry output is absent from its call result")?;
    if let terminal_psi::OperationKind::BoundaryCall {
        boundary,
        completion_receipts,
        ..
    } = &operation.kind
        && let Some(declaration) = module.boundary_machine(*boundary)
        && let Some(execution) = declaration.declaration.as_ref().map(|row| row.execution)
    {
        match execution {
            terminal_psi::CheckedBoundaryExecution::ByteRun(byte_op) => {
                match byte_op {
                    language_core::sealed_intrinsics::ByteRunOperation::InitializeZeroedBytes => {
                        crate::storage::run_custody::byte_run_initialize_contract(
                            &module.types.structural_types,
                            declaration,
                        )?;
                    }
                    language_core::sealed_intrinsics::ByteRunOperation::RetireByteRun
                    | language_core::sealed_intrinsics::ByteRunOperation::RetirePlainRun => {
                        crate::storage::run_custody::byte_run_retire_contract(
                            &module.types.structural_types,
                            declaration,
                        )?;
                    }
                }
                let [receipt] = completion_receipts.as_slice() else {
                    return Err("content ancestry byte-run transfer lost an owned input claim");
                };
                return Ok(vec![receipt.claim]);
            }
            terminal_psi::CheckedBoundaryExecution::ZeroedRun { .. } => {
                crate::storage::run_custody::zeroed_run_initialize_contract(
                    &module.types.structural_types,
                    declaration,
                )?;
                let [receipt] = completion_receipts.as_slice() else {
                    return Err("content ancestry zeroed-run transfer lost an owned input claim");
                };
                return Ok(vec![receipt.claim]);
            }
            terminal_psi::CheckedBoundaryExecution::RunPartition(partition) => {
                let expected_inputs = match partition {
                    language_core::sealed_intrinsics::RunPartitionOperation::Split => {
                        crate::storage::run_custody::run_split_contract(
                            &module.types.structural_types,
                            declaration,
                        )?;
                        1
                    }
                    language_core::sealed_intrinsics::RunPartitionOperation::Merge => {
                        crate::storage::run_custody::run_merge_contract(
                            &module.types.structural_types,
                            declaration,
                        )?;
                        2
                    }
                };
                if completion_receipts.len() != expected_inputs {
                    return Err("content ancestry run partition lost an owned input claim");
                }
                return Ok(match completion_receipts.as_slice() {
                    [only] => vec![only.claim],
                    [a, b] if a.claim == b.claim => vec![a.claim],
                    [a, b] if a.claim < b.claim => vec![a.claim, b.claim],
                    [a, b] => vec![b.claim, a.claim],
                    _ => unreachable!(),
                });
            }
            terminal_psi::CheckedBoundaryExecution::AccessInitialize
            | terminal_psi::CheckedBoundaryExecution::AccessMoveOut
            | terminal_psi::CheckedBoundaryExecution::AccessRelocate => {
                let expected_operation = match execution {
                    terminal_psi::CheckedBoundaryExecution::AccessInitialize => {
                        terminal_psi::TerminalAccessLifecycleOperation::Initialize
                    }
                    terminal_psi::CheckedBoundaryExecution::AccessMoveOut => {
                        terminal_psi::TerminalAccessLifecycleOperation::MoveOut
                    }
                    terminal_psi::CheckedBoundaryExecution::AccessRelocate => {
                        terminal_psi::TerminalAccessLifecycleOperation::Relocate
                    }
                    _ => unreachable!(),
                };
                let plan = module
                    .access
                    .access_lifecycle_plans
                    .iter()
                    .find(|plan| plan.boundary == *boundary && plan.operation == expected_operation)
                    .ok_or(
                        "content ancestry access lifecycle boundary has no matching lifecycle plan",
                    )?;
                let output_tip = crate::runtime_structural_path_tip(
                    traversal.types(module),
                    result.structural_type,
                    &binding.path,
                )
                .ok_or("content ancestry access lifecycle output path is not a declared carrier")?;
                if output_tip.id == plan.storage.carrier {
                    let receipt = crate::exactly_one::exactly_one(
                        completion_receipts.iter(),
                        |receipt| receipt.argument_index == 0 && receipt.path.is_empty(),
                    )
                    .ok_or(
                        "content ancestry access lifecycle call has no unique consumed storage claim",
                    )?;
                    return Ok(vec![receipt.claim]);
                }
            }
            _ => {}
        }
    }
    let mut origin = None;
    for row in
        super::boundary_calls::compositions_with(module, traversal.analyses(), machine, operation)?
    {
        let (
            ContentTerm::Projection {
                projection: left,
                subject: left_subject,
            },
            ContentTerm::Projection {
                projection: right,
                subject: right_subject,
            },
        ) = (row.derived.left(), row.derived.right())
        else {
            continue;
        };
        if *left != projection || *right != projection {
            continue;
        }
        let returned = match (
            left_subject.root == result.place,
            right_subject.root == result.place,
        ) {
            (true, false) => left_subject,
            (false, true) => right_subject,
            _ => continue,
        };
        let path = super::structural_path(
            traversal.types(module),
            &module.identities,
            result.structural_type,
            &returned.segments,
        )
        .ok_or("content ancestry boundary output path is not a declared projection")?;
        if path != binding.path {
            continue;
        }
        let [input] = row.input_claims.as_slice() else {
            return Err("content ancestry boundary equation consumes more than one claim");
        };
        if origin
            .replace(*input)
            .is_some_and(|previous| previous != *input)
        {
            return Err("content ancestry boundary call has conflicting input claims");
        }
    }
    origin
        .map(|input| vec![input])
        .ok_or("content ancestry boundary call declares no unchanged projection for its result")
}

fn transferred_input(
    callee: &TerminalMachine,
    operation: &Operation,
    root: ClaimId,
) -> Result<ClaimId, &'static str> {
    let entry = callee
        .entry_claims
        .iter()
        .find(|entry| entry.claim == root)
        .ok_or("content ancestry callee root is not an owned input")?;
    let parameter = callee
        .structural_parameters
        .iter()
        .position(|parameter| parameter.place == entry.input)
        .ok_or("content ancestry entry has no structural parameter")?;
    let mut matching = operation.kind.claim_transfers().iter().filter(|transfer| {
        transfer.argument_index as usize == parameter && transfer.path == entry.path
    });
    let transfer = matching
        .next()
        .ok_or("content ancestry entry has no exact actual claim transfer")?;
    if matching.next().is_some() {
        return Err("content ancestry entry has ambiguous actual claim transfers");
    }
    Ok(transfer.claim)
}

pub(super) fn local_roots(
    module: &TerminalModule,
    machine: &TerminalMachine,
    claim: ClaimId,
    projection: ContentProjectionIdentity,
    traversal: &mut OriginTraversal,
) -> Result<Vec<ClaimId>, &'static str> {
    traversal.visit()?;
    let key = (machine.id, claim, projection);
    if let Some(existing_roots) = traversal.completed.get(&key) {
        return Ok(existing_roots.clone());
    }
    if machine.content_entry_claims.iter().any(|entry| {
        entry.claim == claim
            && entry
                .projections
                .iter()
                .any(|row| row.projection == projection)
    }) {
        return Ok(vec![claim]);
    }
    if traversal.active.contains(&key) {
        return Err("content ancestry is circular rather than grounded in an input");
    }
    if traversal.active.len() >= 128 {
        return Err("content ancestry receiving depth budget exhausted");
    }
    traversal.active.push(key);
    let result = (|| {
        let mut roots = arrivals::roots(module, machine, claim, projection, traversal)?;
        for operation in machine.blocks.iter().flat_map(|block| &block.operations) {
            traversal.visit()?;
            let mut candidates = Vec::new();
            if let OperationKind::TransformContent { derivations, .. } = &operation.kind {
                for derived in derivations.iter().filter(|derived| {
                    derived
                        .outputs
                        .iter()
                        .any(|output| output.claim == claim && output.projection == projection)
                }) {
                    if derived.inputs.is_empty() {
                        return Err("content ancestry transformation has no parent");
                    }
                    let mut parents = Vec::new();
                    for input in &derived.inputs {
                        if input.projection != projection {
                            return Err("content ancestry changes qualification owner");
                        }
                        parents.push(input.claim);
                    }
                    candidates.push(parents);
                }
            } else if operation.kind.direct_callee().is_some()
                && operation
                    .result
                    .as_structural()
                    .is_some_and(|result| result.claims.iter().any(|output| output.claim == claim))
            {
                candidates.push(call_input_origins(
                    module, operation, claim, projection, traversal,
                )?);
            } else if let OperationKind::BoundaryCall { boundary, .. } = &operation.kind
                && let Some(result) = operation.result.as_structural()
                && let Some(binding) = result.claims.iter().find(|output| output.claim == claim)
            {
                let (result_domains, _) = terminal_psi::StructuralPathQualification::select(
                    &result.qualifications,
                    &result.projected_qualifications,
                    &binding.path,
                );
                let establishes_projection =
                    module
                        .boundary_machine(*boundary)
                        .is_some_and(|declaration| {
                            let contract_result = declaration.structural_contract_result();
                            module.types.structural_domains.iter().any(|domain| {
                                let establishes_at_path = result_domains.contains(&domain.id)
                                    || contract_result.is_some_and(|(declared_result, carrier)| {
                                        declaration.membership_ensures.iter().any(|row| {
                                            let terminal_psi::RuntimeDomainMembership::Structural {
                                                root,
                                                path,
                                                version,
                                                domain: ensured,
                                            } = row
                                            else {
                                                return false;
                                            };
                                            *ensured == domain.id
                                            && *root == declared_result
                                            && *version
                                                == semantic_vocabulary::ContentPlaceVersion::Current
                                            && crate::canonical_structural_storage_path(
                                                traversal.types(module),
                                                carrier,
                                                path,
                                            )
                                            .is_some_and(|resolved| resolved == binding.path)
                                        })
                                    });
                                establishes_at_path
                                    && domain
                                        .content_projection
                                        .as_ref()
                                        .is_some_and(|row| row.identity == projection)
                                    && domain.authorizes_boundary_requirement(
                                        declaration.identity,
                                        declaration
                                            .declaration
                                            .as_ref()
                                            .map(|callable| &callable.source.state),
                                    )
                            })
                        });
                if establishes_projection {
                    if roots.as_ref().is_some_and(|previous| previous != &[claim]) {
                        return Err("content ancestry has conflicting producer input rosters");
                    }
                    roots = Some(vec![claim]);
                    continue;
                }
                candidates.push(boundary_input_origins(
                    module, machine, operation, claim, projection, traversal,
                )?);
            }
            for parents in candidates {
                let mut candidate = Vec::new();
                for parent in parents {
                    candidate.extend(local_roots(module, machine, parent, projection, traversal)?);
                }
                if candidate.len() > 1 {
                    if !candidate.is_sorted() {
                        candidate.sort_unstable();
                    }
                    candidate.dedup();
                }
                if candidate.is_empty()
                    || roots
                        .as_ref()
                        .is_some_and(|previous| previous != &candidate)
                {
                    return Err("content ancestry has conflicting producer input rosters");
                }
                roots = Some(candidate);
            }
        }
        roots.ok_or("content ancestry cannot relate the returned qualification to an input")
    })();
    traversal.active.pop();
    if let Ok(roots) = &result {
        traversal.completed.insert_if_absent(key, roots.clone());
    }
    result
}

#[cfg(test)]
mod traversal_table_tests {
    use super::*;

    #[test]
    fn traversal_table_rehashes_and_preserves_first_value() {
        let mut table: TraversalTable<(MachineId, ClaimId), u64> = TraversalTable::default();
        for step in 1u64..=36 {
            let entry_key = (
                MachineId::new(step).expect("nonzero machine"),
                ClaimId::new(step * 2).expect("nonzero claim"),
            );
            table.insert_if_absent(entry_key, step * 10);
            table.insert_if_absent(entry_key, step * 100);
        }
        assert!(table.slots.is_some());
        for step in 1u64..=36 {
            let entry_key = (
                MachineId::new(step).expect("nonzero machine"),
                ClaimId::new(step * 2).expect("nonzero claim"),
            );
            assert_eq!(table.get(&entry_key), Some(&(step * 10)));
        }
        let absent = (
            MachineId::new(999).expect("nonzero machine"),
            ClaimId::new(999).expect("nonzero claim"),
        );
        assert_eq!(table.get(&absent), None);
    }

    #[test]
    fn live_claim_frontier_promotes_past_inline_and_tracks_retirements() {
        let roots: Vec<ClaimId> = (1u64..=24)
            .map(|id| ClaimId::new(id).expect("nonzero claim"))
            .collect();
        let mut frontier = LiveClaimFrontier::from_roots(&roots);
        assert_eq!(frontier.live_count, 24);
        assert!(frontier.states.slots.is_some());

        let claim_3 = ClaimId::new(3).expect("nonzero claim");
        let claim_25 = ClaimId::new(25).expect("nonzero claim");
        assert!(!frontier.insert_live(claim_3));
        assert!(frontier.remove_live(claim_3));
        assert!(!frontier.remove_live(claim_3));
        assert_eq!(frontier.live_count, 23);

        // Re-inserting a retired claim and inserting a fresh claim both succeed once.
        assert!(frontier.insert_live(claim_3));
        assert!(!frontier.insert_live(claim_3));
        assert!(frontier.insert_live(claim_25));
        assert_eq!(frontier.live_count, 25);
    }
}
