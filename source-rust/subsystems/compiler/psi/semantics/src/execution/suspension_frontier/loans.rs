// Traces live loans, reborrow lineages, aggregate-carried references, completed
// call outputs, and backing storage roots across suspension crossings via
// descriptor flow (`suspension_frontier` submodule).

use arena::{Handle, HandleSpan};
use semantic_vocabulary::{OperationId, PlaceId, StructuralTypeId};
use terminal_psi::{
    ByteSequenceCarrier, Operation, OperationKind, StructuralAccess, StructuralArgument,
    StructuralPathSegment, StructuralTypeShape, TerminalMachine, TerminalModule,
    TerminalSuspensionLiveValue, TerminalSuspensionLoan, TerminalSuspensionLoanBacking,
    TerminalSuspensionLoanCapture, TerminalSuspensionLoanResource, TerminalSuspensionLoans,
    TerminalSuspensionPlace, TerminalSuspensionStorage, TerminalSuspensionValueLoans,
    TerminalSuspensionValueType,
};

use crate::descriptor_lifetimes::{
    DescriptorLifetime, DescriptorLocation, DescriptorPosition, DescriptorSteps, FlowPredecessors,
    PreparedFlow, StructuralTypeIndex, descriptor_entry_lifetime_indexed,
    descriptor_location_lifetime_indexed, descriptor_successor_lifetime_indexed,
};
use crate::descriptor_results::DescriptorSlotKind;
use crate::descriptors::row_source::DescriptorRowSource;

use super::{Name, contains_borrows};

/// Retained input argument of a completed call that produced a borrowed output.
struct CompletedCallInput {
    argument: StructuralArgument,
    retained_path: Vec<StructuralPathSegment>,
    upgraded_mutability: bool,
}

enum BirthKind {
    /// Incoming signature parameter: either the parameter's own borrowed
    /// referent (`leaf_path.is_empty()`, `param.access != Owned`) or a
    /// borrowed leaf slot carried inside an incoming structural parameter.
    Incoming {
        param: PlaceId,
        leaf_path: Vec<StructuralPathSegment>,
        access: StructuralAccess,
    },
    /// Reference or view formation operation in this machine.
    Formation {
        operation: OperationId,
        at: DescriptorPosition,
        carrier: PlaceId,
        source: StructuralArgument,
        formed_access: StructuralAccess,
    },
    /// Completed call operation whose result carries borrows backed by one or
    /// more call arguments (checked helper or boundary/provider view).
    CallOutput {
        operation: OperationId,
        at: DescriptorPosition,
        result_place: PlaceId,
        leaf_path: Vec<StructuralPathSegment>,
        leaf_access: StructuralAccess,
        inputs: Vec<CompletedCallInput>,
    },
    /// Borrow formed directly on a CFG jump edge into a borrowed block
    /// parameter (for example, a loop-head borrow).
    EdgeBorrow {
        at: DescriptorPosition,
        source: StructuralArgument,
        access: StructuralAccess,
    },
}

type SurvivingBirthIndex = Vec<(DescriptorPosition, DescriptorLocation, usize)>;

fn record_birth_lifetime(
    index: &mut SurvivingBirthIndex,
    birth_index: usize,
    lifetime: DescriptorLifetime,
) {
    for (position, locs) in lifetime.surviving {
        for loc in locs {
            index.push((position, loc, birth_index));
        }
    }
}

/// All descriptor loan births in one machine, built lazily once per
/// `MachineFrontiers`.
pub(super) struct LoanGraph {
    births: Vec<BirthKind>,
    /// Flat sorted inverted surviving-location index: `(at, loc, birth_idx)`.
    surviving_index: SurvivingBirthIndex,
    /// Sorted `PlaceId`s defined by `EstablishByteSequenceLiteral`.
    byte_literals: Vec<PlaceId>,
    /// Sorted `(param_place, birth_idx)` for whole incoming borrowed signature
    /// parameters (`leaf_path.is_empty()`).
    incoming_whole: Vec<(PlaceId, usize)>,
}

enum ArgumentOrigin {
    /// Inline owned storage (local, owned parameter, or byte literal).
    DirectOwner(PlaceId),
    /// Direct inline projection beneath a borrowed signature parameter.
    IncomingParam {
        place: PlaceId,
        access: StructuralAccess,
    },
    /// Reborrow or forwarded carrier through a reference, view, aggregate
    /// field, or borrowed block parameter.
    Carrier {
        parent_loc: DescriptorLocation,
        source_access: StructuralAccess,
    },
}

fn descriptor_shape_access(shape: &StructuralTypeShape) -> Option<StructuralAccess> {
    match shape {
        StructuralTypeShape::Reference { access, .. } => Some(*access),
        StructuralTypeShape::ElementView { access, .. } => {
            Some(access.unwrap_or(StructuralAccess::SharedBorrow))
        }
        StructuralTypeShape::ByteSequence(
            ByteSequenceCarrier::BorrowedView { access }
            | ByteSequenceCarrier::BoundedView { access, .. },
        ) => Some(access.unwrap_or(StructuralAccess::SharedBorrow)),
        _ => None,
    }
}

fn slot_access(
    types: &StructuralTypeIndex<'_>,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> StructuralAccess {
    if let Some(tip) = crate::runtime_structural_path_tip(types, root_type, path)
        && let Some(access) = descriptor_shape_access(&tip.shape)
    {
        return access;
    }
    if let Some(field) = crate::runtime_structural_field(types, root_type, path)
        && let Some(
            ByteSequenceCarrier::BorrowedView { access }
            | ByteSequenceCarrier::BoundedView { access, .. },
        ) = field.field_type.byte_sequence_carrier()
    {
        return access.unwrap_or(StructuralAccess::SharedBorrow);
    }
    StructuralAccess::SharedBorrow
}

fn formation_source_and_access(
    types: &StructuralTypeIndex<'_>,
    operation: &Operation,
    result_type: StructuralTypeId,
) -> Option<(StructuralArgument, StructuralAccess)> {
    let result_access = || {
        types
            .find(result_type)
            .and_then(|ty| descriptor_shape_access(&ty.shape))
    };
    match &operation.kind {
        OperationKind::EstablishReference { source, .. }
        | OperationKind::EstablishAccessReference { source, .. } => {
            Some((source.clone(), source.access))
        }
        OperationKind::UpgradeMutability { source } => {
            Some((source.clone(), StructuralAccess::MutableBorrow))
        }
        OperationKind::EstablishElementView { source, .. } => {
            Some((source.clone(), StructuralAccess::SharedBorrow))
        }
        OperationKind::EstablishMutableElementView { source, .. } => {
            Some((source.clone(), StructuralAccess::MutableBorrow))
        }
        OperationKind::ElementViewSubslice { source, .. }
        | OperationKind::ElementViewFixedArray { source, .. }
        | OperationKind::ByteSequenceSubslice { source, .. } => {
            let access = result_access().unwrap_or(if source.access == StructuralAccess::Owned {
                StructuralAccess::SharedBorrow
            } else {
                source.access
            });
            Some((source.clone(), access))
        }
        _ => None,
    }
}

/// Classify the source of a borrow or call argument into a direct local owner,
/// an incoming borrowed signature parameter, or a descriptor carrier whose
/// parent loan(s) live in descriptor flow.
fn classify_argument(
    types: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    byte_literals: &[PlaceId],
    source: &StructuralArgument,
) -> Option<ArgumentOrigin> {
    let root_type = machine.structural_place_type(source.place)?;

    // 1. Any explicit `Referent` segment crosses a reference descriptor slot.
    if let Some(last_ref) = source
        .path
        .iter()
        .rposition(|segment| matches!(segment, StructuralPathSegment::Referent))
    {
        let prefix = &source.path[..last_ref];
        let parent_loc = types.descriptor_location(source.place, root_type, prefix, None)?;
        let source_access = slot_access(types, root_type, prefix);
        return Some(ArgumentOrigin::Carrier {
            parent_loc,
            source_access,
        });
    }

    // 2. Crossing an element index on an `ElementView` or borrowed `ByteSequence`
    //    reborrows that view descriptor.
    for (segment_index, segment) in source.path.iter().enumerate() {
        if !matches!(
            segment,
            StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::FixedRange { .. }
                | StructuralPathSegment::AllElements
        ) {
            continue;
        }
        let prefix = &source.path[..segment_index];
        let Some(tip) = crate::runtime_structural_path_tip(types, root_type, prefix) else {
            continue;
        };
        if tip.shape.is_view_descriptor() {
            let parent_loc = types.descriptor_location(source.place, root_type, prefix, None)?;
            let source_access =
                descriptor_shape_access(&tip.shape).unwrap_or(StructuralAccess::SharedBorrow);
            return Some(ArgumentOrigin::Carrier {
                parent_loc,
                source_access,
            });
        }
    }

    // 3. The tip itself is a reference or borrowed view descriptor (e.g.
    //    subslice, mutability upgrade, or forwarding a view/reference).
    if let Some(tip) = crate::runtime_structural_path_tip(types, root_type, &source.path)
        && let Some(source_access) = descriptor_shape_access(&tip.shape)
    {
        if source.path.is_empty() && byte_literals.binary_search(&source.place).is_ok() {
            return Some(ArgumentOrigin::DirectOwner(source.place));
        }
        let parent_loc = types.descriptor_location(source.place, root_type, &source.path, None)?;
        return Some(ArgumentOrigin::Carrier {
            parent_loc,
            source_access,
        });
    }
    if let Some(field) = crate::runtime_structural_field(types, root_type, &source.path)
        && let Some(
            ByteSequenceCarrier::BorrowedView { access }
            | ByteSequenceCarrier::BoundedView { access, .. },
        ) = field.field_type.byte_sequence_carrier()
    {
        let parent_loc = types.descriptor_location(source.place, root_type, &source.path, None)?;
        return Some(ArgumentOrigin::Carrier {
            parent_loc,
            source_access: access.unwrap_or(StructuralAccess::SharedBorrow),
        });
    }

    // 4. Inline projection beneath a local, owned parameter, incoming borrowed
    //    parameter, or borrowed block parameter.
    match machine.structural_parameter(source.place) {
        None => Some(ArgumentOrigin::DirectOwner(source.place)),
        Some(param) if param.access == StructuralAccess::Owned => {
            Some(ArgumentOrigin::DirectOwner(source.place))
        }
        Some(param)
            if machine
                .signature_structural_parameter(source.place)
                .is_some() =>
        {
            Some(ArgumentOrigin::IncomingParam {
                place: source.place,
                access: param.access,
            })
        }
        Some(param) => Some(ArgumentOrigin::Carrier {
            parent_loc: DescriptorLocation::whole(source.place),
            source_access: param.access,
        }),
    }
}

impl LoanGraph {
    pub(super) fn build(
        module: &TerminalModule,
        machine: &TerminalMachine,
        rows: &DescriptorRowSource<'_, '_>,
    ) -> Self {
        let body =
            crate::module_analyses::body_cursor::MachineBodyRef::from_machine_in(module, machine);
        let mut byte_literals = Vec::new();
        for block_slot in 0..body.len() {
            for op_index in 0..body.block_op_count(block_slot) {
                if let Some((_, row)) = body.slab_op_row(block_slot, op_index)
                    && row.op_tag()
                        != Some(
                            terminal_psi::machines::body_slab::OpTag::EstablishByteSequenceLiteral,
                        )
                {
                    continue;
                }
                if let OperationKind::EstablishByteSequenceLiteral { destination, .. } =
                    body.op_at(block_slot, op_index).kind
                {
                    byte_literals.push(destination);
                }
            }
        }
        if byte_literals.len() > 1 && !byte_literals.windows(2).all(|pair| pair[0] < pair[1]) {
            if !byte_literals.is_sorted() {
                byte_literals.sort_unstable();
            }
            byte_literals.dedup();
        }

        // Load full interprocedural BorrowedStorage flow when available,
        // falling back cleanly to raw machine flow or empty flow so minimal
        // synthetic modules never fail to build a plan.
        let graphs = rows
            .closure(DescriptorSlotKind::BorrowedStorage, [machine.id])
            .ok();
        let analyses = graphs.as_ref().and_then(|_| rows.analyses().ok());
        let mut analysis = graphs.as_ref().zip(analyses).map(|(graphs, analyses)| {
            analyses.analysis(DescriptorSlotKind::BorrowedStorage, graphs)
        });
        let prepared = analysis
            .as_mut()
            .and_then(|analysis| analysis.compact_flow_arc(machine.id).ok());
        let fallback;
        let flow = if let Some(flow) = prepared.as_deref() {
            Some(flow)
        } else {
            fallback = graphs
                .as_ref()
                .and_then(|graphs| graphs.machine(machine.id))
                .map(|graph| PreparedFlow::new(&graph.flow));
            fallback.as_ref()
        };
        let predecessors = flow.map(FlowPredecessors::new);
        let entry_at = (machine.entry, 0u32);
        let types = rows.type_index();

        let mut births = Vec::new();
        let mut surviving_index: SurvivingBirthIndex = Vec::new();
        let mut incoming_whole = Vec::new();

        // 1. Incoming signature parameters (whole borrowed params + borrowed
        //    leaf slots inside incoming structural parameters).
        for param in &machine.structural_parameters {
            if param.access != StructuralAccess::Owned {
                let whole = DescriptorLocation::whole(param.place);
                let birth_index = births.len();
                births.push(BirthKind::Incoming {
                    param: param.place,
                    leaf_path: Vec::new(),
                    access: param.access,
                });
                if let (Some(steps), Some(predecessors)) = (flow, predecessors.as_ref()) {
                    let lifetime = descriptor_entry_lifetime_indexed(
                        steps,
                        predecessors,
                        None,
                        entry_at,
                        &whole,
                    );
                    record_birth_lifetime(&mut surviving_index, birth_index, lifetime);
                }
                incoming_whole.push((param.place, birth_index));
            }
            if contains_borrows(types, param.structural_type)
                && let Some(inventory) = DescriptorSlotKind::BorrowedStorage.inventory_indexed(
                    types,
                    param.place,
                    param.structural_type,
                )
            {
                for slot in inventory.slots {
                    if slot.path.is_empty() && param.access != StructuralAccess::Owned {
                        continue;
                    }
                    let Some(leaf_path) = types.descriptor_path(param.structural_type, &slot.path)
                    else {
                        continue;
                    };
                    let access = slot_access(types, param.structural_type, &leaf_path);
                    let birth_index = births.len();
                    births.push(BirthKind::Incoming {
                        param: param.place,
                        leaf_path,
                        access,
                    });
                    if let (Some(steps), Some(predecessors)) = (flow, predecessors.as_ref()) {
                        let lifetime = descriptor_entry_lifetime_indexed(
                            steps,
                            predecessors,
                            None,
                            entry_at,
                            &slot,
                        );
                        record_birth_lifetime(&mut surviving_index, birth_index, lifetime);
                    }
                }
            }
        }
        if incoming_whole.len() > 1 && !incoming_whole.is_sorted_by_key(|(place, _)| *place) {
            incoming_whole.sort_unstable_by_key(|(place, _)| *place);
        }

        // 2. Reference / view formations and edge borrows first, then completed
        //    call outputs (so call outputs can see which derivations already
        //    transport an existing formation or incoming birth).
        if let (Some(steps), Some(predecessors)) = (flow, predecessors.as_ref()) {
            let mut candidate_calls = Vec::new();
            for block_slot in 0..body.len() {
                let block_id = body.block_id(block_slot);
                let op_count = body.block_op_count(block_slot);
                for index in 0..op_count {
                    if let Some((_, row)) = body.slab_op_row(block_slot, index)
                        && row.result_kind != 2
                    {
                        continue;
                    }
                    let operation = body.op_at(block_slot, index);
                    let at = (block_id, index as u32);
                    let Some(result) = operation.result.as_structural() else {
                        continue;
                    };
                    if let Some((source, formed_access)) =
                        formation_source_and_access(types, &operation, result.structural_type)
                    {
                        let loc = DescriptorLocation::whole(result.place);
                        let lifetime = descriptor_location_lifetime_indexed(
                            steps,
                            predecessors,
                            None,
                            at,
                            &loc,
                        );
                        let birth_index = births.len();
                        births.push(BirthKind::Formation {
                            operation: operation.id,
                            at,
                            carrier: result.place,
                            source,
                            formed_access,
                        });
                        record_birth_lifetime(&mut surviving_index, birth_index, lifetime);
                        continue;
                    }
                    let is_call = operation.declared_invocation().is_some()
                        || operation.kind.callable_invocation().is_some();
                    if is_call && contains_borrows(types, result.structural_type) {
                        let owned_result = result.clone();
                        candidate_calls.push((at, operation, owned_result));
                    }
                }

                // 3. Edge-formed borrows into borrowed block parameters.
                let edge_at = (block_id, op_count as u32);
                let terminator = body.terminator_at(block_slot);
                for (_, target_id, args) in terminator.successor_edge_transfers() {
                    let Some(target_slot) = body.block_slot(target_id) else {
                        continue;
                    };
                    for (arg, param) in args
                        .iter()
                        .zip(body.block_structural_parameters(target_slot))
                    {
                        if param.access == StructuralAccess::Owned {
                            continue;
                        }
                        let loc = DescriptorLocation::whole(param.place);
                        if let Some(lifetime) = descriptor_successor_lifetime_indexed(
                            steps,
                            predecessors,
                            None,
                            edge_at,
                            (target_id, 0),
                            &loc,
                        ) {
                            let birth_index = births.len();
                            births.push(BirthKind::EdgeBorrow {
                                at: edge_at,
                                source: arg.clone(),
                                access: param.access,
                            });
                            record_birth_lifetime(&mut surviving_index, birth_index, lifetime);
                        }
                    }
                }
            }

            // 4. Completed call outputs whose retained result introduces a
            //    post-call loan (for example a checked helper returning a
            //    borrowed field or a boundary/provider view).
            let pre_call_len = surviving_index.len();
            if !candidate_calls.is_empty() && pre_call_len > 1 && !surviving_index.is_sorted() {
                surviving_index.sort_unstable();
            }
            for (at, operation, result) in candidate_calls {
                let Some(inventory) = DescriptorSlotKind::BorrowedStorage.inventory_indexed(
                    types,
                    result.place,
                    result.structural_type,
                ) else {
                    continue;
                };
                let call_arguments = terminal_psi::call_structural_arguments(&operation.kind);
                let retained = analysis.as_mut().and_then(|analysis| {
                    crate::reference_call_lifetimes_indexed(
                        module,
                        machine,
                        &operation,
                        analysis,
                        crate::CallLifetimeIndex {
                            predecessors,
                            cutoff: None,
                            at,
                            include_surviving: true,
                        },
                    )
                    .ok()
                });
                for slot in inventory.slots {
                    // If an existing incoming/formation birth already flows
                    // through this call into `slot` (e.g. forwarding a stored
                    // reference inside an owned argument), keep that direct
                    // lineage rather than creating a duplicate CallOutput.
                    let existing_entries = &surviving_index[..pre_call_len];
                    let transported_from_existing =
                        steps.get(&at).is_some_and(|step| {
                            step.derivations.iter().any(|(source, destination)| {
                                if destination != &slot {
                                    return false;
                                }
                                let start =
                                    existing_entries.partition_point(|(position, location, _)| {
                                        *position < at || (*position == at && location < source)
                                    });
                                existing_entries.get(start).is_some_and(
                                    |(position, location, _)| *position == at && location == source,
                                )
                            })
                        });
                    if transported_from_existing {
                        continue;
                    }
                    let Some(leaf_path) = types.descriptor_path(result.structural_type, &slot.path)
                    else {
                        continue;
                    };
                    let leaf_access = slot_access(types, result.structural_type, &leaf_path);
                    let mut inputs = Vec::new();
                    if let Some(ref retained_list) = retained {
                        for item in retained_list {
                            if let Some(arg) = call_arguments.get(item.position) {
                                inputs.push(CompletedCallInput {
                                    argument: arg.clone(),
                                    retained_path: item.path.clone(),
                                    upgraded_mutability: item.upgraded_mutability,
                                });
                            }
                        }
                    } else {
                        for arg in call_arguments {
                            let arg_borrows = arg.access != StructuralAccess::Owned
                                || machine
                                    .structural_place_type(arg.place)
                                    .and_then(|ty| {
                                        crate::runtime_structural_path_tip(types, ty, &arg.path)
                                    })
                                    .is_some_and(|ty| contains_borrows(types, ty.id));
                            if arg_borrows {
                                inputs.push(CompletedCallInput {
                                    argument: arg.clone(),
                                    retained_path: arg.path.to_vec(),
                                    upgraded_mutability: false,
                                });
                            }
                        }
                    }
                    if inputs.is_empty() {
                        continue;
                    }
                    let lifetime =
                        descriptor_location_lifetime_indexed(steps, predecessors, None, at, &slot);
                    let birth_index = births.len();
                    births.push(BirthKind::CallOutput {
                        operation: operation.id,
                        at,
                        result_place: result.place,
                        leaf_path,
                        leaf_access,
                        inputs,
                    });
                    record_birth_lifetime(&mut surviving_index, birth_index, lifetime);
                }
            }
        }
        if surviving_index.len() > 1 && !surviving_index.is_sorted() {
            surviving_index.sort_unstable();
        }

        Self {
            births,
            surviving_index,
            byte_literals,
            incoming_whole,
        }
    }

    fn incoming_whole_birth(&self, place: PlaceId) -> Option<usize> {
        self.incoming_whole
            .binary_search_by_key(&place, |(id, _)| *id)
            .ok()
            .map(|slot| self.incoming_whole[slot].1)
    }

    fn surviving_births<'a>(
        &'a self,
        at: DescriptorPosition,
        loc: &'a DescriptorLocation,
        exclude: Option<usize>,
    ) -> impl Iterator<Item = usize> + 'a {
        let start = self
            .surviving_index
            .partition_point(|(position, location, _)| {
                *position < at || (*position == at && location < loc)
            });
        self.surviving_index[start..]
            .iter()
            .take_while(move |(position, location, _)| *position == at && location == loc)
            .map(|&(_, _, birth_index)| birth_index)
            .filter(move |&birth_index| exclude != Some(birth_index))
    }

    /// Phase 1: discover every backing root (`PlaceId`) needed to keep live
    /// loans and borrowed call arguments valid across `call` at `at`, and
    /// insert them into `live` before `live_values` is sorted.
    pub(super) fn retain_backing_roots(
        &self,
        types: &StructuralTypeIndex<'_>,
        machine: &TerminalMachine,
        at: DescriptorPosition,
        call: &Operation,
        live: &mut Vec<Name>,
    ) {
        let mut visited_births = vec![false; self.births.len()];
        let mut extra_roots = Vec::new();

        // 1. Live structural roots in `live`.
        let initial_roots: Vec<PlaceId> = live
            .iter()
            .filter_map(|name| match *name {
                Name::Root(root) => Some(root),
                Name::Value(_) => None,
            })
            .collect();
        for root in initial_roots {
            self.collect_place_backing(
                types,
                machine,
                at,
                root,
                &[],
                &mut visited_births,
                &mut extra_roots,
            );
        }

        // 2. Call arguments of the suspending call itself (both borrowed
        //    arguments and owned borrow-carrying aggregates).
        for argument in terminal_psi::call_structural_arguments(&call.kind) {
            if argument.access != StructuralAccess::Owned {
                self.collect_argument_backing(
                    types,
                    machine,
                    at,
                    argument,
                    &mut visited_births,
                    &mut extra_roots,
                );
            }
            if let Some(root_ty) = machine.structural_place_type(argument.place)
                && let Some(tip) =
                    crate::runtime_structural_path_tip(types, root_ty, &argument.path)
                && contains_borrows(types, tip.id)
            {
                self.collect_place_backing(
                    types,
                    machine,
                    at,
                    argument.place,
                    &argument.path,
                    &mut visited_births,
                    &mut extra_roots,
                );
            }
        }

        if !extra_roots.is_empty() {
            live.extend(extra_roots.into_iter().map(Name::Root));
            if live.len() > 1 && !live.windows(2).all(|pair| pair[0] < pair[1]) {
                if !live.is_sorted() {
                    live.sort_unstable();
                }
                live.dedup();
            }
        }
    }

    fn collect_place_backing(
        &self,
        types: &StructuralTypeIndex<'_>,
        machine: &TerminalMachine,
        at: DescriptorPosition,
        place: PlaceId,
        prefix: &[StructuralPathSegment],
        visited_births: &mut [bool],
        extra_roots: &mut Vec<PlaceId>,
    ) {
        let Some(root_ty) = machine.structural_place_type(place) else {
            return;
        };
        if prefix.is_empty()
            && machine
                .structural_parameter(place)
                .is_some_and(|param| param.access != StructuralAccess::Owned)
            && machine.signature_structural_parameter(place).is_none()
        {
            let whole = DescriptorLocation::whole(place);
            for birth_index in self.surviving_births(at, &whole, None) {
                self.collect_birth_backing(
                    types,
                    machine,
                    birth_index,
                    visited_births,
                    extra_roots,
                );
            }
        }
        let Some(tip) = crate::runtime_structural_path_tip(types, root_ty, prefix) else {
            return;
        };
        if !contains_borrows(types, tip.id) {
            return;
        }
        let Some(inventory) =
            DescriptorSlotKind::BorrowedStorage.inventory_indexed(types, place, tip.id)
        else {
            return;
        };
        let prefix_loc = if prefix.is_empty() {
            Some(DescriptorLocation::whole(place))
        } else {
            types.descriptor_location(place, root_ty, prefix, None)
        };
        let Some(mut full) = prefix_loc else {
            return;
        };
        let prefix_len = full.path.len();
        for slot in inventory.slots {
            full.path.truncate(prefix_len);
            full.path.extend_from_slice(&slot.path);
            for birth_index in self.surviving_births(at, &full, None) {
                self.collect_birth_backing(
                    types,
                    machine,
                    birth_index,
                    visited_births,
                    extra_roots,
                );
            }
        }
    }

    fn collect_argument_backing(
        &self,
        types: &StructuralTypeIndex<'_>,
        machine: &TerminalMachine,
        at: DescriptorPosition,
        source: &StructuralArgument,
        visited_births: &mut [bool],
        extra_roots: &mut Vec<PlaceId>,
    ) {
        let Some(origin) = classify_argument(types, machine, &self.byte_literals, source) else {
            return;
        };
        match origin {
            ArgumentOrigin::DirectOwner(owner) => {
                extra_roots.push(owner);
            }
            ArgumentOrigin::IncomingParam { place, .. } => {
                extra_roots.push(place);
            }
            ArgumentOrigin::Carrier { parent_loc, .. } => {
                for parent_index in self.surviving_births(at, &parent_loc, None) {
                    self.collect_birth_backing(
                        types,
                        machine,
                        parent_index,
                        visited_births,
                        extra_roots,
                    );
                }
            }
        }
    }

    fn collect_birth_backing(
        &self,
        types: &StructuralTypeIndex<'_>,
        machine: &TerminalMachine,
        birth_index: usize,
        visited_births: &mut [bool],
        extra_roots: &mut Vec<PlaceId>,
    ) {
        if visited_births[birth_index] {
            return;
        }
        visited_births[birth_index] = true;
        match &self.births[birth_index] {
            BirthKind::Incoming { param, .. } => {
                extra_roots.push(*param);
            }
            BirthKind::Formation { at, source, .. } | BirthKind::EdgeBorrow { at, source, .. } => {
                let Some(origin) = classify_argument(types, machine, &self.byte_literals, source)
                else {
                    return;
                };
                match origin {
                    ArgumentOrigin::DirectOwner(owner) => {
                        extra_roots.push(owner);
                    }
                    ArgumentOrigin::IncomingParam { place, .. } => {
                        extra_roots.push(place);
                    }
                    ArgumentOrigin::Carrier { parent_loc, .. } => {
                        for parent_index in
                            self.surviving_births(*at, &parent_loc, Some(birth_index))
                        {
                            self.collect_birth_backing(
                                types,
                                machine,
                                parent_index,
                                visited_births,
                                extra_roots,
                            );
                        }
                    }
                }
            }
            BirthKind::CallOutput { at, inputs, .. } => {
                for input in inputs {
                    let arg = &input.argument;
                    if arg.access != StructuralAccess::Owned {
                        self.collect_argument_backing(
                            types,
                            machine,
                            *at,
                            arg,
                            visited_births,
                            extra_roots,
                        );
                    } else {
                        self.collect_place_backing(
                            types,
                            machine,
                            *at,
                            arg.place,
                            &arg.path,
                            visited_births,
                            extra_roots,
                        );
                    }
                }
            }
        }
    }

    /// Phase 3: materialize `TerminalSuspensionLoans` and attach `row.loans`
    /// to every live value and call argument in `rows`.
    pub(super) fn populate_loans(
        &self,
        types: &StructuralTypeIndex<'_>,
        machine: &TerminalMachine,
        at: DescriptorPosition,
        rows: &mut [TerminalSuspensionLiveValue],
    ) -> Result<TerminalSuspensionLoans, &'static str> {
        let birth_count = self.births.len();
        let mut emitter = LoanEmitter {
            graph: self,
            types,
            machine,
            rows,
            loans: TerminalSuspensionLoans::default(),
            emitted_births: vec![None; birth_count],
            visiting: vec![false; birth_count],
        };

        // Step A: incoming borrowed signature parameters (so child reborrows
        // see their `IncomingReference` handles in canonical order).
        for row_index in 0..emitter.rows.len() {
            let (param_place, param_access, param_ty) = match (
                emitter.rows[row_index].storage,
                &emitter.rows[row_index].place,
                emitter.rows[row_index].value_type,
            ) {
                (
                    TerminalSuspensionStorage::Parameter,
                    TerminalSuspensionPlace::Structural(arg),
                    TerminalSuspensionValueType::Structural(ty),
                ) if arg.path.is_empty()
                    && arg.access != StructuralAccess::Owned
                    && machine.signature_structural_parameter(arg.place).is_some() =>
                {
                    (arg.place, arg.access, ty)
                }
                (
                    TerminalSuspensionStorage::Parameter
                    | TerminalSuspensionStorage::Local
                    | TerminalSuspensionStorage::CallArgument,
                    TerminalSuspensionPlace::Scalar(..) | TerminalSuspensionPlace::Structural(..),
                    TerminalSuspensionValueType::Scalar(..)
                    | TerminalSuspensionValueType::Structural(..),
                ) => continue,
            };
            let mut links = Vec::new();
            if let Some(birth_idx) = self.incoming_whole_birth(param_place)
                && let Some(handle) = emitter.emit_birth(birth_idx)?
            {
                links.push(handle);
            }
            if contains_borrows(types, param_ty) {
                emitter.collect_slot_loans_for_row(at, param_place, &[], param_ty, &mut links)?;
            }
            if !links.is_empty() {
                sort_dedup_handles(&mut links);
                let span = emitter.loans.value_links.insert_many(links);
                emitter.rows[row_index].loans =
                    TerminalSuspensionValueLoans::Retained { links: span };
            } else if param_access != StructuralAccess::Owned && !contains_borrows(types, param_ty)
            {
                return Err("a suspended incoming borrow lost its parameter loan");
            }
        }

        // Step B: live locals and owned parameters carrying borrows.
        for row_index in 0..emitter.rows.len() {
            if emitter.rows[row_index].storage == TerminalSuspensionStorage::CallArgument {
                continue;
            }
            if !matches!(
                emitter.rows[row_index].loans,
                TerminalSuspensionValueLoans::Unresolved
            ) {
                continue;
            }
            let (place, ty) = match (
                &emitter.rows[row_index].place,
                emitter.rows[row_index].value_type,
            ) {
                (
                    TerminalSuspensionPlace::Structural(arg),
                    TerminalSuspensionValueType::Structural(ty),
                ) if arg.path.is_empty() => (arg.place, ty),
                (
                    TerminalSuspensionPlace::Scalar(..) | TerminalSuspensionPlace::Structural(..),
                    TerminalSuspensionValueType::Scalar(..)
                    | TerminalSuspensionValueType::Structural(..),
                ) => continue,
            };
            if self.byte_literals.binary_search(&place).is_ok() {
                continue;
            }
            let mut links = Vec::new();
            emitter.collect_slot_loans_for_row(at, place, &[], ty, &mut links)?;
            if !links.is_empty() {
                sort_dedup_handles(&mut links);
                let span = emitter.loans.value_links.insert_many(links);
                emitter.rows[row_index].loans =
                    TerminalSuspensionValueLoans::Retained { links: span };
            }
        }

        // Step C: call arguments of the suspending call itself (both borrowed
        // arguments and owned aggregates carrying borrows).
        for row_index in 0..emitter.rows.len() {
            if emitter.rows[row_index].storage != TerminalSuspensionStorage::CallArgument {
                continue;
            }
            let (argument, ty) = match (
                &emitter.rows[row_index].place,
                emitter.rows[row_index].value_type,
            ) {
                (
                    TerminalSuspensionPlace::Structural(arg),
                    TerminalSuspensionValueType::Structural(ty),
                ) => (arg.clone(), ty),
                (
                    TerminalSuspensionPlace::Scalar(..) | TerminalSuspensionPlace::Structural(..),
                    TerminalSuspensionValueType::Scalar(..)
                    | TerminalSuspensionValueType::Structural(..),
                ) => continue,
            };
            let mut links = Vec::new();
            if argument.access != StructuralAccess::Owned
                && let Some(handle) = emitter.emit_call_argument_borrow(at, row_index, &argument)?
            {
                links.push(handle);
            }
            if contains_borrows(types, ty) {
                emitter.collect_call_argument_carried_loans(
                    at, row_index, &argument, ty, &mut links,
                )?;
            }
            if !links.is_empty() {
                sort_dedup_handles(&mut links);
                let span = emitter.loans.value_links.insert_many(links);
                emitter.rows[row_index].loans =
                    TerminalSuspensionValueLoans::Retained { links: span };
            }
        }

        Ok(emitter.loans)
    }
}

fn sort_dedup_handles(handles: &mut Vec<Handle<TerminalSuspensionLoan>>) {
    if handles.len() <= 1
        || handles
            .windows(2)
            .all(|pair| pair[0].arena_index() < pair[1].arena_index())
    {
        return;
    }
    if !handles.is_sorted_by_key(|handle| handle.arena_index()) {
        handles.sort_unstable_by_key(|handle| handle.arena_index());
    }
    handles.dedup();
}

struct LoanEmitter<'a, 'b> {
    graph: &'a LoanGraph,
    types: &'a StructuralTypeIndex<'a>,
    machine: &'a TerminalMachine,
    rows: &'b mut [TerminalSuspensionLiveValue], // Sorted by `(place, storage, value_type)`.
    loans: TerminalSuspensionLoans,
    emitted_births: Vec<Option<Option<Handle<TerminalSuspensionLoan>>>>, // Memoized per birth: `None` = unvisited, `Some(handle)` = emitted result.
    visiting: Vec<bool>, // Active DFS cycle guard so cyclic descriptor transfers terminate cleanly.
}

impl LoanEmitter<'_, '_> {
    /// Find the non-`CallArgument` row for whole root `root` in sorted `rows`.
    fn locate_root(&self, root: PlaceId) -> Option<usize> {
        let start = self.rows.partition_point(|row| match &row.place {
            TerminalSuspensionPlace::Scalar(_) => true,
            TerminalSuspensionPlace::Structural(arg) => arg.place < root,
        });
        self.rows[start..]
            .iter()
            .take_while(|row| {
                matches!(
                    &row.place,
                    TerminalSuspensionPlace::Structural(arg) if arg.place == root && arg.path.is_empty()
                )
            })
            .position(|row| row.storage != TerminalSuspensionStorage::CallArgument)
            .map(|offset| start + offset)
    }

    fn inherited_backing(
        &self,
        handle: Handle<TerminalSuspensionLoan>,
    ) -> TerminalSuspensionLoanBacking {
        match &self.loans.occurrences.get(handle).backing {
            TerminalSuspensionLoanBacking::RetainedOwner { live_value } => {
                TerminalSuspensionLoanBacking::RetainedOwner {
                    live_value: *live_value,
                }
            }
            TerminalSuspensionLoanBacking::IncomingReferent { argument } => {
                TerminalSuspensionLoanBacking::IncomingReferent {
                    argument: argument.clone(),
                }
            }
            TerminalSuspensionLoanBacking::CompletedOutput { loan } => {
                TerminalSuspensionLoanBacking::CompletedOutput { loan: *loan }
            }
            _ => TerminalSuspensionLoanBacking::Unresolved,
        }
    }

    fn common_backing(
        &self,
        handles: &[Handle<TerminalSuspensionLoan>],
    ) -> TerminalSuspensionLoanBacking {
        let Some((first, rest)) = handles.split_first() else {
            return TerminalSuspensionLoanBacking::Unresolved;
        };
        let candidate = self.inherited_backing(*first);
        if matches!(candidate, TerminalSuspensionLoanBacking::Unresolved) {
            return TerminalSuspensionLoanBacking::Unresolved;
        }
        if rest
            .iter()
            .all(|handle| self.inherited_backing(*handle) == candidate)
        {
            candidate
        } else {
            TerminalSuspensionLoanBacking::Unresolved
        }
    }

    fn emit_birth(
        &mut self,
        birth_index: usize,
    ) -> Result<Option<Handle<TerminalSuspensionLoan>>, &'static str> {
        if let Some(existing) = self.emitted_births[birth_index] {
            return Ok(existing);
        }
        if self.visiting[birth_index] {
            return Ok(None);
        }
        self.visiting[birth_index] = true;
        let result = self.emit_birth_uncached(birth_index);
        self.visiting[birth_index] = false;
        let handle = result?;
        self.emitted_births[birth_index] = Some(handle);
        Ok(handle)
    }

    fn emit_birth_uncached(
        &mut self,
        birth_index: usize,
    ) -> Result<Option<Handle<TerminalSuspensionLoan>>, &'static str> {
        match &self.graph.births[birth_index] {
            BirthKind::Incoming {
                param,
                leaf_path,
                access,
            } => {
                let Some(row_idx) = self.locate_root(*param) else {
                    return Ok(None);
                };
                if self.rows[row_idx].storage != TerminalSuspensionStorage::Parameter {
                    return Ok(None);
                }
                let path = self.loans.paths.insert_many(leaf_path.iter().cloned());
                let handle = self.loans.occurrences.insert(TerminalSuspensionLoan {
                    capture: TerminalSuspensionLoanCapture::RetainedValue {
                        live_value: row_idx as u32,
                        path,
                    },
                    backing: TerminalSuspensionLoanBacking::IncomingReferent {
                        argument: StructuralArgument {
                            place: *param,
                            path: leaf_path.clone().into(),
                            access: *access,
                        },
                    },
                    resource: TerminalSuspensionLoanResource::IncomingReference,
                    access: *access,
                    active_at_call: true,
                    ..Default::default()
                });
                Ok(Some(handle))
            }
            BirthKind::Formation {
                operation,
                at,
                carrier,
                source,
                formed_access,
            } => {
                let Some(origin) =
                    classify_argument(self.types, self.machine, &self.graph.byte_literals, source)
                else {
                    return Ok(None);
                };
                let source_path = self.loans.paths.insert_many(source.path.iter().cloned());
                match origin {
                    ArgumentOrigin::DirectOwner(owner) => {
                        let backing = self
                            .locate_root(owner)
                            .ok_or("a suspended reference lost its backing storage")?;
                        let handle = self.loans.occurrences.insert(TerminalSuspensionLoan {
                            capture: TerminalSuspensionLoanCapture::Reference {
                                formation: *operation,
                                carrier: *carrier,
                                source: source.place,
                                source_access: StructuralAccess::Owned,
                                source_path,
                            },
                            backing: TerminalSuspensionLoanBacking::RetainedOwner {
                                live_value: backing as u32,
                            },
                            resource: TerminalSuspensionLoanResource::DirectRoot,
                            access: *formed_access,
                            active_at_call: true,
                            ..Default::default()
                        });
                        Ok(Some(handle))
                    }
                    ArgumentOrigin::IncomingParam { place, access } => {
                        let parent_birth = self
                            .graph
                            .incoming_whole_birth(place)
                            .ok_or("a suspended reborrow lost its incoming referent")?;
                        let parent = self
                            .emit_birth(parent_birth)?
                            .ok_or("a suspended reborrow lost its incoming referent")?;
                        let backing = self.inherited_backing(parent);
                        let handle = self.loans.occurrences.insert(TerminalSuspensionLoan {
                            capture: TerminalSuspensionLoanCapture::Reference {
                                formation: *operation,
                                carrier: *carrier,
                                source: source.place,
                                source_access: access,
                                source_path,
                            },
                            backing,
                            resource: TerminalSuspensionLoanResource::Reborrow,
                            parent,
                            access: *formed_access,
                            active_at_call: true,
                            ..Default::default()
                        });
                        Ok(Some(handle))
                    }
                    ArgumentOrigin::Carrier {
                        parent_loc,
                        source_access,
                    } => {
                        let graph = self.graph;
                        let mut parents = Vec::new();
                        for parent_birth in
                            graph.surviving_births(*at, &parent_loc, Some(birth_index))
                        {
                            if let Some(handle) = self.emit_birth(parent_birth)? {
                                parents.push(handle);
                            }
                        }
                        sort_dedup_handles(&mut parents);
                        let (parent, backing) = match parents.as_slice() {
                            [] => return Ok(None),
                            [single] => (*single, self.inherited_backing(*single)),
                            many => {
                                let backing = self.common_backing(many);
                                let suppliers =
                                    self.loans.supplier_links.insert_many(many.iter().copied());
                                let join = self.loans.occurrences.insert(TerminalSuspensionLoan {
                                    capture: TerminalSuspensionLoanCapture::DescriptorTransfer,
                                    backing: backing.clone(),
                                    resource: TerminalSuspensionLoanResource::DescriptorTransfer,
                                    suppliers,
                                    access: source_access,
                                    active_at_call: true,
                                    ..Default::default()
                                });
                                (join, backing)
                            }
                        };
                        let handle = self.loans.occurrences.insert(TerminalSuspensionLoan {
                            capture: TerminalSuspensionLoanCapture::Reference {
                                formation: *operation,
                                carrier: *carrier,
                                source: source.place,
                                source_access,
                                source_path,
                            },
                            backing,
                            resource: TerminalSuspensionLoanResource::Reborrow,
                            parent,
                            access: *formed_access,
                            active_at_call: true,
                            ..Default::default()
                        });
                        Ok(Some(handle))
                    }
                }
            }
            BirthKind::EdgeBorrow { at, source, access } => {
                let Some(origin) =
                    classify_argument(self.types, self.machine, &self.graph.byte_literals, source)
                else {
                    return Ok(None);
                };
                match origin {
                    ArgumentOrigin::DirectOwner(owner) => {
                        let backing = self
                            .locate_root(owner)
                            .ok_or("a suspended edge borrow lost its backing storage")?;
                        let handle = self.loans.occurrences.insert(TerminalSuspensionLoan {
                            capture: TerminalSuspensionLoanCapture::Unresolved,
                            backing: TerminalSuspensionLoanBacking::RetainedOwner {
                                live_value: backing as u32,
                            },
                            resource: TerminalSuspensionLoanResource::DirectRoot,
                            access: *access,
                            active_at_call: true,
                            ..Default::default()
                        });
                        Ok(Some(handle))
                    }
                    ArgumentOrigin::IncomingParam { place, .. } => {
                        let parent_birth = self
                            .graph
                            .incoming_whole_birth(place)
                            .ok_or("a suspended edge reborrow lost its incoming referent")?;
                        let parent = self
                            .emit_birth(parent_birth)?
                            .ok_or("a suspended edge reborrow lost its incoming referent")?;
                        let backing = self.inherited_backing(parent);
                        let handle = self.loans.occurrences.insert(TerminalSuspensionLoan {
                            capture: TerminalSuspensionLoanCapture::Unresolved,
                            backing,
                            resource: TerminalSuspensionLoanResource::Reborrow,
                            parent,
                            access: *access,
                            active_at_call: true,
                            ..Default::default()
                        });
                        Ok(Some(handle))
                    }
                    ArgumentOrigin::Carrier { parent_loc, .. } => {
                        let graph = self.graph;
                        let mut suppliers = Vec::new();
                        for parent_birth in
                            graph.surviving_births(*at, &parent_loc, Some(birth_index))
                        {
                            if let Some(handle) = self.emit_birth(parent_birth)? {
                                suppliers.push(handle);
                            }
                        }
                        sort_dedup_handles(&mut suppliers);
                        if suppliers.is_empty() {
                            return Ok(None);
                        }
                        let backing = self.common_backing(&suppliers);
                        let supplier_span = self.loans.supplier_links.insert_many(suppliers);
                        let handle = self.loans.occurrences.insert(TerminalSuspensionLoan {
                            capture: TerminalSuspensionLoanCapture::DescriptorTransfer,
                            backing,
                            resource: TerminalSuspensionLoanResource::DescriptorTransfer,
                            suppliers: supplier_span,
                            access: *access,
                            active_at_call: true,
                            ..Default::default()
                        });
                        Ok(Some(handle))
                    }
                }
            }
            BirthKind::CallOutput {
                operation,
                at,
                result_place,
                leaf_path,
                leaf_access,
                inputs,
            } => {
                let mut input_handles = Vec::with_capacity(inputs.len());
                for input in inputs {
                    let arg = &input.argument;
                    let (backing, supplier_handles) = if arg.access != StructuralAccess::Owned {
                        match classify_argument(
                            self.types,
                            self.machine,
                            &self.graph.byte_literals,
                            arg,
                        ) {
                            Some(ArgumentOrigin::DirectOwner(owner)) => {
                                let backing = self
                                    .locate_root(owner)
                                    .map(|root_index| {
                                        TerminalSuspensionLoanBacking::RetainedOwner {
                                            live_value: root_index as u32,
                                        }
                                    })
                                    .unwrap_or(TerminalSuspensionLoanBacking::CapturedInput);
                                (backing, Vec::new())
                            }
                            Some(ArgumentOrigin::IncomingParam { place, .. }) => {
                                if let Some(parent_birth) = self.graph.incoming_whole_birth(place)
                                    && let Some(parent) = self.emit_birth(parent_birth)?
                                {
                                    (self.inherited_backing(parent), vec![parent])
                                } else {
                                    (TerminalSuspensionLoanBacking::CapturedInput, Vec::new())
                                }
                            }
                            Some(ArgumentOrigin::Carrier { parent_loc, .. }) => {
                                let graph = self.graph;
                                let mut suppliers = Vec::new();
                                for parent_birth in
                                    graph.surviving_births(*at, &parent_loc, Some(birth_index))
                                {
                                    if let Some(handle) = self.emit_birth(parent_birth)? {
                                        suppliers.push(handle);
                                    }
                                }
                                sort_dedup_handles(&mut suppliers);
                                let backing = match self.common_backing(&suppliers) {
                                    TerminalSuspensionLoanBacking::Unresolved => {
                                        TerminalSuspensionLoanBacking::CapturedInput
                                    }
                                    other => other,
                                };
                                (backing, suppliers)
                            }
                            None => (TerminalSuspensionLoanBacking::CapturedInput, Vec::new()),
                        }
                    } else {
                        let mut suppliers = Vec::new();
                        if let Some(root_ty) = self.machine.structural_place_type(arg.place)
                            && let Some(tip) =
                                crate::runtime_structural_path_tip(self.types, root_ty, &arg.path)
                            && contains_borrows(self.types, tip.id)
                        {
                            self.collect_slot_loans_for_row(
                                *at,
                                arg.place,
                                &arg.path,
                                tip.id,
                                &mut suppliers,
                            )?;
                        }
                        sort_dedup_handles(&mut suppliers);
                        let backing = match self.common_backing(&suppliers) {
                            TerminalSuspensionLoanBacking::Unresolved => {
                                TerminalSuspensionLoanBacking::CapturedInput
                            }
                            other => other,
                        };
                        (backing, suppliers)
                    };
                    let path_span = self
                        .loans
                        .paths
                        .insert_many(input.retained_path.iter().cloned());
                    let suppliers_span = if supplier_handles.is_empty() {
                        HandleSpan::empty()
                    } else {
                        self.loans.supplier_links.insert_many(supplier_handles)
                    };
                    let input_access = if input.upgraded_mutability {
                        StructuralAccess::MutableBorrow
                    } else if arg.access != StructuralAccess::Owned {
                        arg.access
                    } else {
                        *leaf_access
                    };
                    let input_handle = self.loans.occurrences.insert(TerminalSuspensionLoan {
                        capture: TerminalSuspensionLoanCapture::CallInput {
                            call: *operation,
                            argument: arg.clone(),
                            path: path_span,
                            stored: arg.access == StructuralAccess::Owned,
                        },
                        backing,
                        resource: TerminalSuspensionLoanResource::OutputInput,
                        parent: Handle::invalid(),
                        suppliers: suppliers_span,
                        inputs: HandleSpan::empty(),
                        access: input_access,
                        active_at_call: false,
                    });
                    input_handles.push(input_handle);
                }
                let inputs_span = self.loans.input_links.insert_many(input_handles);
                let output_handle = self.loans.occurrences.insert(TerminalSuspensionLoan {
                    capture: TerminalSuspensionLoanCapture::CompletedOutput {
                        call: *operation,
                        argument: StructuralArgument {
                            place: *result_place,
                            path: leaf_path.clone().into(),
                            access: *leaf_access,
                        },
                        path: HandleSpan::empty(),
                    },
                    backing: TerminalSuspensionLoanBacking::Unresolved,
                    resource: TerminalSuspensionLoanResource::CompletedOutput,
                    parent: Handle::invalid(),
                    suppliers: HandleSpan::empty(),
                    inputs: inputs_span,
                    access: *leaf_access,
                    active_at_call: true,
                });
                self.loans.occurrences.get_mut(output_handle).backing =
                    TerminalSuspensionLoanBacking::CompletedOutput {
                        loan: output_handle,
                    };
                Ok(Some(output_handle))
            }
        }
    }

    fn collect_slot_loans_for_row(
        &mut self,
        at: DescriptorPosition,
        place: PlaceId,
        prefix: &[StructuralPathSegment],
        tip_type: StructuralTypeId,
        out: &mut Vec<Handle<TerminalSuspensionLoan>>,
    ) -> Result<(), &'static str> {
        let Some(root_ty) = self.machine.structural_place_type(place) else {
            return Ok(());
        };
        let mut extra_whole = None;
        if prefix.is_empty()
            && let Some(param) = self.machine.structural_parameter(place)
            && param.access != StructuralAccess::Owned
            && self.machine.signature_structural_parameter(place).is_none()
        {
            extra_whole = Some(param.access);
        }
        let inventory =
            DescriptorSlotKind::BorrowedStorage.inventory_indexed(self.types, place, tip_type);
        if let Some(whole_access) = extra_whole {
            let graph = self.graph;
            let whole = DescriptorLocation::whole(place);
            let mut handles = Vec::new();
            for birth_index in graph.surviving_births(at, &whole, None) {
                if let Some(handle) = self.emit_birth(birth_index)? {
                    handles.push(handle);
                }
            }
            sort_dedup_handles(&mut handles);
            match handles.as_slice() {
                [] => {}
                [single] => out.push(*single),
                many => {
                    let backing = self.common_backing(many);
                    let suppliers = self.loans.supplier_links.insert_many(many.iter().copied());
                    let joined = self.loans.occurrences.insert(TerminalSuspensionLoan {
                        capture: TerminalSuspensionLoanCapture::DescriptorTransfer,
                        backing,
                        resource: TerminalSuspensionLoanResource::DescriptorTransfer,
                        suppliers,
                        access: whole_access,
                        active_at_call: true,
                        ..Default::default()
                    });
                    out.push(joined);
                }
            }
        }
        let Some(inventory) = inventory else {
            return Ok(());
        };
        if !inventory.unknown_contents.is_empty() {
            return Ok(());
        }
        let prefix_loc = if prefix.is_empty() {
            Some(DescriptorLocation::whole(place))
        } else {
            self.types.descriptor_location(place, root_ty, prefix, None)
        };
        let Some(mut full) = prefix_loc else {
            return Ok(());
        };
        let prefix_len = full.path.len();
        let graph = self.graph;
        for slot in inventory.slots {
            if extra_whole.is_some() && slot.path.is_empty() {
                continue;
            }
            full.path.truncate(prefix_len);
            full.path.extend_from_slice(&slot.path);
            let mut slot_handles = Vec::new();
            for birth_index in graph.surviving_births(at, &full, None) {
                if let Some(handle) = self.emit_birth(birth_index)? {
                    slot_handles.push(handle);
                }
            }
            sort_dedup_handles(&mut slot_handles);
            match slot_handles.as_slice() {
                [] => {}
                [single] => out.push(*single),
                many => {
                    let backing = self.common_backing(many);
                    let access = self
                        .types
                        .descriptor_path(tip_type, &slot.path)
                        .map(|path| slot_access(self.types, tip_type, &path))
                        .unwrap_or(StructuralAccess::SharedBorrow);
                    let suppliers = self.loans.supplier_links.insert_many(many.iter().copied());
                    let joined = self.loans.occurrences.insert(TerminalSuspensionLoan {
                        capture: TerminalSuspensionLoanCapture::DescriptorTransfer,
                        backing,
                        resource: TerminalSuspensionLoanResource::DescriptorTransfer,
                        suppliers,
                        access,
                        active_at_call: true,
                        ..Default::default()
                    });
                    out.push(joined);
                }
            }
        }
        Ok(())
    }

    fn emit_call_argument_borrow(
        &mut self,
        at: DescriptorPosition,
        row_index: usize,
        argument: &StructuralArgument,
    ) -> Result<Option<Handle<TerminalSuspensionLoan>>, &'static str> {
        let Some(origin) = classify_argument(
            self.types,
            self.machine,
            &self.graph.byte_literals,
            argument,
        ) else {
            return Ok(None);
        };
        let loan = match origin {
            ArgumentOrigin::DirectOwner(owner) => {
                let backing = self
                    .locate_root(owner)
                    .ok_or("a suspended call argument lost its backing storage")?;
                TerminalSuspensionLoan {
                    capture: TerminalSuspensionLoanCapture::RetainedValue {
                        live_value: row_index as u32,
                        path: HandleSpan::empty(),
                    },
                    backing: TerminalSuspensionLoanBacking::RetainedOwner {
                        live_value: backing as u32,
                    },
                    resource: TerminalSuspensionLoanResource::DirectRoot,
                    access: argument.access,
                    active_at_call: true,
                    ..Default::default()
                }
            }
            ArgumentOrigin::IncomingParam { place, .. } => {
                let parent_birth = self
                    .graph
                    .incoming_whole_birth(place)
                    .ok_or("a suspended call argument reborrow lost its incoming referent")?;
                let parent = self
                    .emit_birth(parent_birth)?
                    .ok_or("a suspended call argument reborrow lost its incoming referent")?;
                let backing = self.inherited_backing(parent);
                TerminalSuspensionLoan {
                    capture: TerminalSuspensionLoanCapture::RetainedValue {
                        live_value: row_index as u32,
                        path: HandleSpan::empty(),
                    },
                    backing,
                    resource: TerminalSuspensionLoanResource::Reborrow,
                    parent,
                    access: argument.access,
                    active_at_call: true,
                    ..Default::default()
                }
            }
            ArgumentOrigin::Carrier { parent_loc, .. } => {
                let graph = self.graph;
                let mut parents = Vec::new();
                for parent_birth in graph.surviving_births(at, &parent_loc, None) {
                    if let Some(handle) = self.emit_birth(parent_birth)? {
                        parents.push(handle);
                    }
                }
                sort_dedup_handles(&mut parents);
                match parents.as_slice() {
                    [] => return Ok(None),
                    [single] => {
                        let backing = self.inherited_backing(*single);
                        TerminalSuspensionLoan {
                            capture: TerminalSuspensionLoanCapture::RetainedValue {
                                live_value: row_index as u32,
                                path: HandleSpan::empty(),
                            },
                            backing,
                            resource: TerminalSuspensionLoanResource::Reborrow,
                            parent: *single,
                            access: argument.access,
                            active_at_call: true,
                            ..Default::default()
                        }
                    }
                    many => {
                        let backing = self.common_backing(many);
                        let suppliers = self.loans.supplier_links.insert_many(many.iter().copied());
                        TerminalSuspensionLoan {
                            capture: TerminalSuspensionLoanCapture::RetainedValue {
                                live_value: row_index as u32,
                                path: HandleSpan::empty(),
                            },
                            backing,
                            resource: TerminalSuspensionLoanResource::DescriptorTransfer,
                            suppliers,
                            access: argument.access,
                            active_at_call: true,
                            ..Default::default()
                        }
                    }
                }
            }
        };
        Ok(Some(self.loans.occurrences.insert(loan)))
    }

    fn collect_call_argument_carried_loans(
        &mut self,
        at: DescriptorPosition,
        row_index: usize,
        argument: &StructuralArgument,
        tip_type: StructuralTypeId,
        out: &mut Vec<Handle<TerminalSuspensionLoan>>,
    ) -> Result<(), &'static str> {
        let Some(root_ty) = self.machine.structural_place_type(argument.place) else {
            return Ok(());
        };
        let Some(inventory) = DescriptorSlotKind::BorrowedStorage.inventory_indexed(
            self.types,
            argument.place,
            tip_type,
        ) else {
            return Ok(());
        };
        if !inventory.unknown_contents.is_empty() {
            return Ok(());
        }
        let prefix_loc = if argument.path.is_empty() {
            Some(DescriptorLocation::whole(argument.place))
        } else {
            self.types
                .descriptor_location(argument.place, root_ty, &argument.path, None)
        };
        let Some(mut full) = prefix_loc else {
            return Ok(());
        };
        let prefix_len = full.path.len();
        let graph = self.graph;
        for slot in inventory.slots {
            // For a borrowed call argument whose top-level slot is already
            // recorded by `emit_call_argument_borrow`, skip the empty slot.
            if slot.path.is_empty() && argument.access != StructuralAccess::Owned {
                continue;
            }
            full.path.truncate(prefix_len);
            full.path.extend_from_slice(&slot.path);
            let mut suppliers = Vec::new();
            for birth_index in graph.surviving_births(at, &full, None) {
                if let Some(handle) = self.emit_birth(birth_index)? {
                    suppliers.push(handle);
                }
            }
            sort_dedup_handles(&mut suppliers);
            if suppliers.is_empty() {
                continue;
            }
            let Some(rel_path) = self.types.descriptor_path(tip_type, &slot.path) else {
                continue;
            };
            let access = slot_access(self.types, tip_type, &rel_path);
            let path_span = self.loans.paths.insert_many(rel_path);
            let backing = self.common_backing(&suppliers);
            let supplier_span = self.loans.supplier_links.insert_many(suppliers);
            let handle = self.loans.occurrences.insert(TerminalSuspensionLoan {
                capture: TerminalSuspensionLoanCapture::RetainedValue {
                    live_value: row_index as u32,
                    path: path_span,
                },
                backing,
                resource: TerminalSuspensionLoanResource::DescriptorTransfer,
                suppliers: supplier_span,
                access,
                active_at_call: true,
                ..Default::default()
            });
            out.push(handle);
        }
        Ok(())
    }
}
