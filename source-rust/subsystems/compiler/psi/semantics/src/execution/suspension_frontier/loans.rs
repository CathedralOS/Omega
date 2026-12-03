//! Resolve live loans, reborrow lineages, aggregate-carried references,
//! completed call outputs, and backing storage across a suspension crossing.
//!
//! Every borrow live at a possibly suspending call — whether held in a local,
//! an incoming parameter, an aggregate field, a joined block parameter, a
//! returned call view, or a call argument of the suspending call itself —
//! traces back to its exact formation or incoming origin so the published
//! `TerminalSuspensionCallPlan` retains its backing storage, parent lineage,
//! and access mode through resumption (`wiki/spec/resources/suspension.md`,
//! `wiki/spec/terminal-psi/calls_and_outcomes.md#suspension`).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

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
    DescriptorFlowStep, DescriptorLifetime, DescriptorLocation, DescriptorPosition,
    FlowPredecessors, descriptor_entry_lifetime_indexed, descriptor_location,
    descriptor_location_lifetime_indexed, descriptor_path, descriptor_successor_lifetime_indexed,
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

struct Birth {
    kind: BirthKind,
    lifetime: DescriptorLifetime,
}

/// All descriptor loan births in one machine, built lazily once per
/// `MachineFrontiers`.
pub(super) struct LoanGraph {
    births: Vec<Birth>,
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
    module: &TerminalModule,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> StructuralAccess {
    let types = &module.types.structural_types;
    if let Some(tip) = crate::runtime_structural_path_tip(types.iter(), root_type, path)
        && let Some(access) = descriptor_shape_access(&tip.shape)
    {
        return access;
    }
    if let Some(field) = crate::runtime_structural_field(types.iter(), root_type, path)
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
    module: &TerminalModule,
    operation: &Operation,
    result_type: StructuralTypeId,
) -> Option<(StructuralArgument, StructuralAccess)> {
    let result_access = || {
        module
            .structural_type(result_type)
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
    module: &TerminalModule,
    machine: &TerminalMachine,
    byte_literals: &[PlaceId],
    source: &StructuralArgument,
) -> Option<ArgumentOrigin> {
    let types = &module.types.structural_types;
    let root_ty = machine.structural_place_type(source.place)?;

    // 1. Any explicit `Referent` segment crosses a reference descriptor slot.
    if let Some(last_ref) = source
        .path
        .iter()
        .rposition(|segment| matches!(segment, StructuralPathSegment::Referent))
    {
        let prefix = &source.path[..last_ref];
        let parent_loc = descriptor_location(types, source.place, root_ty, prefix, None)?;
        let source_access = slot_access(module, root_ty, prefix);
        return Some(ArgumentOrigin::Carrier {
            parent_loc,
            source_access,
        });
    }

    // 2. Crossing an element index on an `ElementView` or borrowed `ByteSequence`
    //    reborrows that view descriptor.
    for (idx, segment) in source.path.iter().enumerate() {
        if !matches!(
            segment,
            StructuralPathSegment::FixedIndex(_)
                | StructuralPathSegment::RuntimeIndex { .. }
                | StructuralPathSegment::FixedRange { .. }
                | StructuralPathSegment::AllElements
        ) {
            continue;
        }
        let prefix = &source.path[..idx];
        let Some(tip) = crate::runtime_structural_path_tip(types.iter(), root_ty, prefix) else {
            continue;
        };
        if tip.shape.is_view_descriptor() {
            let parent_loc = descriptor_location(types, source.place, root_ty, prefix, None)?;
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
    if let Some(tip) = crate::runtime_structural_path_tip(types.iter(), root_ty, &source.path)
        && let Some(source_access) = descriptor_shape_access(&tip.shape)
    {
        if source.path.is_empty() && byte_literals.binary_search(&source.place).is_ok() {
            return Some(ArgumentOrigin::DirectOwner(source.place));
        }
        let parent_loc = descriptor_location(types, source.place, root_ty, &source.path, None)?;
        return Some(ArgumentOrigin::Carrier {
            parent_loc,
            source_access,
        });
    }
    if let Some(field) = crate::runtime_structural_field(types.iter(), root_ty, &source.path)
        && let Some(
            ByteSequenceCarrier::BorrowedView { access }
            | ByteSequenceCarrier::BoundedView { access, .. },
        ) = field.field_type.byte_sequence_carrier()
    {
        let parent_loc = descriptor_location(types, source.place, root_ty, &source.path, None)?;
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

fn empty_lifetime() -> DescriptorLifetime {
    DescriptorLifetime::retained_live_only(BTreeSet::new())
}

impl LoanGraph {
    pub(super) fn build(
        module: &TerminalModule,
        machine: &TerminalMachine,
        rows: &DescriptorRowSource<'_, '_>,
    ) -> Self {
        let mut byte_literals = Vec::new();
        for block in &machine.blocks {
            for operation in &block.operations {
                if let OperationKind::EstablishByteSequenceLiteral { destination, .. } =
                    operation.kind
                {
                    byte_literals.push(destination);
                }
            }
        }
        byte_literals.sort_unstable();
        byte_literals.dedup();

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
        let flow: Option<Arc<BTreeMap<DescriptorPosition, DescriptorFlowStep>>> =
            if let Some(analysis) = analysis.as_mut() {
                analysis.flow_arc(machine.id).ok().or_else(|| {
                    graphs
                        .as_ref()
                        .and_then(|g| g.machine(machine.id))
                        .map(|graph| Arc::new(graph.flow.clone()))
                })
            } else {
                graphs
                    .as_ref()
                    .and_then(|g| g.machine(machine.id))
                    .map(|graph| Arc::new(graph.flow.clone()))
            };
        let preds = flow.as_deref().map(FlowPredecessors::new);
        let entry_at = (machine.entry, 0u32);
        let types = &module.types.structural_types;

        let mut births = Vec::new();
        let mut incoming_whole = Vec::new();

        // 1. Incoming signature parameters (whole borrowed params + borrowed
        //    leaf slots inside incoming structural parameters).
        for param in &machine.structural_parameters {
            if param.access != StructuralAccess::Owned {
                let whole = DescriptorLocation::whole(param.place);
                let lifetime = match (flow.as_deref(), preds.as_ref()) {
                    (Some(steps), Some(preds)) => {
                        descriptor_entry_lifetime_indexed(steps, preds, None, entry_at, &whole)
                    }
                    _ => empty_lifetime(),
                };
                let idx = births.len();
                births.push(Birth {
                    kind: BirthKind::Incoming {
                        param: param.place,
                        leaf_path: Vec::new(),
                        access: param.access,
                    },
                    lifetime,
                });
                incoming_whole.push((param.place, idx));
            }
            if contains_borrows(module, param.structural_type)
                && let Some(inventory) = match analyses {
                    Some(analyses) => DescriptorSlotKind::BorrowedStorage.inventory_indexed(
                        analyses.types(),
                        param.place,
                        param.structural_type,
                    ),
                    None => DescriptorSlotKind::BorrowedStorage.inventory(
                        types,
                        param.place,
                        param.structural_type,
                    ),
                }
            {
                for slot in inventory.slots {
                    if slot.path.is_empty() && param.access != StructuralAccess::Owned {
                        continue;
                    }
                    let Some(leaf_path) = descriptor_path(types, param.structural_type, &slot.path)
                    else {
                        continue;
                    };
                    let access = slot_access(module, param.structural_type, &leaf_path);
                    let lifetime = match (flow.as_deref(), preds.as_ref()) {
                        (Some(steps), Some(preds)) => {
                            descriptor_entry_lifetime_indexed(steps, preds, None, entry_at, &slot)
                        }
                        _ => empty_lifetime(),
                    };
                    births.push(Birth {
                        kind: BirthKind::Incoming {
                            param: param.place,
                            leaf_path,
                            access,
                        },
                        lifetime,
                    });
                }
            }
        }
        incoming_whole.sort_unstable_by_key(|(place, _)| *place);

        // 2. Reference / view formations and edge borrows first, then completed
        //    call outputs (so call outputs can see which derivations already
        //    transport an existing formation or incoming birth).
        if let (Some(steps), Some(preds)) = (flow.as_deref(), preds.as_ref()) {
            let mut candidate_calls = Vec::new();
            for block in &machine.blocks {
                for (index, operation) in block.operations.iter().enumerate() {
                    let at = (block.id, index as u32);
                    let Some(result) = operation.result.as_structural() else {
                        continue;
                    };
                    if let Some((source, formed_access)) =
                        formation_source_and_access(module, operation, result.structural_type)
                    {
                        let loc = DescriptorLocation::whole(result.place);
                        let lifetime =
                            descriptor_location_lifetime_indexed(steps, preds, None, at, &loc);
                        births.push(Birth {
                            kind: BirthKind::Formation {
                                operation: operation.id,
                                at,
                                carrier: result.place,
                                source,
                                formed_access,
                            },
                            lifetime,
                        });
                        continue;
                    }
                    let is_call = operation.declared_invocation().is_some()
                        || operation.kind.callable_invocation().is_some();
                    if is_call && contains_borrows(module, result.structural_type) {
                        candidate_calls.push((at, operation, result));
                    }
                }

                // 3. Edge-formed borrows into borrowed block parameters.
                let edge_at = (block.id, block.operations.len() as u32);
                for ((_, target_id), args) in block
                    .terminator
                    .successor_edges()
                    .into_iter()
                    .zip(block.terminator.successor_block_arguments())
                {
                    let Some(target_block) = machine.block(&target_id) else {
                        continue;
                    };
                    for (arg, param) in args.iter().zip(&target_block.structural_parameters) {
                        if param.access == StructuralAccess::Owned {
                            continue;
                        }
                        let loc = DescriptorLocation::whole(param.place);
                        if let Some(lifetime) = descriptor_successor_lifetime_indexed(
                            steps,
                            preds,
                            None,
                            edge_at,
                            (target_id, 0),
                            &loc,
                        ) {
                            births.push(Birth {
                                kind: BirthKind::EdgeBorrow {
                                    at: edge_at,
                                    source: arg.clone(),
                                    access: param.access,
                                },
                                lifetime,
                            });
                        }
                    }
                }
            }

            // 4. Completed call outputs whose retained result introduces a
            //    post-call loan (for example a checked helper returning a
            //    borrowed field or a boundary/provider view).
            let existing_birth_count = births.len();
            for (at, operation, result) in candidate_calls {
                let Some(inventory) = (match analyses {
                    Some(analyses) => DescriptorSlotKind::BorrowedStorage.inventory_indexed(
                        analyses.types(),
                        result.place,
                        result.structural_type,
                    ),
                    None => DescriptorSlotKind::BorrowedStorage.inventory(
                        types,
                        result.place,
                        result.structural_type,
                    ),
                }) else {
                    continue;
                };
                let call_args = terminal_psi::call_structural_arguments(&operation.kind);
                let retained = analysis.as_mut().and_then(|analysis| {
                    crate::reference_call_lifetimes_indexed(
                        module,
                        machine,
                        operation,
                        analysis,
                        crate::CallLifetimeIndex {
                            predecessors: preds,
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
                    let transported_from_existing = steps.get(&at).is_some_and(|step| {
                        step.derivations.iter().any(|(src, dst)| {
                            dst == &slot
                                && births[..existing_birth_count].iter().any(|birth| {
                                    birth
                                        .lifetime
                                        .surviving
                                        .get(&at)
                                        .is_some_and(|locs| locs.contains(src))
                                })
                        })
                    });
                    if transported_from_existing {
                        continue;
                    }
                    let Some(leaf_path) =
                        descriptor_path(types, result.structural_type, &slot.path)
                    else {
                        continue;
                    };
                    let leaf_access = slot_access(module, result.structural_type, &leaf_path);
                    let mut inputs = Vec::new();
                    if let Some(ref retained_list) = retained {
                        for item in retained_list {
                            if let Some(arg) = call_args.get(item.position) {
                                inputs.push(CompletedCallInput {
                                    argument: arg.clone(),
                                    retained_path: item.path.clone(),
                                    upgraded_mutability: item.upgraded_mutability,
                                });
                            }
                        }
                    } else {
                        for arg in call_args {
                            let arg_borrows = arg.access != StructuralAccess::Owned
                                || machine
                                    .structural_place_type(arg.place)
                                    .and_then(|ty| {
                                        crate::runtime_structural_path_tip(
                                            types.iter(),
                                            ty,
                                            &arg.path,
                                        )
                                    })
                                    .is_some_and(|ty| contains_borrows(module, ty.id));
                            if arg_borrows {
                                inputs.push(CompletedCallInput {
                                    argument: arg.clone(),
                                    retained_path: arg.path.clone(),
                                    upgraded_mutability: false,
                                });
                            }
                        }
                    }
                    if inputs.is_empty() {
                        continue;
                    }
                    let lifetime =
                        descriptor_location_lifetime_indexed(steps, preds, None, at, &slot);
                    births.push(Birth {
                        kind: BirthKind::CallOutput {
                            operation: operation.id,
                            at,
                            result_place: result.place,
                            leaf_path,
                            leaf_access,
                            inputs,
                        },
                        lifetime,
                    });
                }
            }
        }

        Self {
            births,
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

    fn surviving_births(
        &self,
        at: DescriptorPosition,
        loc: &DescriptorLocation,
        exclude: Option<usize>,
    ) -> Vec<usize> {
        let mut found = Vec::new();
        for (idx, birth) in self.births.iter().enumerate() {
            if exclude == Some(idx) {
                continue;
            }
            if birth
                .lifetime
                .surviving
                .get(&at)
                .is_some_and(|locs| locs.contains(loc))
            {
                found.push(idx);
            }
        }
        found
    }

    /// Phase 1: discover every backing root (`PlaceId`) needed to keep live
    /// loans and borrowed call arguments valid across `call` at `at`, and
    /// insert them into `live` before `live_values` is sorted.
    pub(super) fn retain_backing_roots(
        &self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        at: DescriptorPosition,
        call: &Operation,
        live: &mut BTreeSet<Name>,
    ) {
        let types = &module.types.structural_types;
        let mut visited_births = BTreeSet::new();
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
                module,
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
                    module,
                    machine,
                    at,
                    argument,
                    &mut visited_births,
                    &mut extra_roots,
                );
            }
            if let Some(root_ty) = machine.structural_place_type(argument.place)
                && let Some(tip) =
                    crate::runtime_structural_path_tip(types.iter(), root_ty, &argument.path)
                && contains_borrows(module, tip.id)
            {
                self.collect_place_backing(
                    module,
                    machine,
                    at,
                    argument.place,
                    &argument.path,
                    &mut visited_births,
                    &mut extra_roots,
                );
            }
        }

        extra_roots.sort_unstable();
        extra_roots.dedup();
        for root in extra_roots {
            live.insert(Name::Root(root));
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_place_backing(
        &self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        at: DescriptorPosition,
        place: PlaceId,
        prefix: &[StructuralPathSegment],
        visited_births: &mut BTreeSet<usize>,
        extra_roots: &mut Vec<PlaceId>,
    ) {
        let types = &module.types.structural_types;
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
            for birth_idx in self.surviving_births(at, &whole, None) {
                self.collect_birth_backing(module, machine, birth_idx, visited_births, extra_roots);
            }
        }
        let Some(tip) = crate::runtime_structural_path_tip(types.iter(), root_ty, prefix) else {
            return;
        };
        if !contains_borrows(module, tip.id) {
            return;
        }
        let Some(inventory) = DescriptorSlotKind::BorrowedStorage.inventory(types, place, tip.id)
        else {
            return;
        };
        let prefix_loc = if prefix.is_empty() {
            Some(DescriptorLocation::whole(place))
        } else {
            descriptor_location(types, place, root_ty, prefix, None)
        };
        let Some(prefix_loc) = prefix_loc else {
            return;
        };
        for slot in inventory.slots {
            let mut full = prefix_loc.clone();
            full.path.extend(slot.path);
            for birth_idx in self.surviving_births(at, &full, None) {
                self.collect_birth_backing(module, machine, birth_idx, visited_births, extra_roots);
            }
        }
    }

    fn collect_argument_backing(
        &self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        at: DescriptorPosition,
        source: &StructuralArgument,
        visited_births: &mut BTreeSet<usize>,
        extra_roots: &mut Vec<PlaceId>,
    ) {
        let Some(origin) = classify_argument(module, machine, &self.byte_literals, source) else {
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
                for parent_idx in self.surviving_births(at, &parent_loc, None) {
                    self.collect_birth_backing(
                        module,
                        machine,
                        parent_idx,
                        visited_births,
                        extra_roots,
                    );
                }
            }
        }
    }

    fn collect_birth_backing(
        &self,
        module: &TerminalModule,
        machine: &TerminalMachine,
        birth_idx: usize,
        visited_births: &mut BTreeSet<usize>,
        extra_roots: &mut Vec<PlaceId>,
    ) {
        if !visited_births.insert(birth_idx) {
            return;
        }
        match &self.births[birth_idx].kind {
            BirthKind::Incoming { param, .. } => {
                extra_roots.push(*param);
            }
            BirthKind::Formation { at, source, .. } | BirthKind::EdgeBorrow { at, source, .. } => {
                let Some(origin) = classify_argument(module, machine, &self.byte_literals, source)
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
                        for parent_idx in self.surviving_births(*at, &parent_loc, Some(birth_idx)) {
                            self.collect_birth_backing(
                                module,
                                machine,
                                parent_idx,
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
                            module,
                            machine,
                            *at,
                            arg,
                            visited_births,
                            extra_roots,
                        );
                    } else {
                        self.collect_place_backing(
                            module,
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
        module: &TerminalModule,
        machine: &TerminalMachine,
        at: DescriptorPosition,
        rows: &mut [TerminalSuspensionLiveValue],
    ) -> Result<TerminalSuspensionLoans, &'static str> {
        let mut emitter = LoanEmitter {
            graph: self,
            module,
            machine,
            rows,
            loans: TerminalSuspensionLoans::default(),
            emitted_births: BTreeMap::new(),
            visiting: BTreeSet::new(),
        };

        // Step A: incoming borrowed signature parameters (so child reborrows
        // see their `IncomingReference` handles in canonical order).
        for row_idx in 0..emitter.rows.len() {
            let (param_place, param_access, param_ty) = match (
                emitter.rows[row_idx].storage,
                &emitter.rows[row_idx].place,
                emitter.rows[row_idx].value_type,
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
                _ => continue,
            };
            let mut links = Vec::new();
            if let Some(birth_idx) = self.incoming_whole_birth(param_place)
                && let Some(handle) = emitter.emit_birth(birth_idx)?
            {
                links.push(handle);
            }
            if contains_borrows(module, param_ty) {
                emitter.collect_slot_loans_for_row(at, param_place, &[], param_ty, &mut links)?;
            }
            if !links.is_empty() {
                links.sort_unstable_by_key(|h| h.arena_index());
                links.dedup();
                let span = emitter.loans.value_links.insert_many(links);
                emitter.rows[row_idx].loans =
                    TerminalSuspensionValueLoans::Retained { links: span };
            } else if param_access != StructuralAccess::Owned && !contains_borrows(module, param_ty)
            {
                return Err("a suspended incoming borrow lost its parameter loan");
            }
        }

        // Step B: live locals and owned parameters carrying borrows.
        for row_idx in 0..emitter.rows.len() {
            if emitter.rows[row_idx].storage == TerminalSuspensionStorage::CallArgument {
                continue;
            }
            if !matches!(
                emitter.rows[row_idx].loans,
                TerminalSuspensionValueLoans::Unresolved
            ) {
                continue;
            }
            let (place, ty) = match (
                &emitter.rows[row_idx].place,
                emitter.rows[row_idx].value_type,
            ) {
                (
                    TerminalSuspensionPlace::Structural(arg),
                    TerminalSuspensionValueType::Structural(ty),
                ) if arg.path.is_empty() => (arg.place, ty),
                _ => continue,
            };
            if self.byte_literals.binary_search(&place).is_ok() {
                continue;
            }
            let mut links = Vec::new();
            emitter.collect_slot_loans_for_row(at, place, &[], ty, &mut links)?;
            if !links.is_empty() {
                links.sort_unstable_by_key(|h| h.arena_index());
                links.dedup();
                let span = emitter.loans.value_links.insert_many(links);
                emitter.rows[row_idx].loans =
                    TerminalSuspensionValueLoans::Retained { links: span };
            }
        }

        // Step C: call arguments of the suspending call itself (both borrowed
        // arguments and owned aggregates carrying borrows).
        for row_idx in 0..emitter.rows.len() {
            if emitter.rows[row_idx].storage != TerminalSuspensionStorage::CallArgument {
                continue;
            }
            let (argument, ty) = match (
                &emitter.rows[row_idx].place,
                emitter.rows[row_idx].value_type,
            ) {
                (
                    TerminalSuspensionPlace::Structural(arg),
                    TerminalSuspensionValueType::Structural(ty),
                ) => (arg.clone(), ty),
                _ => continue,
            };
            let mut links = Vec::new();
            if argument.access != StructuralAccess::Owned
                && let Some(handle) = emitter.emit_call_argument_borrow(at, row_idx, &argument)?
            {
                links.push(handle);
            }
            if contains_borrows(module, ty) {
                emitter
                    .collect_call_argument_carried_loans(at, row_idx, &argument, ty, &mut links)?;
            }
            if !links.is_empty() {
                links.sort_unstable_by_key(|h| h.arena_index());
                links.dedup();
                let span = emitter.loans.value_links.insert_many(links);
                emitter.rows[row_idx].loans =
                    TerminalSuspensionValueLoans::Retained { links: span };
            }
        }

        Ok(emitter.loans)
    }
}

struct LoanEmitter<'a, 'b> {
    graph: &'a LoanGraph,
    module: &'a TerminalModule,
    machine: &'a TerminalMachine,
    rows: &'b mut [TerminalSuspensionLiveValue],
    loans: TerminalSuspensionLoans,
    emitted_births: BTreeMap<usize, Option<Handle<TerminalSuspensionLoan>>>,
    visiting: BTreeSet<usize>,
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
        birth_idx: usize,
    ) -> Result<Option<Handle<TerminalSuspensionLoan>>, &'static str> {
        if let Some(&cached) = self.emitted_births.get(&birth_idx) {
            return Ok(cached);
        }
        if !self.visiting.insert(birth_idx) {
            return Ok(None);
        }
        let result = self.emit_birth_uncached(birth_idx);
        self.visiting.remove(&birth_idx);
        let handle = result?;
        self.emitted_births.insert(birth_idx, handle);
        Ok(handle)
    }

    fn emit_birth_uncached(
        &mut self,
        birth_idx: usize,
    ) -> Result<Option<Handle<TerminalSuspensionLoan>>, &'static str> {
        match &self.graph.births[birth_idx].kind {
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
                            path: leaf_path.clone(),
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
                    classify_argument(self.module, self.machine, &self.graph.byte_literals, source)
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
                        let parent_births =
                            self.graph
                                .surviving_births(*at, &parent_loc, Some(birth_idx));
                        let mut parents = Vec::new();
                        for parent_birth in parent_births {
                            if let Some(handle) = self.emit_birth(parent_birth)? {
                                parents.push(handle);
                            }
                        }
                        parents.sort_unstable_by_key(|h| h.arena_index());
                        parents.dedup();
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
                    classify_argument(self.module, self.machine, &self.graph.byte_literals, source)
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
                        let parent_births =
                            self.graph
                                .surviving_births(*at, &parent_loc, Some(birth_idx));
                        let mut suppliers = Vec::new();
                        for parent_birth in parent_births {
                            if let Some(handle) = self.emit_birth(parent_birth)? {
                                suppliers.push(handle);
                            }
                        }
                        suppliers.sort_unstable_by_key(|h| h.arena_index());
                        suppliers.dedup();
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
                            self.module,
                            self.machine,
                            &self.graph.byte_literals,
                            arg,
                        ) {
                            Some(ArgumentOrigin::DirectOwner(owner)) => {
                                let backing = self
                                    .locate_root(owner)
                                    .map(|idx| TerminalSuspensionLoanBacking::RetainedOwner {
                                        live_value: idx as u32,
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
                                let mut suppliers = Vec::new();
                                for parent_birth in
                                    self.graph
                                        .surviving_births(*at, &parent_loc, Some(birth_idx))
                                {
                                    if let Some(handle) = self.emit_birth(parent_birth)? {
                                        suppliers.push(handle);
                                    }
                                }
                                suppliers.sort_unstable_by_key(|h| h.arena_index());
                                suppliers.dedup();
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
                            && let Some(tip) = crate::runtime_structural_path_tip(
                                self.module.types.structural_types.iter(),
                                root_ty,
                                &arg.path,
                            )
                            && contains_borrows(self.module, tip.id)
                        {
                            self.collect_slot_loans_for_row(
                                *at,
                                arg.place,
                                &arg.path,
                                tip.id,
                                &mut suppliers,
                            )?;
                        }
                        suppliers.sort_unstable_by_key(|h| h.arena_index());
                        suppliers.dedup();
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
                            path: leaf_path.clone(),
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
        let types = &self.module.types.structural_types;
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
        let inventory = DescriptorSlotKind::BorrowedStorage.inventory(types, place, tip_type);
        if let Some(whole_access) = extra_whole {
            let whole = DescriptorLocation::whole(place);
            let births = self.graph.surviving_births(at, &whole, None);
            let mut handles = Vec::new();
            for birth_idx in births {
                if let Some(handle) = self.emit_birth(birth_idx)? {
                    handles.push(handle);
                }
            }
            handles.sort_unstable_by_key(|h| h.arena_index());
            handles.dedup();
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
            descriptor_location(types, place, root_ty, prefix, None)
        };
        let Some(prefix_loc) = prefix_loc else {
            return Ok(());
        };
        for slot in inventory.slots {
            if extra_whole.is_some() && slot.path.is_empty() {
                continue;
            }
            let mut full = prefix_loc.clone();
            full.path.extend(slot.path.iter().copied());
            let births = self.graph.surviving_births(at, &full, None);
            let mut slot_handles = Vec::new();
            for birth_idx in births {
                if let Some(handle) = self.emit_birth(birth_idx)? {
                    slot_handles.push(handle);
                }
            }
            slot_handles.sort_unstable_by_key(|h| h.arena_index());
            slot_handles.dedup();
            match slot_handles.as_slice() {
                [] => {}
                [single] => out.push(*single),
                many => {
                    let backing = self.common_backing(many);
                    let access = descriptor_path(types, tip_type, &slot.path)
                        .map(|path| slot_access(self.module, tip_type, &path))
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
        row_idx: usize,
        argument: &StructuralArgument,
    ) -> Result<Option<Handle<TerminalSuspensionLoan>>, &'static str> {
        let Some(origin) = classify_argument(
            self.module,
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
                        live_value: row_idx as u32,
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
                        live_value: row_idx as u32,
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
                let mut parents = Vec::new();
                for parent_birth in self.graph.surviving_births(at, &parent_loc, None) {
                    if let Some(handle) = self.emit_birth(parent_birth)? {
                        parents.push(handle);
                    }
                }
                parents.sort_unstable_by_key(|h| h.arena_index());
                parents.dedup();
                match parents.as_slice() {
                    [] => return Ok(None),
                    [single] => {
                        let backing = self.inherited_backing(*single);
                        TerminalSuspensionLoan {
                            capture: TerminalSuspensionLoanCapture::RetainedValue {
                                live_value: row_idx as u32,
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
                                live_value: row_idx as u32,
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
        row_idx: usize,
        argument: &StructuralArgument,
        tip_type: StructuralTypeId,
        out: &mut Vec<Handle<TerminalSuspensionLoan>>,
    ) -> Result<(), &'static str> {
        let types = &self.module.types.structural_types;
        let Some(root_ty) = self.machine.structural_place_type(argument.place) else {
            return Ok(());
        };
        let Some(inventory) =
            DescriptorSlotKind::BorrowedStorage.inventory(types, argument.place, tip_type)
        else {
            return Ok(());
        };
        if !inventory.unknown_contents.is_empty() {
            return Ok(());
        }
        let prefix_loc = if argument.path.is_empty() {
            Some(DescriptorLocation::whole(argument.place))
        } else {
            descriptor_location(types, argument.place, root_ty, &argument.path, None)
        };
        let Some(prefix_loc) = prefix_loc else {
            return Ok(());
        };
        for slot in inventory.slots {
            // For a borrowed call argument whose top-level slot is already
            // recorded by `emit_call_argument_borrow`, skip the empty slot.
            if slot.path.is_empty() && argument.access != StructuralAccess::Owned {
                continue;
            }
            let mut full = prefix_loc.clone();
            full.path.extend(slot.path.iter().copied());
            let mut suppliers = Vec::new();
            for birth_idx in self.graph.surviving_births(at, &full, None) {
                if let Some(handle) = self.emit_birth(birth_idx)? {
                    suppliers.push(handle);
                }
            }
            suppliers.sort_unstable_by_key(|h| h.arena_index());
            suppliers.dedup();
            if suppliers.is_empty() {
                continue;
            }
            let Some(rel_path) = descriptor_path(types, tip_type, &slot.path) else {
                continue;
            };
            let access = slot_access(self.module, tip_type, &rel_path);
            let path_span = self.loans.paths.insert_many(rel_path);
            let backing = self.common_backing(&suppliers);
            let supplier_span = self.loans.supplier_links.insert_many(suppliers);
            let handle = self.loans.occurrences.insert(TerminalSuspensionLoan {
                capture: TerminalSuspensionLoanCapture::RetainedValue {
                    live_value: row_idx as u32,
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
