// Derives and appends view-payload write entries to the storage log, propagating escaping aliases over the descriptor flow graph.

use super::super::{Backing, Lineage, Logged, Shape, Storage, Stored};
use super::view_payloads::PayloadBacking;
use terminal_check_tables::{Checked, Construct, MachineTables};
use terminal_psi::{ByteSequenceCarrier, StructuralAccess, StructuralTypeShape};
use terminal_semantics::descriptor_lifetimes::DescriptorSteps;
use terminal_semantics::descriptor_lifetimes::{
    DescriptorLocation, DescriptorPathSegment, DescriptorPosition,
};
use terminal_semantics::descriptor_results::{
    DescriptorCallOrigin, DescriptorSlotKind, DescriptorSourceOrigin, UnknownDescriptorContents,
};

#[derive(Default)]
struct PayloadInventory {
    descriptors: Vec<Lineage>,
    unknown_contents: Vec<PendingPayloadWrite>,
}

/// Keep the exact unenumerated slot separate from its containing storage.
/// It names pending contents, not an address or permission to that contents.
struct PendingPayloadWrite {
    carrier: Lineage,
    contents: UnknownDescriptorContents,
}

struct PayloadWrite {
    at: DescriptorPosition, // Operation position immediately before this write takes effect.
    operation: semantic_vocabulary::OperationId,
    may_upgrade: bool, // True when the callee can upgrade a shared view to mutable.
    carried_view_referents: bool, // True when an element view's elements themselves carry writable referents.
    inventory: PayloadInventory,
}

impl<'a> Storage<'a> {
    pub(in crate::storage::places) fn record_view_writes(
        &mut self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        tables: &MachineTables,
    ) -> Checked<()> {
        let mut pending = Vec::new();
        let mut writes = Vec::new();
        for block in &self.lowered.blocks {
            for (position, operation) in block.operations.iter().enumerate() {
                let concerns = Construct::Operation(operation.id);
                let mut inventory = PayloadInventory::default();
                let mut may_upgrade = false;
                let mut is_call = false;
                if let Some(access) = self.indexed_view_access(operation)?
                    && let Some(value) = access.stored_value
                {
                    let is_wide_byte_write = matches!(
                        operation.kind,
                        terminal_psi::OperationKind::ByteSequenceWrite { obligation, .. }
                            if tables.obligations.get(obligation).is_some_and(|row| matches!(
                                row.kind,
                                terminal_check_tables::obligations::ObligationKind::OperationSafety { .. }
                            )) || !matches!(
                                tables.values.get(value).map(|row| row.scalar_type),
                                Some(semantic_vocabulary::ScalarType::Integer(integer))
                                    if integer.bits() == Some(8)
                            )
                    );
                    if !is_wide_byte_write
                        && let Some(cell) = self.captured_access_cell(
                            references,
                            tables,
                            &access,
                            (block.id, position),
                        )?
                    {
                        writes.push(Logged {
                            destination: access.selected,
                            backing: Backing::direct(cell),
                            block: block.id,
                            position: position + 1,
                            operation: operation.id,
                            stored: Stored::Value(value),
                        });
                        continue;
                    }
                    inventory = self.payload_descriptors(&access.descriptor, false, concerns)?;
                } else if crate::call_contracts::operation_inputs(operation).is_some() {
                    is_call = true;
                    (may_upgrade, _) = self.native_write_ceiling(operation, concerns)?;
                    // A checked upgrade can turn a shared window into a writable one.
                    // A write-only argument cannot recover the descriptors it
                    // holds, so the callee cannot reach their payloads.
                    for argument in
                        operation
                            .kind
                            .structural_arguments()
                            .iter()
                            .filter(|argument| {
                                (may_upgrade || argument.access != StructuralAccess::SharedBorrow)
                                    && argument.access != StructuralAccess::WriteOnlyBorrow
                            })
                    {
                        let actual = self.argument(argument, concerns)?;
                        let actual = self.payload_descriptors(&actual, may_upgrade, concerns)?;
                        inventory.descriptors.extend(actual.descriptors);
                        inventory.unknown_contents.extend(actual.unknown_contents);
                    }
                    if inventory.descriptors.is_empty() && inventory.unknown_contents.is_empty() {
                        continue;
                    }
                    if let Some(regions) =
                        terminal_semantics::borrowed_storage::call_write_regions_indexed(
                            self.module,
                            self.lowered,
                            operation,
                            self.type_index,
                        )
                        .map_err(|detail| self.foreign(concerns, &detail))?
                    {
                        if regions.is_empty() {
                            continue;
                        }
                        let affected = regions
                            .into_iter()
                            .map(|write| {
                                let region = write.region;
                                let root = region.root.ok_or_else(|| {
                                    self.foreign(
                                        concerns,
                                        "payload write frame lost its actual root",
                                    )
                                })?;
                                let target =
                                    self.stored_at(root, &region.written_storage_path(), concerns)?;
                                let (owner, ordinal) = region.projection.captured_at.unwrap_or((
                                    block.id,
                                    u32::try_from(position).map_err(|_| {
                                        self.foreign(
                                            concerns,
                                            "payload call position exceeds its block",
                                        )
                                    })?,
                                ));
                                self.backing(references, &target, owner, ordinal as usize, concerns)
                            })
                            .collect::<Checked<Vec<_>>>()?;
                        let mut descriptors = Vec::new();
                        let at = (
                            block.id,
                            u32::try_from(position).map_err(|_| {
                                self.foreign(concerns, "payload call exceeds its block")
                            })?,
                        );
                        for descriptor in inventory.descriptors {
                            let home = self.backing(
                                references,
                                &descriptor,
                                block.id,
                                position,
                                concerns,
                            )?;
                            if affected.iter().any(|region| {
                                crate::places::overlap(&self.field_overlaps, region, &home)
                            }) {
                                descriptors.push(descriptor);
                                continue;
                            }
                            let backing =
                                self.payload_backings(references, &descriptor, at, concerns)?;
                            if affected.iter().any(|region| {
                                backing.iter().any(|source| {
                                    crate::places::overlap(
                                        &self.field_overlaps,
                                        region,
                                        source.place(),
                                    )
                                })
                            }) {
                                descriptors.push(descriptor);
                            }
                        }
                        inventory.descriptors = descriptors;
                        let mut written = Vec::new();
                        for pending in inventory.unknown_contents {
                            let carrier = self.backing(
                                references,
                                &pending.carrier,
                                block.id,
                                position,
                                concerns,
                            )?;
                            if affected.iter().any(|region| {
                                crate::places::overlap(&self.field_overlaps, region, &carrier)
                            }) {
                                written.push(pending);
                            }
                        }
                        inventory.unknown_contents = written;
                        inventory.descriptors.retain(|descriptor| {
                            affected.iter().any(|region| {
                                crate::places::overlap(&self.field_overlaps, region, descriptor)
                            })
                        });
                    }
                } else {
                    continue;
                }
                if inventory.descriptors.is_empty() && inventory.unknown_contents.is_empty() {
                    continue;
                }
                let carried_view_referents = is_call
                    && inventory.descriptors.iter().try_fold(
                        false,
                        |found, descriptor| -> Checked<bool> {
                            if found {
                                return Ok(true);
                            }
                            self.element_view_carries_writable_referents(
                                descriptor,
                                may_upgrade,
                                concerns,
                            )
                        },
                    )?;
                let cut = u32::try_from(position)
                    .map_err(|_| self.foreign(concerns, "payload write cut exceeds u32"))?;
                pending.push(PayloadWrite {
                    at: (block.id, cut),
                    operation: operation.id,
                    may_upgrade,
                    carried_view_referents,
                    inventory,
                });
            }
        }
        let mut targets = pending
            .iter()
            .filter(|write| {
                !write.inventory.unknown_contents.is_empty() || write.carried_view_referents
            })
            .map(|write| write.at)
            .collect::<Vec<_>>();
        if targets.len() > 1 {
            if !targets.is_sorted() {
                targets.sort_unstable();
            }
            targets.dedup();
        }
        let possible = if targets.is_empty() {
            Vec::new()
        } else {
            self.escaping_payload_backings(references, tables, &targets)?
        };
        for write in pending {
            let concerns = Construct::Operation(write.operation);
            let (block, position) = write.at;
            let before = position as usize;
            let aliases: &[Lineage] =
                if write.inventory.unknown_contents.is_empty() && !write.carried_view_referents {
                    &[]
                } else {
                    possible
                        .binary_search_by_key(&write.at, |(at, _)| *at)
                        .ok()
                        .map(|entry_position| possible[entry_position].1.as_slice())
                        .ok_or_else(|| {
                            self.foreign(
                                concerns,
                                "pending payload effect has no prepared backing account",
                            )
                        })?
                };
            for pending in write.inventory.unknown_contents {
                let receiving =
                    self.backing(references, &pending.carrier, block, before, concerns)?;
                for lineage in aliases {
                    writes.push(Logged {
                        destination: pending.carrier.clone(),
                        backing: Backing::direct(lineage.clone()),
                        block,
                        position: before + 1,
                        operation: write.operation,
                        stored: Stored::UnknownPayloadWrite {
                            receiving: receiving.clone(),
                            contents: pending.contents.clone(),
                        },
                    });
                }
            }
            // A view whose elements hold views of their own, such as
            // `partitions` holding each partition's `records`, lends the
            // callee those inner views too: each joins this list once its
            // element's inline backing is known.
            let mut descriptors = write.inventory.descriptors;
            let mut followed = 0;
            while let Some(descriptor) = descriptors.get(followed).cloned() {
                followed += 1;
                let carries_referents = write.carried_view_referents
                    && self.element_view_carries_writable_referents(
                        &descriptor,
                        write.may_upgrade,
                        concerns,
                    )?;
                for backing in
                    self.payload_backings(references, &descriptor, (block, position), concerns)?
                {
                    let (place, stored, is_inline) = match backing {
                        PayloadBacking::Inline(place) => (place, Stored::Established, true),
                        PayloadBacking::IncomingView(place) => (place, Stored::ViewPayload, false),
                    };
                    if carries_referents {
                        let mut fallback_aliases = !is_inline;
                        if is_inline {
                            if let Shape::Typed(backing_type) = self.shape(&place, concerns)?
                                && let Some(carried) = self.carried_writable_referents(
                                    backing_type,
                                    StructuralAccess::MutableBorrow,
                                    write.may_upgrade,
                                )
                                && let Some(base) = place.descriptor_location()
                            {
                                let root_type = self.root_type(base.root, concerns)?;
                                for referent in carried.exact.iter() {
                                    let mut full = base.path.clone();
                                    full.extend_from_slice(referent);
                                    let Some(path) =
                                        self.type_index.descriptor_path(root_type, &full)
                                    else {
                                        fallback_aliases = true;
                                        continue;
                                    };
                                    let target = self.stored_at(base.root, &path, concerns)?;
                                    if let Some(resolved) = self.optional_backing(
                                        references, &target, block, before, concerns, true,
                                    )? {
                                        writes.push(Logged {
                                            destination: target,
                                            backing: resolved,
                                            block,
                                            position: before + 1,
                                            operation: write.operation,
                                            stored: Stored::Established,
                                        });
                                    }
                                }
                                for view in carried.element_views.iter() {
                                    let mut full = base.path.clone();
                                    full.extend_from_slice(view);
                                    let Some(path) =
                                        self.type_index.descriptor_path(root_type, &full)
                                    else {
                                        fallback_aliases = true;
                                        continue;
                                    };
                                    let inner = self.stored_at(base.root, &path, concerns)?;
                                    if !descriptors.contains(&inner) {
                                        descriptors.push(inner);
                                    }
                                }
                            } else {
                                fallback_aliases = true;
                            }
                        }
                        if fallback_aliases {
                            for lineage in aliases {
                                writes.push(Logged {
                                    destination: descriptor.clone(),
                                    backing: Backing::direct(lineage.clone()),
                                    block,
                                    position: before + 1,
                                    operation: write.operation,
                                    stored: Stored::ViewPayload,
                                });
                            }
                        }
                    }
                    writes.push(Logged {
                        destination: descriptor.clone(),
                        backing: Backing::direct(place),
                        block,
                        position: before + 1,
                        operation: write.operation,
                        stored,
                    });
                }
            }
        }
        if writes.is_empty() {
            return Ok(());
        }
        let log = &mut self.forming().log;
        log.extend(writes);
        // Reaching walks choose the latest write in reverse operation order.
        if log.len() > 1 && !log.is_sorted_by_key(|row| (row.block, row.position)) {
            log.sort_by_key(|row| (row.block, row.position));
        }
        Ok(())
    }

    fn escaping_payload_backings(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        tables: &MachineTables,
        targets: &[DescriptorPosition],
    ) -> Checked<Vec<(DescriptorPosition, Vec<Lineage>)>> {
        let concerns = Construct::Machine;
        let flow = references
            .flow_arc(self.machine)
            .map_err(|error| self.foreign(concerns, &error.in_module(self.module)))?;
        let flow_count = flow.len();
        let mut positions: Vec<DescriptorPosition> = Vec::with_capacity(flow_count);
        let mut steps = Vec::with_capacity(flow_count);
        for (&position, step) in flow.iter() {
            positions.push(position);
            steps.push(step);
        }
        let mut pred_counts = vec![0u32; flow_count];
        let mut raw_edges: Vec<(usize, usize)> = Vec::new();
        let mut succ_offsets: Vec<u32> = Vec::with_capacity(flow_count + 1);
        let mut succ_targets: Vec<usize> = Vec::new();
        let mut missing_target_predecessors: Vec<usize> = Vec::new();
        for (source_index, step) in steps.iter().enumerate() {
            succ_offsets.push(succ_targets.len() as u32);
            for edge in &step.successors {
                if let Ok(target_index) = positions.binary_search(&edge.target) {
                    pred_counts[target_index] += 1;
                    raw_edges.push((target_index, source_index));
                    succ_targets.push(target_index);
                } else if targets.binary_search(&edge.target).is_ok()
                    && missing_target_predecessors.last() != Some(&source_index)
                {
                    missing_target_predecessors.push(source_index);
                }
            }
        }
        succ_offsets.push(succ_targets.len() as u32);
        let mut pred_offsets = vec![0u32; flow_count + 1];
        for position_index in 0..flow_count {
            pred_offsets[position_index + 1] =
                pred_offsets[position_index] + pred_counts[position_index];
        }
        let mut pred_cursor = pred_offsets[..flow_count].to_vec();
        let mut pred_sources = vec![0usize; raw_edges.len()];
        for (target_index, source_index) in raw_edges {
            let write_slot = pred_cursor[target_index] as usize;
            pred_cursor[target_index] += 1;
            pred_sources[write_slot] = source_index;
        }
        let mut relevant = super::super::InlineBitset::new();
        let mut pending_indices: Vec<usize> =
            Vec::with_capacity(targets.len() + missing_target_predecessors.len());
        for &target in targets {
            if let Ok(target_index) = positions.binary_search(&target)
                && relevant.insert(target_index)
            {
                pending_indices.push(target_index);
            }
        }
        for &source_index in &missing_target_predecessors {
            if relevant.insert(source_index) {
                pending_indices.push(source_index);
            }
        }
        while let Some(position_index) = pending_indices.pop() {
            let start = pred_offsets[position_index] as usize;
            let end = pred_offsets[position_index + 1] as usize;
            for &pred_index in &pred_sources[start..end] {
                if relevant.insert(pred_index) {
                    pending_indices.push(pred_index);
                }
            }
        }
        let mut incoming = Vec::new();
        let entry = (self.graph.entry(), 0);
        for parameter in &self.lowered.structural_parameters {
            if parameter.access != StructuralAccess::Owned
                && !terminal_semantics::borrowed_view_payload_parameter(parameter, self.type_index)
            {
                incoming.push(self.stored_at(parameter.place, &[], concerns)?);
            }
            let inventory = DescriptorSlotKind::References
                .owned_inventory_indexed(
                    self.type_index,
                    parameter.place,
                    parameter.structural_type,
                )
                .ok_or_else(|| {
                    if self.type_index.find(parameter.structural_type).is_none() {
                        self.foreign(concerns, "parameter type is absent")
                    } else {
                        self.unsupported(
                            concerns,
                            "pending payload effect has no incoming reference inventory",
                        )
                    }
                })?;
            for mut slot in inventory.slots {
                let Some(ty) = self
                    .type_index
                    .descriptor_location_type(parameter.structural_type, &slot.path)
                else {
                    continue;
                };
                if !matches!(
                    self.declaration(ty, concerns)?.shape,
                    StructuralTypeShape::Reference { .. }
                ) {
                    continue;
                }
                slot.path.push(DescriptorPathSegment::Referent);
                let path = self
                    .type_index
                    .descriptor_path(parameter.structural_type, &slot.path)
                    .ok_or_else(|| {
                        self.foreign(
                            concerns,
                            "incoming reference lost its pending-effect backing",
                        )
                    })?;
                let raw = self.stored_at(slot.root, &path, concerns)?;
                let backing = self.backing(references, &raw, entry.0, 0, concerns)?;
                incoming.extend(backing.possible_regions().cloned());
            }
        }
        if incoming.len() > 1 {
            if !incoming.is_sorted() {
                incoming.sort();
            }
            incoming.dedup();
        }
        let invocations = std::cell::OnceCell::new();
        let mut raw_exposed: Vec<(Lineage, usize)> = Vec::new();
        for (position_index, &step) in steps.iter().enumerate() {
            if !step.may_escape || !relevant.contains(position_index) {
                continue;
            }
            let at = &positions[position_index];
            let mut backings = Vec::new();
            if let Some(operation) = self.block(at.0)?.operations.get(at.1 as usize) {
                let ordered_invocations = invocations.get_or_init(|| {
                    let mut rows = tables
                        .invocations
                        .iter()
                        .filter_map(|(id, row)| match row.site {
                            semantic_vocabulary::InvocationSite::Operation(operation) => {
                                Some((operation, id, row))
                            }
                            semantic_vocabulary::InvocationSite::ExternalCompletion(_)
                            | semantic_vocabulary::InvocationSite::InvokeNoNormal(_)
                            | semantic_vocabulary::InvocationSite::Cleanup { .. } => None,
                        })
                        .collect::<Vec<_>>();
                    if rows.len() > 1 && !rows.is_sorted_by_key(|(operation, _, _)| *operation) {
                        rows.sort_unstable_by_key(|(operation, _, _)| *operation);
                    }
                    rows
                });
                if let Ok(position) =
                    ordered_invocations.binary_search_by_key(&operation.id, |(id, _, _)| *id)
                {
                    let (_, id, row) = ordered_invocations[position];
                    let call = crate::call_contracts::invocation(
                        self.module,
                        self.lowered,
                        tables,
                        id,
                        row,
                    )?;
                    // Borrowing inline storage exposes its address. Passing an
                    // owned descriptor exposes its captured backing instead; it
                    // does not hand out the address of the descriptor's home.
                    for (actual, formal) in call
                        .inputs
                        .structural_arguments
                        .iter()
                        .zip(call.contract.structural_parameters)
                    {
                        let scoped_address = actual.path.is_empty()
                            && step
                                .invocation_addresses
                                .contains(&DescriptorLocation::whole(actual.place));
                        if !scoped_address
                            && formal.access != StructuralAccess::Owned
                            && matches!(
                                self.borrowed_resource(formal),
                                super::super::loans::BorrowedResource::Storage
                            )
                        {
                            let raw = self.argument(actual, concerns)?;
                            if self
                                .provider_referent(references, &raw, *at, concerns)?
                                .is_none()
                            {
                                backings.push(self.backing(
                                    references,
                                    &raw,
                                    at.0,
                                    at.1 as usize,
                                    concerns,
                                )?);
                            }
                        }
                    }
                }
            }
            for input in step.observed_inputs() {
                // A packet has no address. Its existing hidden loans remain
                // pending; it cannot expose arbitrary local storage by itself.
                if input.path.contains(&DescriptorPathSegment::UnknownContents) {
                    continue;
                }
                let root = self.root_type(input.root, concerns)?;
                let path = self
                    .type_index
                    .descriptor_path(root, &input.path)
                    .ok_or_else(|| {
                        self.foreign(concerns, "escaping input has no exact storage path")
                    })?;
                let raw = self.stored_at(input.root, &path, concerns)?;
                let is_pointer = match self.shape(&raw, concerns)? {
                    Shape::View => true,
                    Shape::Typed(ty) => {
                        DescriptorSlotKind::BorrowedStorage.is_slot_indexed(self.type_index, ty)
                    }
                    Shape::ArrayWindow { .. }
                    | Shape::Scalar(_)
                    | Shape::Atomic(_)
                    | Shape::Payload(_) => false,
                };
                // A fresh input borrow exposes its address only within this call.
                // References already stored inside its value retain their ordinary effects.
                let mut carriers = Vec::new();
                if is_pointer || !step.invocation_addresses.contains(input) {
                    carriers.push((input.clone(), is_pointer));
                }
                if let Some(ty) = self.type_index.descriptor_location_type(root, &input.path) {
                    let inventory = DescriptorSlotKind::BorrowedStorage
                        .owned_inventory_indexed(self.type_index, input.root, ty)
                        .ok_or_else(|| {
                            if self.type_index.find(ty).is_none() {
                                self.foreign(concerns, "escaping input type is absent")
                            } else {
                                self.unsupported(
                                    concerns,
                                    "escaping input has no retained borrowed-slot inventory",
                                )
                            }
                        })?;
                    for mut slot in inventory.slots {
                        let mut path = input.path.clone();
                        path.append(&mut slot.path);
                        slot.path = path;
                        carriers.push((slot, true));
                    }
                }
                if carriers.len() > 1 {
                    if !carriers.is_sorted() {
                        carriers.sort();
                    }
                    carriers.dedup();
                }
                // A pointer field exposes its captured backing just as a
                // pointer passed alone does. The record's inline home is
                // not a substitute for the loans its fields retain.
                for (carrier, is_pointer) in carriers {
                    let origins = references.symbolic_source_origins(self.machine, *at, &carrier);
                    if is_pointer && !origins.as_ref().is_some_and(|origins| !origins.is_empty()) {
                        return Err(crate::refusal(
                            terminal_check_tables::RefusalReason::Unestablished,
                            self.machine,
                            concerns,
                            "escaping pointer has no complete captured backing origins",
                        ));
                    }
                    for origin in origins.into_iter().flatten() {
                        if let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                            source,
                            projection,
                        }) = origin
                        {
                            let path = projection
                                .captured_storage_path()
                                .or_else(|| {
                                    projection.enclosing_storage().map(|region| region.path)
                                })
                                .unwrap_or_else(|| super::static_storage_prefix(&projection));
                            let raw = self.stored_at(source, &path, concerns)?;
                            backings.push(self.backing(
                                references,
                                &raw,
                                at.0,
                                at.1 as usize,
                                concerns,
                            )?);
                        }
                    }
                }
            }
            for backing in backings {
                // Exposure only adds conservative possible effects. It grants
                // no equality between independently selected references.
                for region in backing.possible_regions() {
                    raw_exposed.push((region.clone(), position_index));
                }
            }
        }
        // Repeated calls often expose the same backing. Propagate each exact
        // region once over the pre-indexed forward CSR, instead of rescanning
        // predecessors or binary-searching successor targets for every call.
        // An empty list separates known storage; the unknown packet's own
        // pending effects and loans remain in descriptor replay.
        let mut possible: Vec<(DescriptorPosition, Vec<Lineage>)> =
            targets.iter().map(|at| (*at, incoming.clone())).collect();
        if !raw_exposed.is_empty() {
            if raw_exposed.len() > 1 {
                raw_exposed.sort_unstable_by(|left, right| {
                    left.0.cmp(&right.0).then_with(|| left.1.cmp(&right.1))
                });
                raw_exposed.dedup();
            }
            let mut target_slot = vec![u32::MAX; flow_count];
            for (slot, &target) in targets.iter().enumerate() {
                if let Ok(position_index) = positions.binary_search(&target) {
                    target_slot[position_index] = slot as u32;
                }
            }
            let mut visited_stamp = vec![0u32; flow_count];
            let mut stamp = 0u32;
            let mut group_start = 0usize;
            while group_start < raw_exposed.len() {
                let backing = &raw_exposed[group_start].0;
                let mut group_end = group_start + 1;
                while group_end < raw_exposed.len() && raw_exposed[group_end].0 == *backing {
                    group_end += 1;
                }
                if stamp == u32::MAX {
                    visited_stamp.fill(0);
                    stamp = 1;
                } else {
                    stamp += 1;
                }
                pending_indices.clear();
                for &(_, seed_index) in &raw_exposed[group_start..group_end] {
                    pending_indices.push(seed_index);
                }
                while let Some(position_index) = pending_indices.pop() {
                    if !relevant.contains(position_index) || visited_stamp[position_index] == stamp
                    {
                        continue;
                    }
                    visited_stamp[position_index] = stamp;
                    let slot = target_slot[position_index];
                    if slot != u32::MAX {
                        possible[slot as usize].1.push(backing.clone());
                    }
                    if !missing_target_predecessors.is_empty()
                        && missing_target_predecessors
                            .binary_search(&position_index)
                            .is_ok()
                    {
                        return Err(self.foreign(
                            concerns,
                            "pending payload effect has an incomplete flow position",
                        ));
                    }
                    let succ_start = succ_offsets[position_index] as usize;
                    let succ_end = succ_offsets[position_index + 1] as usize;
                    for &next_index in &succ_targets[succ_start..succ_end] {
                        if relevant.contains(next_index) && visited_stamp[next_index] != stamp {
                            pending_indices.push(next_index);
                        }
                    }
                }
                group_start = group_end;
            }
        }
        for (_, backings) in &mut possible {
            if backings.len() > 1 {
                if !backings.is_sorted() {
                    backings.sort();
                }
                backings.dedup();
            }
        }
        Ok(possible)
    }

    fn element_view_carries_writable_referents(
        &self,
        descriptor: &Lineage,
        may_upgrade: bool,
        concerns: Construct,
    ) -> Checked<bool> {
        let Shape::Typed(row) = self.shape(descriptor, concerns)? else {
            return Ok(false);
        };
        let StructuralTypeShape::ElementView {
            element,
            access: Some(access),
        } = self.declaration(row, concerns)?.shape
        else {
            return Ok(false);
        };
        if !may_upgrade && access != StructuralAccess::MutableBorrow {
            return Ok(false);
        }
        Ok(!self
            .carried_writable_referents(element, StructuralAccess::MutableBorrow, may_upgrade)
            .is_some_and(|carried| carried.is_empty()))
    }

    fn payload_descriptors(
        &self,
        region: &Lineage,
        may_upgrade: bool,
        concerns: Construct,
    ) -> Checked<PayloadInventory> {
        let inventory = match self.shape(region, concerns)? {
            Shape::Typed(row) => DescriptorSlotKind::Views
                .inventory_indexed(self.type_index, region.root, row)
                .ok_or_else(|| {
                    if self.type_index.find(row).is_none() {
                        self.foreign(concerns, "payload write type is absent")
                    } else {
                        self.unsupported(
                            concerns,
                            "payload write has no complete descriptor inventory",
                        )
                    }
                })?,
            Shape::View => {
                return Ok(PayloadInventory {
                    descriptors: vec![region.clone()],
                    unknown_contents: Vec::new(),
                });
            }
            Shape::Scalar(_) | Shape::Atomic(_) | Shape::ArrayWindow { .. } | Shape::Payload(_) => {
                return Ok(PayloadInventory::default());
            }
        };
        if inventory.slots.is_empty() && inventory.unknown_contents.is_empty() {
            return Ok(PayloadInventory::default());
        }
        let prefixes = self
            .descriptor_locations(region, concerns)?
            .ok_or_else(|| {
                self.unsupported(concerns, "payload write has no captured descriptor path")
            })?;
        let root = self.root_type(region.root, concerns)?;
        let mut found = PayloadInventory::default();
        for prefix in prefixes {
            for contents in &inventory.unknown_contents {
                let mut contents = contents.clone();
                let mut path = prefix.path.clone();
                path.append(&mut contents.location.path);
                if !may_upgrade && self.beneath_shared_reference(root, &path) {
                    continue;
                }
                contents.location = DescriptorLocation {
                    root: region.root,
                    path,
                };
                let mut carrier = contents.location.clone();
                if carrier.path.last() == Some(&DescriptorPathSegment::UnknownContents) {
                    carrier.path.pop();
                }
                let path = self
                    .type_index
                    .descriptor_path(root, &carrier.path)
                    .ok_or_else(|| {
                        self.foreign(concerns, "unknown payload lost its exact containing path")
                    })?;
                found.unknown_contents.push(PendingPayloadWrite {
                    carrier: self.stored_at(region.root, &path, concerns)?,
                    contents,
                });
            }
            for slot in &inventory.slots {
                let mut path = prefix.path.clone();
                path.extend_from_slice(&slot.path);
                if !may_upgrade && self.beneath_shared_reference(root, &path) {
                    continue;
                }
                let path = self
                    .type_index
                    .descriptor_path(root, &path)
                    .ok_or_else(|| {
                        self.foreign(concerns, "payload descriptor lost its typed path")
                    })?;
                let descriptor = self.stored_at(region.root, &path, concerns)?;
                if matches!(
                    self.byte_shape(region.root, &path, concerns)?,
                    StructuralTypeShape::ByteSequence(
                        ByteSequenceCarrier::BorrowedView { access }
                            | ByteSequenceCarrier::BoundedView { access, .. }
                    ) | StructuralTypeShape::ElementView { access, .. }
                        if may_upgrade
                            || !access.is_some_and(|access| access != StructuralAccess::MutableBorrow)
                ) && !found.descriptors.contains(&descriptor)
                {
                    found.descriptors.push(descriptor);
                }
            }
        }
        Ok(found)
    }

    /// Whether `path` crosses the referent of a shared reference. A shared
    /// parent admits no mutable or write-only child (loans.md, "Reborrow
    /// lineage and access"), so without a checked mutability upgrade a callee
    /// cannot store through anything beneath it, even contents of a type
    /// parameter. A path whose reference type is not known keeps its write.
    fn beneath_shared_reference(
        &self,
        root: semantic_vocabulary::StructuralTypeId,
        path: &[DescriptorPathSegment],
    ) -> bool {
        path.iter().enumerate().any(|(index, segment)| {
            *segment == DescriptorPathSegment::Referent
                && self
                    .type_index
                    .descriptor_location_type(root, &path[..index])
                    .and_then(|ty| self.type_index.find(ty))
                    .is_some_and(|declaration| {
                        matches!(
                            declaration.shape,
                            StructuralTypeShape::Reference {
                                access: StructuralAccess::SharedBorrow,
                                ..
                            }
                        )
                    })
        })
    }
}
