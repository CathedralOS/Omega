// Recover a 64-byte lane constructor or one of its 32-byte projections.
// Selection emits the element reads first, then stores their values into a
// fresh aggregate. Require the complete ordered mapping, including the exact
// extent of the wide frame object. A pair of unrelated YMMs is not evidence.
use super::*;
use selected_instructions::scratch::StampMap;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Base {
    Slot(LocalStorageSlotId),
    Pointer(VirtualRegisterId),
}

#[derive(Clone, Copy)]
struct Lane {
    base: Base,
    offset: u32,
    bytes: usize,
    value: VirtualRegisterId,
}

pub(super) struct Copies {
    sizes: SlotMap<u32>,
    wide_inputs: VregSet,
    uses: StampMap<usize>,
    multiple: VregSet,
    protected: InstSet,
    widths: InstMap<(SelectedInstructionId, u32)>,
}

impl Copies {
    fn wide_parameters(
        function: &SelectedFunction,
    ) -> impl Iterator<Item = semantic_vocabulary::PlaceId> + '_ {
        function
            .structural
            .iter()
            .flat_map(|contract| &contract.parameters)
            .filter_map(|parameter| {
                (parameter.target.shape.byte_size == 64
                    && matches!(
                        parameter.semantic.access,
                        terminal_psi::StructuralAccess::SharedBorrow
                            | terminal_psi::StructuralAccess::MutableBorrow
                    ))
                .then_some(parameter.semantic.place)
            })
    }

    pub(super) fn has_wide_storage(function: &SelectedFunction) -> bool {
        function
            .local_storage_slots
            .iter()
            .any(|slot| slot.byte_size == 64)
            || Self::wide_parameters(function).next().is_some()
    }

    pub(super) fn new(function: &SelectedFunction) -> Self {
        let mut wide_inputs = VregSet::new();
        let parameters: Vec<_> = Self::wide_parameters(function).collect();
        if !parameters.is_empty() {
            for register in &function.virtual_registers {
                if let VirtualRegisterOrigin::StructuralParameter { place, .. }
                | VirtualRegisterOrigin::AbiTransport {
                    place,
                    byte_offset: 0,
                    ..
                } = register.origin
                    && parameters.contains(&place)
                {
                    wide_inputs.insert(register.id);
                }
            }
        }
        let mut protected = InstSet::new();
        for access in &function.memory_accesses {
            if external_coalescing::is_obligation_memory_role(&access.role) {
                protected.insert(access.instruction);
            }
        }
        Self {
            sizes: function
                .local_storage_slots
                .iter()
                .map(|slot| (slot.id, slot.byte_size))
                .collect(),
            uses: cleanup::collect_vreg_use_counts(function),
            wide_inputs,
            multiple: collect_multi_def_vregs(function),
            protected,
            widths: InstMap::new(),
        }
    }

    fn lane(&self, row: &SelectedInstruction, write: bool) -> Option<Lane> {
        if self.protected.contains(&row.id) || row.provenance.has_any_obligations() {
            return None;
        }
        let (base, writes, offset, bytes, value) =
            if let Some((FrameStorageSlotId::Local(slot), writes, offset, bytes)) =
                direct_frame_access(&row.kind)
            {
                // Frame forms read RSP and may clobber flags, just like the
                // replacement FrameAddress. A store also defines a scratch.
                if writes
                    && row
                        .vreg_defs()
                        .any(|scratch| self.uses.get(scratch.0).is_some())
                {
                    return None;
                }
                (
                    Base::Slot(slot),
                    writes,
                    offset,
                    bytes,
                    row.operands.first()?.virtual_register,
                )
            } else {
                let (writes, offset, bytes) = pointer_access(&row.kind)?;
                let pointer = row.operands.first()?.virtual_register;
                if self.multiple.contains(&pointer)
                    || row.operands.len() != 2
                    || !external_coalescing::is_unconstrained_coalesce_inst(row)
                {
                    return None;
                }
                (
                    Base::Pointer(pointer),
                    writes,
                    offset,
                    bytes,
                    row.operands[1].virtual_register,
                )
            };
        if write != writes || !matches!(bytes, 1 | 2) || self.multiple.contains(&value) {
            return None;
        }
        Some(Lane {
            base,
            offset,
            bytes,
            value,
        })
    }

    fn extent(&self, base: Base, pointers: &StampMap<PtrOrigin>) -> Option<u32> {
        let slot = match base {
            Base::Slot(slot) => slot,
            Base::Pointer(pointer) => {
                let Some(&PtrOrigin::Local { slot, offset: 0 }) = pointers.get(pointer.0) else {
                    if !pointers.contains_key(pointer.0) && self.wide_inputs.contains(&pointer) {
                        return Some(64);
                    }
                    return None;
                };
                slot
            }
        };
        self.sizes.get(&slot).copied()
    }

    fn recognize(
        &self,
        rows: &[SelectedInstruction],
        pointers: &StampMap<PtrOrigin>,
    ) -> Option<Transfer> {
        let first = self.lane(rows.first()?, false)?;
        if !matches!(first.offset, 0 | 32) {
            return None;
        }
        let count = 32 / first.bytes;
        let mut loads = [first; 64];
        let mut read = 0;
        let mut written = 0;
        let mut destination = None;
        for (position, row) in rows.iter().take(4 * count + 8).enumerate() {
            if matches!(row.kind, Kind::FrameAddress { .. })
                && !self.multiple.contains(&row.vreg_defs().next()?)
            {
                continue;
            }
            if written == 0
                && read < 2 * count
                && let Some(load) = self.lane(row, false)
            {
                if load.bytes != first.bytes || self.uses.get(load.value.0) != Some(&1) {
                    return None;
                }
                let start = (read / count) * count;
                if read != start && load.base != loads[start].base {
                    return None;
                }
                let offset = if read < count { first.offset } else { 0 };
                if load.offset != offset + ((read % count) * first.bytes) as u32 {
                    return None;
                }
                loads[read] = load;
                read += 1;
                continue;
            }
            let store = self.lane(row, true)?;
            if (read != count && read != 2 * count)
                || store.bytes != first.bytes
                || store.offset != (written * first.bytes) as u32
                || store.value != loads[written].value
                || store.base != *destination.get_or_insert(store.base)
            {
                return None;
            }
            written += 1;
            if written == read {
                let size = self.extent(store.base, pointers);
                let high = if read == count {
                    if self.extent(first.base, pointers) != Some(64)
                        || size.is_some_and(|bytes| bytes != 32)
                    {
                        return None;
                    }
                    None
                } else {
                    if first.offset != 0 || size != Some(64) {
                        return None;
                    }
                    Some(loads[count].base)
                };
                return Some(Transfer {
                    first,
                    high,
                    destination: store.base,
                    length: position + 1,
                });
            }
        }
        None
    }
}

struct Transfer {
    first: Lane,
    high: Option<Base>,
    destination: Base,
    length: usize,
}

impl Builder<'_> {
    fn address(&mut self, base: Base) -> Result<VirtualRegisterId, StructuralRewriteError> {
        match base {
            Base::Pointer(pointer) => Ok(pointer),
            Base::Slot(slot) => self.emit(
                Kind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                self.keys.frame_address,
                &[],
                64,
            ),
        }
    }

    fn load_half(&mut self, base: Base) -> Result<VirtualRegisterId, StructuralRewriteError> {
        let pointer = self.address(base)?;
        self.emit(
            Kind::PackedLoad256 { byte_offset: 0 },
            self.keys.packed_load_256,
            &[pointer],
            256,
        )
    }

    fn transfer(&mut self, transfer: &Transfer) -> Result<(), StructuralRewriteError> {
        let (value, kind, key) = if let Some(high) = transfer.high {
            let low = self.load_half(transfer.first.base)?;
            let high = self.load_half(high)?;
            let wide = self.join([low, high])?;
            (
                wide,
                Kind::PackedStore512 { byte_offset: 0 },
                self.keys.packed_store_512,
            )
        } else {
            let half = if transfer.first.offset == 0 {
                // A narrow load reads the low subregister directly.
                self.load_half(transfer.first.base)?
            } else {
                let pointer = self.address(transfer.first.base)?;
                let source = self.emit(
                    Kind::PackedLoad512 { byte_offset: 0 },
                    self.keys.packed_load_512,
                    &[pointer],
                    512,
                )?;
                self.emit(
                    Kind::PackedExtract256Of512Reg {
                        high: true,
                        linear_pack: false,
                    },
                    self.keys.packed_extract_256_of_512_reg,
                    &[source],
                    256,
                )?
            };
            (
                half,
                Kind::PackedStore256 { byte_offset: 0 },
                self.keys.packed_store_256,
            )
        };
        let pointer = self.address(transfer.destination)?;
        let constraint = constraint_row(
            self.environment,
            key.ok_or_else(StructuralRewriteError::custody)?,
        )?;
        self.prefix.push(instruction_from_row(
            SelectedInstructionId(*self.next),
            kind,
            &[pointer, value],
            Default::default(),
            constraint,
        )?);
        *self.next += 1;
        Ok(())
    }
}

impl Copies {
    pub(super) fn rewrite(
        &mut self,
        rows: &mut Vec<SelectedInstruction>,
        builder: &mut Builder<'_>,
    ) -> Result<bool, StructuralRewriteError> {
        let pointers =
            collect_block_local_ptrs(rows, |_| true, |register| self.multiple.contains(&register));
        let mut replacements = Vec::new();
        let mut start = 0;
        while start < rows.len() {
            let Some(transfer) = self.recognize(&rows[start..], &pointers) else {
                start += 1;
                continue;
            };
            let end = start + transfer.length;
            let count = 32 / transfer.first.bytes;
            builder.transfer(&transfer)?;
            // Frame addresses stay live for later users. Each widened memory
            // instruction inherits its first lane's access and inline path.
            let mut lanes = rows[start..end]
                .iter()
                .filter(|row| !matches!(row.kind, Kind::FrameAddress { .. }));
            for target in builder.prefix.iter_mut() {
                let Some((write, _, bytes)) = pointer_access(&target.kind) else {
                    continue;
                };
                let first = lanes.next().ok_or_else(StructuralRewriteError::custody)?;
                let length = if write {
                    bytes / transfer.first.bytes
                } else {
                    count
                };
                self.widths.insert(first.id, (target.id, bytes as u32));
                target.provenance = first.provenance.clone();
                let rest: Vec<_> = lanes
                    .by_ref()
                    .take(length - 1)
                    .map(|row| row.provenance.clone())
                    .collect();
                cleanup::merge_transfers(&mut target.provenance, rest);
            }
            replacements.push((start, end, std::mem::take(&mut builder.prefix)));
            start = end;
        }
        if replacements.is_empty() {
            return Ok(false);
        }
        let mut output = Vec::with_capacity(rows.len());
        let mut original = rows.drain(..);
        let mut copied = 0;
        for (start, end, replacement) in replacements {
            output.extend(original.by_ref().take(start - copied));
            output.extend(
                original
                    .by_ref()
                    .take(end - start)
                    .filter(|row| matches!(row.kind, Kind::FrameAddress { .. })),
            );
            output.extend(replacement);
            copied = end;
        }
        output.extend(original);
        *rows = output;
        Ok(true)
    }

    pub(super) fn remap_accesses(self, function: &mut SelectedFunction) {
        for access in &mut function.memory_accesses {
            if let Some(&(instruction, bytes)) = self.widths.get(&access.instruction) {
                access.instruction = instruction;
                if bytes == 64 && access.byte_offset == 32 {
                    access.byte_offset = 0;
                }
                access.byte_count = bytes;
            }
        }
    }
}
