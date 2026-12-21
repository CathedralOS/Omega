// Tracks per-resident field vacancies and executes structural read/write/take/swap
// operations against a live resident's provider bytes.

use super::backing::ProviderBytes;
use super::value_image;
use super::{
    ProviderStorageBinding, ProviderStorageSlot, ResidentStorageSlot, RuntimeProviderStorage,
};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::engine::custody::project_structural_value;
use crate::engine::execution::TerminalExecution;
use crate::storage::record::owned_value::FlatSegmentSpans;
use crate::storage_access::AccessAuthorization;
use access_vocabulary::{AccessOperation, BorrowPolarity, ObservationModel};
use terminal_psi::{
    Operation, StructuralAccess, StructuralPathSegment, StructuralTypeShape,
    TerminalAccessFieldPlan, TerminalAccessViewPlan, TerminalAccessorKind,
};

// Planned transition for a resident's `vacant_fields` list; prepared before
// touching provider bytes and committed only after custody transfer succeeds.
pub(super) enum OccupancyChange {
    Preserve, // Read, swap, or overwrite of an already-occupied field leaves vacancies unchanged.
    Take,     // Records the taken field path as vacant until an exact-path write refills it.
    Refill(usize), // Index into `cell.vacant_fields` to swap-remove on commit.
}

impl OccupancyChange {
    pub(super) fn prepare(
        vacancies: &FlatSegmentSpans,
        path: &[StructuralPathSegment],
        kind: TerminalAccessorKind,
    ) -> Result<Self, TerminalInterpretError> {
        let mut overlaps = vacancies
            .iter()
            .enumerate()
            .filter(|(_, vacant)| terminal_semantics::structural_paths_may_overlap(vacant, path));
        match (overlaps.next(), kind) {
            (None, TerminalAccessorKind::Take) => Ok(Self::Take),
            (None, _) => Ok(Self::Preserve),
            (Some((index, vacant)), TerminalAccessorKind::Write)
                if vacant == path && overlaps.next().is_none() =>
            {
                Ok(Self::Refill(index))
            }
            _ => Err(TerminalInterpretError::ContentTransformationMismatch(
                "resident field operation requires the exact occupied field or an exact refill",
            )),
        }
    }

    pub(super) fn commit(
        self,
        storage: &mut RuntimeProviderStorage,
        binding: ProviderStorageBinding,
        path: Vec<StructuralPathSegment>,
    ) -> Result<(), TerminalInterpretError> {
        if matches!(self, Self::Preserve) {
            return Ok(());
        }
        let ResidentStorageSlot::Live { cells, .. } = storage.residents.get_mut(binding.resident)
        else {
            return Err(malformed());
        };
        let commit_result = cells.single_mut_with(|cell| match self {
            Self::Preserve => Ok(()),
            Self::Take => {
                cell.vacant_fields.push(&path);
                Ok(())
            }
            Self::Refill(index) => {
                if cell.vacant_fields.get(index) != Some(path.as_slice()) {
                    return Err(malformed());
                }
                cell.vacant_fields.swap_remove(index);
                Ok(())
            }
        });
        match commit_result {
            Some(result) => result,
            None => Err(malformed()),
        }
    }
}

impl RuntimeProviderStorage {
    pub(super) fn require_complete_resident(
        &self,
        binding: ProviderStorageBinding,
    ) -> Result<(), TerminalInterpretError> {
        if binding.resident != arena::Handle::default() {
            match self.residents.get(binding.resident) {
                ResidentStorageSlot::Live { cells, .. } => {
                    if cells.has_vacant_fields() {
                        return Err(TerminalInterpretError::ContentTransformationMismatch(
                            "resident handback requires every taken field to be refilled",
                        ));
                    }
                }
                ResidentStorageSlot::PlainElements { .. } => {}
                ResidentStorageSlot::Empty => return Err(malformed()),
            }
        }
        Ok(())
    }
}

struct ResidentFieldWindow {
    bytes: std::ops::Range<usize>, // Absolute byte slice inside the provider allocation's backing buffer.
    path: Vec<StructuralPathSegment>, // Path from the resident root, starting with the top-level schema field.
    value: TerminalStructuralValue,
    target: Option<terminal_psi::TargetLayoutInput>,
    change: OccupancyChange,
}

impl TerminalExecution<'_> {
    fn resident_field_window(
        &self,
        binding: ProviderStorageBinding,
        plan: &TerminalAccessViewPlan,
        field: &TerminalAccessFieldPlan,
        projection: &[StructuralPathSegment],
        kind: TerminalAccessorKind,
        source_access: StructuralAccess,
    ) -> Result<ResidentFieldWindow, TerminalInterpretError> {
        let (initialized, custody, supplied) = self.live_resident_custody(binding.resident)?;
        let target = initialized.target.clone();
        if !terminal_semantics::access_view_matches_lifecycle(plan, initialized)
            || custody.value.structural_type != plan.schema
            || !self.provider_storage.binding_is_live(binding)
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "resident field lost its original initialization",
            ));
        }
        let access = plan.placement.access();
        let key = access
            .plan()
            .entries()
            .get(field.access_slot as usize)
            .ok_or(malformed())?
            .key();
        let region = access.field_region(key).ok_or(malformed())?;
        if region.observation() != ObservationModel::Stable
            || !supplied.placement().field_regions().contains(region)
        {
            return Err(malformed());
        }
        let StructuralTypeShape::Record { fields, .. } =
            &self.structural_declaration(plan.schema)?.shape
        else {
            return Err(malformed());
        };
        let member = fields
            .iter()
            .find(|f| f.identity == field.schema_field)
            .ok_or(malformed())?;
        if initialized.image_fields.get(field.access_slot as usize) != Some(&member.id) {
            return Err(malformed());
        }
        let field_type = member.field_type.as_structural().ok_or(malformed())?;
        let geometry = value_image::geometry::ImageGeometry::new(self, target.as_ref())?;
        let selected = geometry.region(field_type, projection).ok_or(malformed())?;
        let mut path = vec![StructuralPathSegment::Field(field.schema_field)];
        path.extend_from_slice(projection);
        let value = project_structural_value(&self.structural_types(), &custody.value, &path)?;
        let ty = value.structural_type;
        let size = geometry.layout(ty)?.0;
        let width = region.transfer_width_bits();
        let unit = u64::from(width / 8);
        let start_in_region = selected.byte_offset;
        let offset = region
            .byte_offset()
            .checked_add(start_in_region)
            .ok_or(malformed())?;
        let end = offset.checked_add(size).ok_or(malformed())?;
        if unit == 0
            || !width.is_multiple_of(8)
            || size == 0
            || !start_in_region.is_multiple_of(unit)
            || !size.is_multiple_of(unit)
            || selected.byte_length != size
            || selected.scalar.is_some()
            || geometry.layout(field_type)?.0 != region.byte_length()
            || start_in_region
                .checked_add(size)
                .is_none_or(|n| n > region.byte_length())
            || end > binding.length
            || end > supplied.byte_length()
        {
            return Err(malformed());
        }
        let event = match kind {
            TerminalAccessorKind::Read => AccessOperation::Read,
            TerminalAccessorKind::Write => AccessOperation::Write,
            TerminalAccessorKind::Take => AccessOperation::Take,
            TerminalAccessorKind::Swap => AccessOperation::Swap,
        };
        let borrow = match source_access {
            StructuralAccess::SharedBorrow => BorrowPolarity::Shared,
            StructuralAccess::MutableBorrow => BorrowPolarity::Exclusive,
            StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => return Err(malformed()),
        };
        // A region grants a uniform operation family and width; the entire
        // value must fit the region and the actual provider supply below.
        access
            .authorize_region_projection(
                key,
                offset,
                width,
                event.receiver_polarity(),
                borrow,
                event,
            )
            .map_err(|e| TerminalInterpretError::AccessReference(e.to_string()))?;
        let writes = matches!(
            kind,
            TerminalAccessorKind::Write | TerminalAccessorKind::Swap
        );
        let reads = kind != TerminalAccessorKind::Write;
        let (allocation, profile, _) = self.provider_storage.live_provider_allocation(&binding)?;
        let actual = super::restrict_allocation_profile_for_access(allocation, profile, &binding)?;
        access_admission::require_stable_region_supply(
            &actual,
            offset,
            size,
            reads,
            writes,
            plan.placement.reach(),
            "resident structural field",
        )
        .map_err(|e| TerminalInterpretError::AccessReference(e.to_string()))?;
        let absolute = binding.offset.checked_add(offset).ok_or(malformed())?;
        let window = usize::try_from(absolute).map_err(|_| malformed())?
            ..usize::try_from(absolute.checked_add(size).ok_or(malformed())?)
                .map_err(|_| malformed())?;
        let change = OccupancyChange::prepare(&custody.vacant_fields, &path, kind)?;
        Ok(ResidentFieldWindow {
            bytes: window,
            path,
            value,
            target,
            change,
        })
    }

    pub(crate) fn execute_resident_structure(
        &mut self,
        operation: &Operation,
        binding: ProviderStorageBinding,
        plan: &TerminalAccessViewPlan,
        field: &TerminalAccessFieldPlan,
        projection: &[StructuralPathSegment],
        kind: TerminalAccessorKind,
        source_access: StructuralAccess,
    ) -> Result<(), TerminalInterpretError> {
        let ResidentFieldWindow {
            bytes: window,
            path,
            value,
            target,
            change,
        } = self.resident_field_window(binding, plan, field, projection, kind, source_access)?;
        let ty = value.structural_type;
        let writes = matches!(
            kind,
            TerminalAccessorKind::Write | TerminalAccessorKind::Swap
        );
        let reads = kind != TerminalAccessorKind::Write;
        let incoming = match (
            writes,
            terminal_psi::call_structural_arguments(&operation.kind),
        ) {
            (true, [_, source]) => Some(value_image::prepare_structure(
                self,
                target.as_ref(),
                source,
                ty,
            )?),
            (false, [_]) => None,
            _ => return Err(malformed()),
        };
        if incoming
            .as_ref()
            .is_some_and(|bytes| bytes.bytes().len() != window.len())
        {
            return Err(malformed());
        }
        let (allocation, _, _) = self.provider_storage.live_provider_allocation(&binding)?;
        let host = match &allocation.bytes {
            ProviderBytes::Host(backing) => Some(backing.clone()),
            ProviderBytes::Owned(_) => None,
        };
        // Hold the host backing lock across both decode and write-back so a
        // swap sees a single atomic observation of the underlying host buffer.
        let mut locked = host
            .as_ref()
            .map(|backing| backing.lock())
            .transpose()
            .map_err(TerminalInterpretError::ResidentStorage)?;
        let bytes = match (&allocation.bytes, &locked) {
            (ProviderBytes::Owned(bytes), None) => bytes.as_slice(),
            (ProviderBytes::Host(_), Some(guard)) => &guard[..],
            _ => return Err(malformed()),
        }
        .get(window.clone())
        .ok_or(malformed())?;
        let decoded = if reads {
            let returned = TerminalStructuralValue {
                opaque_identity: self.local_structural_identities.allocate()?,
                path: vec![],
                ..value
            };
            let storage = value_image::decoding::restore_structure(
                self,
                target.as_ref(),
                ty,
                bytes,
                StructuralRuntimePlace::from(&returned),
            )?;
            Some((returned, storage))
        } else {
            None
        };
        self.transfer_resident_custody(operation, binding, &path, kind, ty, decoded)?;
        if let Some(incoming) = incoming {
            let dest: &mut [u8] = match locked.as_mut() {
                Some(guard) => &mut guard[..],
                None => {
                    let ProviderStorageSlot::Live { allocation, .. } = self
                        .provider_storage
                        .allocations
                        .get_mut(binding.allocation)
                    else {
                        return Err(malformed());
                    };
                    let ProviderBytes::Owned(bytes) = &mut allocation.bytes else {
                        return Err(malformed());
                    };
                    bytes
                }
            };
            let destination = dest.get_mut(window).ok_or(malformed())?;
            if destination.len() != incoming.bytes().len() {
                return Err(malformed());
            }
            destination.copy_from_slice(incoming.bytes());
        }
        change.commit(&mut self.provider_storage, binding, path)
    }
}

#[cfg(test)]
mod tests {
    use super::{FlatSegmentSpans, OccupancyChange};
    use terminal_psi::{StructuralPathSegment::FixedIndex, TerminalAccessorKind};

    #[test]
    fn runtime_reborrows_only_refill_the_exact_resident_hole() {
        let path = [FixedIndex(1)];
        let mut vacancies = FlatSegmentSpans::default();
        vacancies.push(&path);
        let descendant = [FixedIndex(1), FixedIndex(0)];
        let sibling = [FixedIndex(0)];
        for kind in [
            TerminalAccessorKind::Take,
            TerminalAccessorKind::Swap,
            TerminalAccessorKind::Read,
        ] {
            assert!(OccupancyChange::prepare(&vacancies, &path, kind).is_err());
        }
        assert!(OccupancyChange::prepare(&vacancies, &[], TerminalAccessorKind::Write).is_err());
        assert!(
            OccupancyChange::prepare(&vacancies, &descendant, TerminalAccessorKind::Write).is_err()
        );
        assert!(matches!(
            OccupancyChange::prepare(&vacancies, &path, TerminalAccessorKind::Write),
            Ok(OccupancyChange::Refill(0))
        ));
        assert!(matches!(
            OccupancyChange::prepare(&vacancies, &sibling, TerminalAccessorKind::Take),
            Ok(OccupancyChange::Take)
        ));
    }
}
