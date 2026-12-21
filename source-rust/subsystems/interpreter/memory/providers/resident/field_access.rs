// Scalar field read/write/take/swap execution against live resident and borrowed provider backing.

use super::{ProviderStorageBinding, ProviderStorageSlot};
use crate::boundary::effects::results::TerminalEffectResult;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralRuntimePlace, TerminalScalarValue};
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use crate::storage_access::AccessAuthorization;
use access_admission::EffectiveSupplyKind;
use access_vocabulary::AccessOperation;
use access_vocabulary::BorrowPolarity;
use access_vocabulary::ObservationModel;
use layout_plans::{
    AggregateFieldSchema, LayoutPlacementReport, LayoutPlanReport, ScalarFieldValue,
};
use terminal_psi::{
    StructuralAccess, StructuralPathSegment, StructuralTypeShape, TerminalAccessFieldPlan,
    TerminalAccessViewPlan, TerminalAccessorKind,
};
use terminal_semantics::reference_storage_byte_width;

pub(crate) enum ProviderFieldContent<'view> {
    Resident, // Backed by a live initialized resident cell with vacancy and custody tracking.
    Borrowed(&'view access_admission::AccessResourceCompatibility), // Borrowed placement view; ownership-transferring take/swap is refused.
}

impl TerminalExecution<'_> {
    pub(crate) fn execute_provider_field(
        &mut self,
        binding: ProviderStorageBinding,
        content: ProviderFieldContent<'_>,
        plan: &TerminalAccessViewPlan,
        field: &TerminalAccessFieldPlan,
        projection: &[StructuralPathSegment],
        kind: TerminalAccessorKind,
        source_access: StructuralAccess,
        arguments: &[TerminalScalarValue],
    ) -> Result<TerminalEffectResult, TerminalInterpretError> {
        if !self.provider_storage.binding_is_live(binding) {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "resident field lost its original allocation",
            ));
        }
        let access = plan.placement.access();
        let entry = access
            .plan()
            .entries()
            .get(field.access_slot as usize)
            .ok_or(malformed())?;
        let operation = match kind {
            TerminalAccessorKind::Read => AccessOperation::Read,
            TerminalAccessorKind::Write => AccessOperation::Write,
            TerminalAccessorKind::Take => AccessOperation::Take,
            TerminalAccessorKind::Swap => AccessOperation::Swap,
        };
        let source_borrow = match source_access {
            StructuralAccess::SharedBorrow => BorrowPolarity::Shared,
            StructuralAccess::MutableBorrow => BorrowPolarity::Exclusive,
            StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => return Err(malformed()),
        };
        let projected = if access.field_region(entry.key()).is_some() {
            Some(
                terminal_semantics::access_region_projection(
                    &self.program.catalogs.types.structural_types,
                    plan,
                    field,
                    projection,
                )
                .map_err(TerminalInterpretError::AccessReference)?,
            )
        } else {
            if !projection.is_empty() {
                return Err(malformed());
            }
            None
        };
        let authorized = if let Some(projected) = projected {
            access.authorize_region_projection(
                entry.key(),
                projected.byte_offset,
                u16::from(
                    reference_storage_byte_width(projected.stored_scalar).ok_or(malformed())?,
                ) * 8,
                operation.receiver_polarity(),
                source_borrow,
                operation,
            )
        } else {
            access.authorize(
                entry.key(),
                operation.receiver_polarity(),
                source_borrow,
                operation,
            )
        }
        .map_err(|reason| TerminalInterpretError::AccessReference(reason.to_string()))?;
        let descriptor = authorized.descriptor();
        if (matches!(content, ProviderFieldContent::Resident)
            || matches!(
                kind,
                TerminalAccessorKind::Swap | TerminalAccessorKind::Take
            ))
            && descriptor.observation() != ObservationModel::Stable
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "resident and ownership-transferring scalar events require Stable observation",
            ));
        }
        if matches!(content, ProviderFieldContent::Borrowed(_))
            && descriptor.observation() == ObservationModel::Stable
            && matches!(
                kind,
                TerminalAccessorKind::Take | TerminalAccessorKind::Swap
            )
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "provider ownership transfer requires a live resident",
            ));
        }
        let (compatibility, initialized, custody, content_bytes) = match content {
            ProviderFieldContent::Borrowed(compatibility) => {
                (compatibility, None, None, binding.length)
            }
            ProviderFieldContent::Resident => {
                let (initialized, custody, compatibility) =
                    self.live_resident_custody(binding.resident)?;
                if !terminal_semantics::access_view_matches_lifecycle(plan, initialized)
                    || custody.value.structural_type != plan.schema
                {
                    return Err(TerminalInterpretError::ContentTransformationMismatch(
                        "resident event changed its initialization contract",
                    ));
                }
                (
                    compatibility.placement(),
                    Some(initialized),
                    Some(custody),
                    compatibility.byte_length(),
                )
            }
        };
        let byte_order =
            super::value_image::byte_order(self, initialized.and_then(|plan| plan.target.as_ref()));
        let supply = compatibility
            .fields()
            .iter()
            .find(|row| row.key() == entry.key());
        let footprint = descriptor.effect_footprint();
        let supplied = if let Some(supply) = supply {
            (descriptor.observation() != ObservationModel::Stable
                || supply.kind() == EffectiveSupplyKind::Stable)
                && supply.offset() == footprint.byte_offset()
                && u64::from(supply.width_bits())
                    == footprint.length_bytes().checked_mul(8).ok_or(malformed())?
        } else {
            compatibility.field_regions().iter().any(|region| {
                region.key() == entry.key()
                    && region.observation() == descriptor.observation()
                    && footprint.byte_offset() >= region.byte_offset()
                    && region
                        .byte_offset()
                        .checked_add(region.byte_length())
                        .is_some_and(|region_end| footprint.end() <= region_end)
            })
        };
        if !supplied || footprint.end() > content_bytes || footprint.end() > binding.length {
            return Err(malformed());
        }
        let StructuralTypeShape::Record { fields, .. } =
            &self.structural_declaration(plan.schema)?.shape
        else {
            return Err(malformed());
        };
        let source_field = fields
            .iter()
            .find(|row| row.identity == field.schema_field)
            .ok_or(malformed())?;
        if initialized.is_some_and(|initialized| {
            initialized.image_fields.get(field.access_slot as usize) != Some(&source_field.id)
        }) {
            return Err(malformed());
        }
        let mut field_path = vec![StructuralPathSegment::Field(source_field.identity)];
        field_path.extend_from_slice(projection);
        let change = custody
            .map(|cell| {
                super::resident_fields::OccupancyChange::prepare(
                    &cell.vacant_fields,
                    &field_path,
                    kind,
                )
            })
            .transpose()?;
        let value_type = projected.map_or_else(
            || source_field.field_type.clone(),
            |projection| terminal_psi::StructuralFieldType::Scalar(projection.logical_scalar),
        );
        let scalar =
            value_type
                .scalar_type()
                .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                    "resident accessor requires a scalar value contract",
                ))?;
        let width = reference_storage_byte_width(scalar).ok_or(malformed())?;
        let write = match (kind, arguments) {
            (TerminalAccessorKind::Read | TerminalAccessorKind::Take, []) => None,
            (TerminalAccessorKind::Write | TerminalAccessorKind::Swap, [value])
                if value.scalar_type() == scalar && value.satisfies_field(&value_type) =>
            {
                Some(value.clone())
            }
            _ => return Err(malformed()),
        };
        if kind != TerminalAccessorKind::Read
            && let Some(custody) = custody
            && (!custody.value.qualifications.is_empty()
                || custody.value.projected_qualifications.iter().any(|row| {
                    terminal_semantics::structural_paths_may_overlap(&row.path, &field_path)
                })
                || custody.storage.resident_field_has_bindings(
                    &StructuralRuntimePlace::from(&custody.value),
                    &field_path,
                ))
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "resident scalar mutation overlaps a retained qualification or binding",
            ));
        }
        let represented_bits = descriptor
            .logical_extent()
            .fragments()
            .iter()
            .try_fold(0_u64, |sum, fragment| {
                sum.checked_add(fragment.width_bits())
            })
            .ok_or(malformed())?;
        // A write covering fewer bits than its byte footprint (for example a
        // bitfield fragment inside a larger container) must read the existing
        // container bytes first so untouched neighbor bits survive the patch.
        let footprint_bits = footprint.length_bytes().checked_mul(8).ok_or(malformed())?;
        let needs_read = kind != TerminalAccessorKind::Write || represented_bits != footprint_bits;
        let (allocation, profile, _) = self.provider_storage.live_provider_allocation(&binding)?;
        let actual = super::restrict_allocation_profile_for_access(allocation, profile, &binding)?;
        if descriptor.observation() == ObservationModel::Stable {
            access_admission::require_stable_region_supply(
                &actual,
                footprint.byte_offset(),
                footprint.length_bytes(),
                needs_read,
                write.is_some(),
                plan.placement.reach(),
                "resident field event",
            )
            .map_err(|reason| TerminalInterpretError::AccessReference(reason.to_string()))?;
        } else if write.is_some() && needs_read {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "external field write cannot synthesize an unadmitted read-patch-write",
            ));
        }
        let start = binding
            .offset
            .checked_add(footprint.byte_offset())
            .and_then(|offset| usize::try_from(offset).ok())
            .ok_or(malformed())?;
        let length = usize::try_from(footprint.length_bytes()).map_err(|_| malformed())?;
        let end = start.checked_add(length).ok_or(malformed())?;
        let ProviderStorageSlot::Live { allocation, .. } = self
            .provider_storage
            .allocations
            .get_mut(binding.allocation)
        else {
            return Err(malformed());
        };
        // Keep a host-backed swap or packed-field patch within one observation.
        let mut backing = allocation
            .bytes
            .write()
            .map_err(TerminalInterpretError::ResidentStorage)?;
        let bytes = backing.get_mut(start..end).ok_or(malformed())?;
        let mut transfer = if needs_read {
            ByteSequenceStorage::copy(bytes, self.account.as_ref())?
        } else {
            ByteSequenceStorage::zeroed(length, self.account.as_ref())?
        };
        let layout = if projected.is_some() {
            let mut layout = field_window(
                plan.placement.layout(),
                entry.field(),
                access
                    .field_region(entry.key())
                    .ok_or(malformed())?
                    .byte_offset(),
                footprint.length_bytes(),
            )?;
            layout.size = Some(footprint.length_bytes());
            layout
        } else {
            field_window(
                plan.placement.layout(),
                entry.field(),
                footprint.byte_offset(),
                footprint.length_bytes(),
            )?
        };
        let member = layout.entries.first().ok_or(malformed())?.member_identity;
        let result = if kind == TerminalAccessorKind::Write {
            TerminalEffectResult::Unit
        } else {
            let schema = match member {
                Some(member) => {
                    AggregateFieldSchema::new_numbered(entry.field(), member, u64::from(width))
                }
                None => AggregateFieldSchema::new(entry.field(), u64::from(width)),
            }
            .map_err(TerminalInterpretError::ValueImage)?;
            let mut encoded = [0_u8; 16];
            let decoded = encoded.get_mut(..usize::from(width)).ok_or(malformed())?;
            crate::storage_materialization::decode_aggregate_field_into(
                &layout,
                &schema,
                byte_order,
                transfer.bytes(),
                decoded,
            )
            .map_err(TerminalInterpretError::ValueImage)?;
            let value = super::value_image::decoding::decode_scalar(scalar, decoded, byte_order)?;
            if !value.satisfies_field(&value_type) {
                return Err(malformed());
            }
            TerminalEffectResult::Scalar(value)
        };
        if let Some(value) = write.as_ref() {
            let bits = crate::storage::primitive_storage::encoding::encode(scalar, value.clone())?;
            let bits = u64::try_from(bits).map_err(|_| {
                TerminalInterpretError::UnsupportedSemanticVariant(
                    "resident scalar codec exceeds its 64-bit materialization carrier",
                )
            })?;
            let value = match member {
                Some(member) => ScalarFieldValue::new_numbered(
                    entry.field(),
                    member,
                    u16::from(width) * 8,
                    bits,
                ),
                None => ScalarFieldValue::new(entry.field(), u16::from(width) * 8, bits),
            }
            .map_err(TerminalInterpretError::ValueImage)?;
            crate::storage_materialization::stage_scalar_field(
                &layout,
                &value,
                byte_order,
                transfer.bytes_mut(),
            )
            .map_err(TerminalInterpretError::ValueImage)?;
        }
        if write.is_some() {
            bytes.copy_from_slice(transfer.bytes());
        }
        drop(backing);
        if let Some(change) = change {
            change.commit(&mut self.provider_storage, binding, field_path)?;
        }
        Ok(result)
    }
}

// Rebase a field's layout entries relative to `base` so the aggregate
// materializer can decode or stage into a standalone transfer buffer of
// `length` bytes instead of the full parent record image.
fn field_window(
    layout: &LayoutPlanReport,
    field: &str,
    base: u64,
    length: u64,
) -> Result<LayoutPlanReport, TerminalInterpretError> {
    let mut entries = Vec::new();
    for entry in layout.entries.iter().filter(|entry| entry.field == field) {
        let mut entry = entry.clone();
        let offset = match &mut entry.placement {
            LayoutPlacementReport::At { offset } => offset,
            LayoutPlacementReport::Bits { container, .. } => container,
        };
        *offset = offset.checked_sub(base).ok_or(malformed())?;
        entries.push(entry);
    }
    if entries.is_empty() {
        return Err(malformed());
    }
    Ok(LayoutPlanReport {
        entries,
        offsets: None,
        size: Some(length),
        align: 1,
        ..layout.clone()
    })
}
