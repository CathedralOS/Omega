// Field-policy geometry validation (`access_fields_validation`) and canonical FNV-1a / SHA-256 plan fingerprinting (`normalized_identities`).

pub(crate) mod access_fields_validation {
    use layout_plans::{
        LayoutPlacementReport, LayoutPlanReport, layout_plan_reports_match_for_replay,
    };

    use crate::plan_policy::normalized_identities::non_authoritative_access_plan_compatibility_fingerprint;
    use crate::{
        AccessExposure, AccessFieldEntry, AccessFields, AccessPermissions, AccessPlanDiagnostic,
        ExternalRead, FieldAccess, FieldAccessDescriptor, FieldRegion, LogicalFieldExtent,
        LogicalFieldFragment, ObservationModel, RelativeEffectFootprint, ValidatedAccessFields,
    };

    pub fn validate_access_fields(
        plan: AccessFields,
        layout: &LayoutPlanReport,
    ) -> Result<ValidatedAccessFields, AccessPlanDiagnostic> {
        let layout_size = layout.size.ok_or_else(|| {
            AccessPlanDiagnostic("placed access requires a fixed-size layout plan".into())
        })?;
        if !layout.align.is_power_of_two() {
            return Err(AccessPlanDiagnostic(
                format!(
                    "placed access requires a nonzero power-of-two layout alignment, found {}",
                    layout.align
                )
                .into(),
            ));
        }
        let expected = AccessFields::inaccessible(layout)?;
        if plan.layout_report_fingerprint != expected.layout_report_fingerprint
            || plan.layout_commitment != expected.layout_commitment
            || !layout_plan_reports_match_for_replay(&plan.retained_layout, layout)
        {
            return Err(AccessPlanDiagnostic(
                "access plan belongs to a different validated layout".into(),
            ));
        }
        if plan.entries.len() != expected.entries.len()
            || plan
                .entries
                .iter()
                .zip(&expected.entries)
                .any(|(actual, expected)| {
                    actual.key != expected.key || actual.field != expected.field
                })
        {
            return Err(AccessPlanDiagnostic(
                "access plan does not contain exactly one canonical decision per schema field"
                    .into(),
            ));
        }

        let mut descriptors = Vec::with_capacity(plan.entries.len());
        let mut field_regions = Vec::new();
        // Track feature presence during the linear pass so the pairwise overlap validators
        // below are skipped entirely when a placement uses none of those features.
        let mut has_external_write = false;
        let mut has_destructive_descriptor = false;
        let mut atomic_descriptor_count = 0usize;
        let mut has_destructive_region = false;
        for entry in &plan.entries {
            if let FieldAccess::Region {
                byte_length,
                byte_alignment,
                transfer_width_bits,
                observation,
                permissions,
                exposure,
            } = entry.access
            {
                if !permissions.any()
                    || permissions.atomic.any()
                    || observation == ObservationModel::Atomic
                    || (observation == ObservationModel::External
                        && (permissions.swap || (permissions.read && permissions.take)))
                {
                    return Err(AccessPlanDiagnostic(format!(
                        "structural field `{}` requires nonempty Stable operations or External read/take/write permissions with at most one read behavior",
                        entry.field
                    ).into()));
                }
                let transfer_bytes = u64::from(transfer_width_bits / 8);
                if byte_length == 0
                    || !byte_alignment.is_power_of_two()
                    || transfer_width_bits == 0
                    || transfer_width_bits > 128
                    || transfer_width_bits % 8 != 0
                    || !transfer_bytes.is_power_of_two()
                    || byte_length % transfer_bytes != 0
                    || byte_alignment % transfer_bytes != 0
                {
                    return Err(AccessPlanDiagnostic(format!(
                        "structural field `{}` requires a nonempty extent tiled by exact power-of-two scalar transfers and compatible alignment",
                        entry.field
                    ).into()));
                }
                let mut placements = layout
                    .entries
                    .iter()
                    .filter(|row| row.field.as_ref() == entry.field.as_ref());
                let (Some(row), None) = (placements.next(), placements.next()) else {
                    return Err(AccessPlanDiagnostic(
                        format!(
                            "structural field `{}` requires one complete At placement",
                            entry.field
                        )
                        .into(),
                    ));
                };
                let LayoutPlacementReport::At { offset } = row.placement else {
                    return Err(AccessPlanDiagnostic(
                        format!(
                            "structural field `{}` requires one complete At placement",
                            entry.field
                        )
                        .into(),
                    ));
                };
                validate_transfer_range(&entry.field, offset, byte_length, layout_size)?;
                has_destructive_region |= permissions.take;
                field_regions.push(FieldRegion {
                    key: entry.key,
                    field: entry.field.clone(),
                    byte_offset: offset,
                    byte_length,
                    byte_alignment,
                    transfer_width_bits,
                    observation,
                    permissions,
                    exposure,
                });
                continue;
            }
            let Some(policy) = validate_entry_policy(entry)? else {
                continue;
            };
            let (container_byte_offset, logical_extent, effect_footprint) =
                validate_entry_geometry(
                    &entry.field,
                    policy.transfer_width_bits,
                    layout,
                    layout_size,
                )?;
            if policy.observation == ObservationModel::External && policy.permissions.write {
                has_external_write = true;
            }
            if policy.permissions.take {
                has_destructive_descriptor = true;
            }
            if policy.observation == ObservationModel::Atomic {
                atomic_descriptor_count += 1;
            }
            descriptors.push(FieldAccessDescriptor {
                key: entry.key,
                field: entry.field.clone(),
                container_byte_offset,
                transfer_width_bits: policy.transfer_width_bits,
                logical_extent,
                effect_footprint,
                observation: policy.observation,
                permissions: policy.permissions,
                exposure: policy.exposure,
            });
        }
        if has_external_write {
            validate_external_write_units(&descriptors)?;
        }
        if has_destructive_descriptor {
            validate_destructive_access_units(&descriptors)?;
            if !field_regions.is_empty() {
                for descriptor in descriptors
                    .iter()
                    .filter(|descriptor| descriptor.permissions.take)
                {
                    if let Some(region) = field_regions.iter().find(|region| {
                        descriptor
                            .effect_footprint
                            .overlaps(RelativeEffectFootprint::new(
                                region.byte_offset,
                                region.byte_length,
                            ))
                    }) {
                        return Err(AccessPlanDiagnostic(format!(
                            "destructive field `{}` overlaps structural field `{}`; one destructive unit derives one whole-snapshot take",
                            descriptor.field, region.field,
                        ).into()));
                    }
                }
            }
        }
        if atomic_descriptor_count > 1 {
            validate_atomic_transfer_units(&descriptors)?;
        }
        if has_destructive_region {
            for destructive in field_regions
                .iter()
                .filter(|region| region.permissions.take)
            {
                let footprint =
                    RelativeEffectFootprint::new(destructive.byte_offset, destructive.byte_length);
                if descriptors
                    .iter()
                    .any(|descriptor| descriptor.effect_footprint.overlaps(footprint))
                    || field_regions.iter().any(|other| {
                        other.key != destructive.key
                            && footprint.overlaps(RelativeEffectFootprint::new(
                                other.byte_offset,
                                other.byte_length,
                            ))
                    })
                {
                    return Err(AccessPlanDiagnostic(
                        format!(
                            "destructive structural field `{}` overlaps another accessible field",
                            destructive.field
                        )
                        .into(),
                    ));
                }
            }
        }

        let layout_report_fingerprint = plan.layout_report_fingerprint;
        let layout_commitment = plan.layout_commitment;
        let identity = non_authoritative_access_plan_compatibility_fingerprint(
            &plan,
            layout_report_fingerprint,
        );
        Ok(ValidatedAccessFields {
            identity,
            layout_report_fingerprint,
            layout_commitment,
            plan,
            fields: descriptors,
            field_regions,
            layout_size_bytes: layout_size,
        })
    }

    fn validate_atomic_transfer_units(
        descriptors: &[FieldAccessDescriptor],
    ) -> Result<(), AccessPlanDiagnostic> {
        for (index, left) in descriptors.iter().enumerate() {
            if left.observation != ObservationModel::Atomic {
                continue;
            }
            if let Some(right) = descriptors[index + 1..].iter().find(|right| {
                right.observation == ObservationModel::Atomic
                    && left.effect_footprint.overlaps(right.effect_footprint)
                    && left.effect_footprint != right.effect_footprint
            }) {
                return Err(AccessPlanDiagnostic(format!(
                    "atomic fields `{}` and `{}` select overlapping transfer containers {}..{} and {}..{}; one active atomic placement cannot mix widths over the same bytes",
                    left.field,
                    right.field,
                    left.effect_footprint.byte_offset(),
                    left.effect_footprint.end(),
                    right.effect_footprint.byte_offset(),
                    right.effect_footprint.end(),
                ).into()));
            }
        }
        Ok(())
    }

    fn validate_external_write_units(
        descriptors: &[FieldAccessDescriptor],
    ) -> Result<(), AccessPlanDiagnostic> {
        for descriptor in descriptors.iter().filter(|descriptor| {
            descriptor.observation == ObservationModel::External && descriptor.permissions.write
        }) {
            if !logical_extent_covers_effect(
                &descriptor.logical_extent,
                descriptor.effect_footprint,
            ) {
                return Err(AccessPlanDiagnostic(format!(
                    "external field `{}` names only part of its {}-byte transfer container; a generic External write must cover the complete admitted container",
                    descriptor.field, descriptor.effect_footprint.length_bytes
                ).into()));
            }
        }
        Ok(())
    }

    fn validate_destructive_access_units(
        descriptors: &[FieldAccessDescriptor],
    ) -> Result<(), AccessPlanDiagnostic> {
        for destructive in descriptors
            .iter()
            .filter(|descriptor| descriptor.permissions.take)
        {
            if !logical_extent_covers_effect(
                &destructive.logical_extent,
                destructive.effect_footprint,
            ) {
                return Err(AccessPlanDiagnostic(format!(
                    "destructive field `{}` names only part of its {}-byte transfer container; expose one whole-container snapshot and project fields from the owned result",
                    destructive.field, destructive.effect_footprint.length_bytes
                ).into()));
            }
            if let Some(overlapping) = descriptors.iter().find(|candidate| {
                candidate.key != destructive.key
                    && candidate
                        .effect_footprint
                        .overlaps(destructive.effect_footprint)
            }) {
                return Err(AccessPlanDiagnostic(format!(
                    "destructive field `{}` and field `{}` expose overlapping transfer containers; one destructive unit derives one whole-snapshot take",
                    destructive.field, overlapping.field
                ).into()));
            }
        }
        Ok(())
    }

    fn logical_extent_covers_effect(
        logical: &LogicalFieldExtent,
        effect: RelativeEffectFootprint,
    ) -> bool {
        let Some(effect_start) = effect.byte_offset().checked_mul(8) else {
            return false;
        };
        let Some(effect_end) = effect.end().checked_mul(8) else {
            return false;
        };
        if logical.fragments.is_empty() {
            return effect_start == effect_end;
        }
        if let [fragment] = logical.fragments.as_slice() {
            return fragment.layout_bit_offset == effect_start
                && fragment.source_bit_offset == 0
                && fragment.width_bits == effect_end - effect_start;
        }
        // Fast path: `validate_entry_geometry` already sorts fragments by source bit offset,
        // so non-permuted fields are already ordered in both layout and source coordinates.
        let mut next_layout = effect_start;
        let mut next_source = 0u64;
        let mut sorted_contiguous = true;
        for &fragment in &logical.fragments {
            if fragment.layout_bit_offset != next_layout
                || fragment.source_bit_offset != next_source
            {
                sorted_contiguous = false;
                break;
            }
            let Some(layout_end) = fragment.layout_bit_offset.checked_add(fragment.width_bits)
            else {
                return false;
            };
            let Some(source_end) = fragment.source_bit_offset.checked_add(fragment.width_bits)
            else {
                return false;
            };
            if layout_end > effect_end {
                return false;
            }
            next_layout = layout_end;
            next_source = source_end;
        }
        if sorted_contiguous && next_layout == effect_end {
            return true;
        }
        let mut fragments = logical.fragments.to_vec();
        if fragments.len() > 1 && !fragments.is_sorted_by_key(|fragment| fragment.layout_bit_offset)
        {
            fragments.sort_unstable_by_key(|fragment| fragment.layout_bit_offset);
        }
        let mut next_bit = effect_start;
        for &fragment in &fragments {
            if fragment.layout_bit_offset != next_bit {
                return false;
            }
            let Some(end) = fragment.layout_bit_offset.checked_add(fragment.width_bits) else {
                return false;
            };
            if end > effect_end {
                return false;
            }
            next_bit = end;
        }
        if next_bit != effect_end {
            return false;
        }

        if fragments.len() > 1 && !fragments.is_sorted_by_key(|fragment| fragment.source_bit_offset)
        {
            fragments.sort_unstable_by_key(|fragment| fragment.source_bit_offset);
        }
        let mut next_source_bit = 0;
        for fragment in fragments {
            if fragment.source_bit_offset != next_source_bit {
                return false;
            }
            let Some(end) = fragment.source_bit_offset.checked_add(fragment.width_bits) else {
                return false;
            };
            next_source_bit = end;
        }
        next_source_bit == effect_end - effect_start
    }

    #[derive(Debug, Clone, Copy)]
    struct ValidatedEntryPolicy {
        transfer_width_bits: u16,
        observation: ObservationModel,
        permissions: AccessPermissions,
        exposure: AccessExposure,
    }

    fn validate_entry_policy(
        entry: &AccessFieldEntry,
    ) -> Result<Option<ValidatedEntryPolicy>, AccessPlanDiagnostic> {
        let policy = match entry.access {
            FieldAccess::Inaccessible => return Ok(None),
            FieldAccess::Region { .. } => {
                return Err(AccessPlanDiagnostic(
                    "structural Stable permission is not a primitive transfer policy".into(),
                ));
            }
            FieldAccess::Stable {
                transfer_width_bits,
                operations,
                exposure,
            } => {
                let permissions = AccessPermissions::from(operations);
                if !permissions.any() {
                    return Err(AccessPlanDiagnostic(
                        format!(
                            "stable field `{}` exposes no operation; use Inaccessible",
                            entry.field
                        )
                        .into(),
                    ));
                }
                ValidatedEntryPolicy {
                    transfer_width_bits,
                    observation: ObservationModel::Stable,
                    permissions,
                    exposure,
                }
            }
            FieldAccess::External {
                transfer_width_bits,
                read,
                write,
                exposure,
            } => {
                if read == ExternalRead::None && !write {
                    return Err(AccessPlanDiagnostic(
                        format!(
                            "external field `{}` exposes no operation; use Inaccessible",
                            entry.field
                        )
                        .into(),
                    ));
                }
                ValidatedEntryPolicy {
                    transfer_width_bits,
                    observation: ObservationModel::External,
                    permissions: AccessPermissions {
                        read: read == ExternalRead::Read,
                        take: read == ExternalRead::Take,
                        write,
                        ..AccessPermissions::default()
                    },
                    exposure,
                }
            }
            FieldAccess::Atomic {
                transfer_width_bits,
                operations,
                exposure,
            } => {
                if !operations.any() {
                    return Err(AccessPlanDiagnostic(
                        format!(
                            "atomic field `{}` exposes no operation; use Inaccessible",
                            entry.field
                        )
                        .into(),
                    ));
                }
                ValidatedEntryPolicy {
                    transfer_width_bits,
                    observation: ObservationModel::Atomic,
                    permissions: AccessPermissions {
                        atomic: operations,
                        ..AccessPermissions::default()
                    },
                    exposure,
                }
            }
        };
        if policy.transfer_width_bits == 0
            || policy.transfer_width_bits > 128
            || !policy.transfer_width_bits.is_multiple_of(8)
        {
            return Err(AccessPlanDiagnostic(
                format!(
                    "field `{}` transfer width {} is not a supported whole-byte width in 8..=128",
                    entry.field, policy.transfer_width_bits
                )
                .into(),
            ));
        }
        Ok(Some(policy))
    }

    pub(crate) fn validate_entry_geometry(
        field: &str,
        transfer_width_bits: u16,
        layout: &LayoutPlanReport,
        layout_size: u64,
    ) -> Result<(u64, LogicalFieldExtent, RelativeEffectFootprint), AccessPlanDiagnostic> {
        let mut placements = layout
            .entries
            .iter()
            .filter(|entry| entry.field.as_ref() == field)
            .map(|entry| entry.placement);
        let Some(first) = placements.next() else {
            return Err(AccessPlanDiagnostic(
                format!("access field `{field}` does not exist in the layout plan").into(),
            ));
        };
        let second = placements.next();

        let fragment = |offset, destination_lsb, source_lsb, width| {
            LogicalFieldFragment::from_layout_placement(offset, destination_lsb, source_lsb, width)
                .ok_or_else(|| {
                    AccessPlanDiagnostic(
                        format!("access field `{field}` layout bit range overflows").into(),
                    )
                })
        };
        let transfer_bytes = u64::from(transfer_width_bits / 8);
        if let (LayoutPlacementReport::At { offset }, None) = (first, second) {
            validate_transfer_range(field, offset, transfer_bytes, layout_size)?;
            return Ok((
                offset,
                LogicalFieldExtent {
                    fragments: vec![fragment(offset, 0, 0, u64::from(transfer_width_bits))?],
                },
                RelativeEffectFootprint::new(offset, transfer_bytes),
            ));
        }

        let mut container = None;
        let mut fragments: Vec<LogicalFieldFragment> =
            Vec::with_capacity(1 + usize::from(second.is_some()));
        let mut fragments_sorted = true;
        for placement in std::iter::once(first).chain(second).chain(placements) {
            let LayoutPlacementReport::Bits {
                container: candidate,
                container_width,
                destination_lsb,
                source_lsb,
                width,
            } = placement
            else {
                return Err(AccessPlanDiagnostic(
                    format!("access field `{field}` mixes whole and fragmented placement").into(),
                ));
            };
            if container_width != u64::from(transfer_width_bits) {
                return Err(AccessPlanDiagnostic(format!(
                    "access field `{}` requests a {}-bit transfer over a {container_width}-bit container",
                    field, transfer_width_bits
                ).into()));
            }
            if container
                .replace(candidate)
                .is_some_and(|prior| prior != candidate)
            {
                return Err(AccessPlanDiagnostic(format!(
                    "fragmented field `{}` spans multiple containers and cannot be projected through one exact access",
                    field
                ).into()));
            }
            if width == 0 {
                return Err(AccessPlanDiagnostic(
                    format!("access field `{field}` has a zero-width bit fragment").into(),
                ));
            }
            if source_lsb.checked_add(width).is_none() {
                return Err(AccessPlanDiagnostic(
                    format!("access field `{field}` source bit range overflows").into(),
                ));
            }
            let next_fragment = fragment(candidate, destination_lsb, source_lsb, width)?;
            if destination_lsb
                .checked_add(width)
                .is_none_or(|end| end > container_width)
            {
                return Err(AccessPlanDiagnostic(format!(
                    "access field `{field}` bit fragment extends past its {container_width}-bit container"
                ).into()));
            }
            if fragments_sorted
                && let Some(prior_fragment) = fragments.last()
                && (
                    prior_fragment.source_bit_offset,
                    prior_fragment.layout_bit_offset,
                    prior_fragment.width_bits,
                ) > (
                    next_fragment.source_bit_offset,
                    next_fragment.layout_bit_offset,
                    next_fragment.width_bits,
                )
            {
                fragments_sorted = false;
            }
            fragments.push(next_fragment);
        }
        let container = container.expect("nonempty placements");
        validate_transfer_range(field, container, transfer_bytes, layout_size)?;
        if !fragments_sorted && fragments.len() > 1 {
            fragments.sort_unstable_by_key(|fragment| {
                (
                    fragment.source_bit_offset,
                    fragment.layout_bit_offset,
                    fragment.width_bits,
                )
            });
        }
        if fragments.len() > 1 {
            for pair in fragments.windows(2) {
                if u128::from(pair[0].source_bit_offset) + u128::from(pair[0].width_bits)
                    > u128::from(pair[1].source_bit_offset)
                {
                    return Err(AccessPlanDiagnostic(
                        format!("access field `{field}` fragments overlap in source bit positions")
                            .into(),
                    ));
                }
            }
            let mut by_layout: Vec<(u64, u64)> = fragments
                .iter()
                .map(|entry| (entry.layout_bit_offset, entry.width_bits))
                .collect();
            if !by_layout.is_sorted_by_key(|&(start, _)| start) {
                by_layout.sort_unstable_by_key(|&(start, _)| start);
            }
            for pair in by_layout.windows(2) {
                if u128::from(pair[0].0) + u128::from(pair[0].1) > u128::from(pair[1].0) {
                    return Err(AccessPlanDiagnostic(
                        format!(
                            "access field `{field}` fragments overlap in destination bit positions"
                        )
                        .into(),
                    ));
                }
            }
        }
        Ok((
            container,
            LogicalFieldExtent { fragments },
            RelativeEffectFootprint::new(container, transfer_bytes),
        ))
    }

    fn validate_transfer_range(
        field: &str,
        offset: u64,
        transfer_bytes: u64,
        layout_size: u64,
    ) -> Result<(), AccessPlanDiagnostic> {
        let end = offset.checked_add(transfer_bytes).ok_or_else(|| {
            AccessPlanDiagnostic(
                format!("access field `{field}` transfer byte range overflows").into(),
            )
        })?;
        if end > layout_size {
            return Err(AccessPlanDiagnostic(format!(
                "access field `{}` transfer at {offset}..{end} exceeds {layout_size}-byte layout",
                field
            ).into()));
        }
        Ok(())
    }
}

pub(crate) mod normalized_identities {
    use crate::access_fields::AccessLayoutCommitment;
    use crate::{
        AccessExposure, AccessFields, AccessFieldsId, AtomicCapability, BoundaryReach,
        ExternalCapability, ExternalRead, ExternalReadBehavior, FieldAccess, PeerWritability,
        PlacementId, ResourceProfileId, ResourceRegion, StableCapability, TransferRule,
    };
    use access_vocabulary::extent_contracts::{
        ExtentContentInterpretation, ExtentContentInterpretationId,
    };
    use layout_plans::{LayoutFieldEntryReport, LayoutPlacementReport, LayoutPlanReport};

    // Fixed 32-byte stack buffer fits the widest `FieldAccess` encoding (`Region` = 31 bytes),
    // avoiding per-field heap allocations during plan fingerprinting.
    struct StackPolicyEncoder<'a> {
        buffer: &'a mut [u8; 32],
        len: usize,
    }

    impl<'a> StackPolicyEncoder<'a> {
        fn new(buffer: &'a mut [u8; 32]) -> Self {
            Self { buffer, len: 0 }
        }

        fn byte(&mut self, value: u8) {
            self.buffer[self.len] = value;
            self.len += 1;
        }

        fn u64(&mut self, value: u64) {
            self.buffer[self.len..self.len + 8].copy_from_slice(&value.to_le_bytes());
            self.len += 8;
        }

        fn exposure(&mut self, exposure: AccessExposure) {
            self.byte(match exposure {
                AccessExposure::Exported => 0,
                AccessExposure::BindingPrivate => 1,
            });
        }

        fn permissions<const N: usize>(&mut self, flags: [bool; N]) {
            for enabled in flags.map(u8::from) {
                self.byte(enabled);
            }
        }
    }

    fn encode_field_access_bytes<'a>(access: &FieldAccess, buffer: &'a mut [u8; 32]) -> &'a [u8] {
        let mut encoder = StackPolicyEncoder::new(buffer);
        match access {
            FieldAccess::Inaccessible => encoder.byte(0),
            FieldAccess::Region {
                byte_length,
                byte_alignment,
                transfer_width_bits,
                observation,
                permissions,
                exposure,
            } => {
                encoder.byte(5);
                encoder.u64(*byte_length);
                encoder.u64(*byte_alignment);
                encoder.u64(u64::from(*transfer_width_bits));
                encoder.byte(*observation as u8);
                encoder.permissions(permissions.ordinary().bits());
                encoder.exposure(*exposure);
            }
            FieldAccess::Stable {
                transfer_width_bits,
                operations,
                exposure,
            } => {
                encoder.byte(1);
                encoder.u64(u64::from(*transfer_width_bits));
                encoder.permissions(operations.bits());
                encoder.exposure(*exposure);
            }
            FieldAccess::External {
                transfer_width_bits,
                read,
                write,
                exposure,
            } => {
                encoder.byte(2);
                encoder.u64(u64::from(*transfer_width_bits));
                encoder.byte(match read {
                    ExternalRead::None => 0,
                    ExternalRead::Read => 1,
                    ExternalRead::Take => 2,
                });
                encoder.byte(u8::from(*write));
                encoder.exposure(*exposure);
            }
            FieldAccess::Atomic {
                transfer_width_bits,
                operations,
                exposure,
            } => {
                encoder.byte(3);
                encoder.u64(u64::from(*transfer_width_bits));
                encoder.permissions(operations.bits());
                encoder.exposure(*exposure);
            }
        }
        let len = encoder.len;
        &buffer[..len]
    }

    pub(crate) fn non_authoritative_access_compatibility_fingerprint(
        access: AccessFieldsId,
        reach: &BoundaryReach,
    ) -> PlacementId {
        let mut hash = wire::fnv1a::Fnv1a::new();
        hash.bytes(b"omega.placement-plan.v1");
        hash.u64(access.compatibility_fingerprint());
        hash.u64(reach.services().len() as u64);
        for service in reach.services() {
            hash.u64(service.normalized_identity());
        }
        // Clamp to `>= 1` so the fingerprint never collides with the reserved zero sentinel.
        PlacementId(hash.finish().max(1))
    }

    pub(crate) fn authoritative_access_layout_commitment(
        layout: &LayoutPlanReport,
    ) -> AccessLayoutCommitment {
        let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
            b"omega.access-field-layout.authoritative.v1\0",
        );
        hash_canonical_layout(&mut digest, layout);
        AccessLayoutCommitment(digest.finish())
    }

    pub(crate) fn authoritative_access_interpretation(
        plan: &crate::ValidatedPlacement,
    ) -> ExtentContentInterpretation {
        let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
            b"omega.placement-plan.authoritative.v2\0",
        );
        hash_canonical_layout(&mut digest, &plan.layout);
        hash_u64_sha(&mut digest, plan.access.plan.entries.len() as u64);
        let mut buffer = [0u8; 32];
        for entry in &plan.access.plan.entries {
            hash_u64_sha(&mut digest, u64::from(entry.key.slot));
            digest.raw(encode_field_access_bytes(&entry.access, &mut buffer));
        }
        hash_u64_sha(&mut digest, plan.reach.services().len() as u64);
        for service in plan.reach.services() {
            hash_u64_sha(&mut digest, service.normalized_identity());
        }
        let commitment: [u8; 32] = digest.finish();
        let compatibility_fingerprint = ExtentContentInterpretationId::from_normalized_identity(
            plan.identity.compatibility_fingerprint(),
        )
        .expect("validated placement compatibility fingerprints are nonzero");
        ExtentContentInterpretation::from_sha256_commitment(compatibility_fingerprint, commitment)
    }

    fn hash_canonical_layout(
        digest: &mut crate::digest_encoder::DomainDigestEncoder,
        layout: &layout_plans::LayoutPlanReport,
    ) {
        hash_u64_sha(digest, layout.schema_report_fingerprint);
        match layout.size {
            Some(size) => {
                digest.byte(1);
                hash_u64_sha(digest, size);
            }
            None => digest.byte(0),
        }
        hash_u64_sha(digest, layout.align);
        if layout.entries.is_empty() {
            hash_u64_sha(digest, 0);
            return;
        }
        if let [single] = layout.entries.as_slice() {
            let mut single_bytes = Vec::with_capacity(64);
            write_canonical_layout_entry_bytes(single, &mut single_bytes);
            hash_u64_sha(digest, 1);
            hash_u64_sha(digest, single_bytes.len() as u64);
            digest.raw(&single_bytes);
            return;
        }
        // Serialize entries into one arena and sort their byte spans when out of order so the
        // SHA-256 layout commitment is independent of input entry ordering.
        let mut arena = Vec::with_capacity(layout.entries.len() * 32);
        let mut spans: Vec<(usize, usize)> = Vec::with_capacity(layout.entries.len());
        let mut spans_sorted = true;
        for entry in &layout.entries {
            let start = arena.len();
            write_canonical_layout_entry_bytes(entry, &mut arena);
            let end = arena.len();
            if spans_sorted
                && let Some(&(prior_start, prior_end)) = spans.last()
                && arena[prior_start..prior_end] > arena[start..end]
            {
                spans_sorted = false;
            }
            spans.push((start, end));
        }
        if !spans_sorted {
            spans.sort_unstable_by(|&(a_start, a_end), &(b_start, b_end)| {
                arena[a_start..a_end].cmp(&arena[b_start..b_end])
            });
        }
        hash_u64_sha(digest, spans.len() as u64);
        for (start, end) in spans {
            let entry = &arena[start..end];
            hash_u64_sha(digest, entry.len() as u64);
            digest.raw(entry);
        }
    }

    fn write_canonical_layout_entry_bytes(entry: &LayoutFieldEntryReport, bytes: &mut Vec<u8>) {
        match entry.member_identity {
            Some(identity) => {
                bytes.push(1);
                bytes.extend_from_slice(&identity.to_le_bytes());
            }
            None => {
                bytes.push(0);
                bytes.extend_from_slice(&(entry.field.len() as u64).to_le_bytes());
                bytes.extend_from_slice(entry.field.as_bytes());
            }
        }
        match entry.placement {
            LayoutPlacementReport::At { offset } => {
                bytes.push(0);
                bytes.extend_from_slice(&offset.to_le_bytes());
            }
            LayoutPlacementReport::Bits {
                container,
                container_width,
                destination_lsb,
                source_lsb,
                width,
            } => {
                bytes.push(2);
                for value in [
                    container,
                    container_width,
                    destination_lsb,
                    source_lsb,
                    width,
                ] {
                    bytes.extend_from_slice(&value.to_le_bytes());
                }
            }
        }
    }

    fn hash_u64_sha(digest: &mut crate::digest_encoder::DomainDigestEncoder, value: u64) {
        digest.u64(value);
    }

    pub(crate) fn non_authoritative_resource_profile_compatibility_fingerprint(
        length: u64,
        regions: &[ResourceRegion],
    ) -> ResourceProfileId {
        let mut hash = wire::fnv1a::Fnv1a::new();
        hash.bytes(b"omega.resource-profile.v1");
        hash.u64(length);
        hash.u64(regions.len() as u64);
        for region in regions {
            hash.u64(region.offset);
            hash.u64(region.length);
            hash.byte(match region.stable {
                StableCapability::None => 0,
                StableCapability::Read => 1,
                StableCapability::Write => 2,
                StableCapability::ReadWrite => 3,
            });
            match &region.external {
                ExternalCapability::None => hash.byte(0),
                ExternalCapability::Access {
                    read,
                    write,
                    transfers,
                } => {
                    hash.byte(1);
                    hash.byte(match read {
                        ExternalReadBehavior::None => 0,
                        ExternalReadBehavior::Repeatable => 1,
                        ExternalReadBehavior::Destructive => 2,
                    });
                    hash.byte(u8::from(*write));
                    hash_transfer_rules(&mut hash, transfers);
                }
            }
            match &region.atomic {
                AtomicCapability::None => hash.byte(0),
                AtomicCapability::Access { transfers } => {
                    hash.byte(1);
                    hash.u64(transfers.len() as u64);
                    for rule in transfers {
                        hash_transfer_rule(&mut hash, rule.transfer);
                        hash.bytes(&rule.operations.bits().map(u8::from));
                    }
                }
            }
            hash.byte(match region.peer {
                PeerWritability::Exclusive => 0,
                PeerWritability::HostileShared => 1,
            });
            hash.u64(region.reach.services().len() as u64);
            for service in region.reach.services() {
                hash.u64(service.normalized_identity());
            }
        }
        ResourceProfileId(hash.finish().max(1))
    }

    fn hash_transfer_rules(hash: &mut wire::fnv1a::Fnv1a, rules: &[TransferRule]) {
        hash.u64(rules.len() as u64);
        for rule in rules {
            hash_transfer_rule(hash, *rule);
        }
    }

    fn hash_transfer_rule(hash: &mut wire::fnv1a::Fnv1a, rule: TransferRule) {
        hash.u64(u64::from(rule.width_bits));
        hash.u64(rule.alignment_bytes);
    }

    pub(super) fn non_authoritative_access_plan_compatibility_fingerprint(
        plan: &AccessFields,
        layout_report_fingerprint: u64,
    ) -> AccessFieldsId {
        let mut hash = wire::fnv1a::Fnv1a::new();
        hash.bytes(b"omega.access-plan.v6");
        hash.u64(layout_report_fingerprint);
        hash.u64(plan.entries.len() as u64);
        let mut buffer = [0u8; 32];
        for entry in &plan.entries {
            hash.u64(u64::from(entry.key.slot));
            hash.bytes(encode_field_access_bytes(&entry.access, &mut buffer));
        }
        AccessFieldsId(hash.finish().max(1))
    }

    #[test]
    fn stable_transfer_fingerprints_match_omega() {
        use crate::test_support::{access_plan, uart_reach};
        use access_vocabulary::StablePermissions;
        use layout_plans::test_support::{layout_field_entry, layout_report};

        // Shared with validated_placements_test.omg. Hash a single field at slot
        // zero, using the same layout fingerprint and service identity (7).
        let layout = layout_report(
            vec![layout_field_entry(
                "slot",
                LayoutPlacementReport::At { offset: 0 },
            )],
            None,
            Some(8),
            8,
        );
        for (take, swap, fields_id, placement_id) in [
            (
                true,
                false,
                16767005902041965377u64,
                12860639443964745701u64,
            ),
            (false, true, 5240247129144035801u64, 17813347861185619689u64),
        ] {
            let field = FieldAccess::Stable {
                transfer_width_bits: 64,
                operations: StablePermissions {
                    take,
                    swap,
                    ..Default::default()
                },
                exposure: AccessExposure::Exported,
            };
            let access = access_plan(&layout, &[("slot", field)]);
            let fields = non_authoritative_access_plan_compatibility_fingerprint(&access, 42);
            assert_eq!(fields.compatibility_fingerprint(), fields_id);
            let placement =
                non_authoritative_access_compatibility_fingerprint(fields, &uart_reach());
            assert_eq!(placement.compatibility_fingerprint(), placement_id);
        }
    }
}
