// Resource profile normalization, placement-to-resource supply and base-congruence checks, and run-relocation validation.

pub(crate) mod resource_compatibility {
    use crate::{AccessFieldKey, PlacementId, ResourceProfileId};
    use crate::{
        AccessPlanDiagnostic, AtomicCapability, ExternalCapability, ExternalRead,
        ExternalReadBehavior, FieldAccess, FieldRegion, ResourceRegion, ValidatedPlacement,
        ValidatedResourceProfile,
    };

    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
    pub struct BaseCongruence {
        pub(crate) modulus: u64,
        pub(crate) residue: u64,
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
    pub enum EffectiveSupplyKind {
        Stable,
        External,
        Atomic,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct EffectiveFieldSupply {
        pub(crate) key: AccessFieldKey,
        pub(crate) field: std::sync::Arc<str>,
        pub(crate) offset: u64,
        pub(crate) width_bits: u16,
        pub(crate) alignment_bytes: u64,
        pub(crate) kind: EffectiveSupplyKind,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct AccessResourceCompatibility {
        pub(crate) placement: PlacementId,
        profile: ResourceProfileId,
        pub(crate) base: BaseCongruence,
        pub(crate) fields: Vec<EffectiveFieldSupply>,
        pub(crate) field_regions: Vec<FieldRegion>,
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct InitializationResourceCompatibility {
        placement: AccessResourceCompatibility,
        byte_length: u64,
    }

    impl InitializationResourceCompatibility {
        pub const fn placement(&self) -> &AccessResourceCompatibility {
            &self.placement
        }

        pub const fn byte_length(&self) -> u64 {
            self.byte_length
        }
    }

    pub fn validate_initialization_resources(
        plan: &ValidatedPlacement,
        profile: &ValidatedResourceProfile,
    ) -> Result<InitializationResourceCompatibility, AccessPlanDiagnostic> {
        let placement = validate_access_resources(plan, profile)?;
        let byte_length = plan.access.layout_size_bytes;
        require_stable_region_supply(
            profile,
            0,
            byte_length,
            false,
            true,
            &plan.reach,
            "initialization image",
        )?;
        Ok(InitializationResourceCompatibility {
            placement,
            byte_length,
        })
    }

    // Returns the first region index whose `offset + length > target_offset`, checking
    // endpoints before binary-searching the interior.
    pub(super) fn partition_point_regions(regions: &[ResourceRegion], target_offset: u64) -> usize {
        let Some((first, rest)) = regions.split_first() else {
            return 0;
        };
        if first.offset.saturating_add(first.length) > target_offset {
            return 0;
        }
        let Some((last, middle)) = rest.split_last() else {
            return 1;
        };
        if last.offset.saturating_add(last.length) <= target_offset {
            return regions.len();
        }
        1 + middle
            .partition_point(|region| region.offset.saturating_add(region.length) <= target_offset)
    }

    pub fn require_stable_region_supply(
        profile: &ValidatedResourceProfile,
        byte_offset: u64,
        byte_length: u64,
        read: bool,
        write: bool,
        reach: &crate::BoundaryReach,
        description: &str,
    ) -> Result<(), AccessPlanDiagnostic> {
        let end = byte_offset.checked_add(byte_length).ok_or_else(|| {
            AccessPlanDiagnostic(format!("{description} resource interval overflows").into())
        })?;
        if byte_length == 0 {
            return Ok(());
        }
        let mut covered = byte_offset;
        let start_index = partition_point_regions(&profile.regions, byte_offset);
        for region in &profile.regions[start_index..] {
            if covered == end {
                break;
            }
            let region_end = region.offset.checked_add(region.length).ok_or_else(|| {
                AccessPlanDiagnostic(
                    format!("{description} resource region interval overflows").into(),
                )
            })?;
            if region_end <= covered {
                continue;
            }
            if region.offset > covered {
                return Err(AccessPlanDiagnostic(
                    format!("{description} has no resource supply at byte {covered}").into(),
                ));
            }
            if !region.stable.permits(read, write) {
                let operations = match (read, write) {
                    (true, true) => "read/write",
                    (true, false) => "read",
                    (false, true) => "write",
                    (false, false) => "none",
                };
                return Err(AccessPlanDiagnostic(
                    format!("{description} requires Stable {operations} supply at byte {covered}")
                        .into(),
                ));
            }
            if !region.reach.contains_all(reach) {
                return Err(AccessPlanDiagnostic(format!(
                    "{description} lacks the placement's complete boundary reach at byte {covered}"
                ).into()));
            }
            covered = region_end.min(end);
        }
        if covered != end {
            return Err(AccessPlanDiagnostic(
                format!("{description} has no resource supply at byte {covered}").into(),
            ));
        }
        Ok(())
    }

    impl BaseCongruence {
        pub const fn modulus(self) -> u64 {
            self.modulus
        }

        pub const fn residue(self) -> u64 {
            self.residue
        }

        pub const fn admits(self, base: u64) -> bool {
            base % self.modulus == self.residue
        }
    }

    impl EffectiveFieldSupply {
        pub const fn key(&self) -> AccessFieldKey {
            self.key
        }

        pub fn field(&self) -> &str {
            &self.field
        }

        pub const fn offset(&self) -> u64 {
            self.offset
        }

        pub const fn width_bits(&self) -> u16 {
            self.width_bits
        }

        pub const fn alignment_bytes(&self) -> u64 {
            self.alignment_bytes
        }

        pub const fn kind(&self) -> EffectiveSupplyKind {
            self.kind
        }
    }

    impl AccessResourceCompatibility {
        pub const fn placement(&self) -> PlacementId {
            self.placement
        }

        pub const fn profile(&self) -> ResourceProfileId {
            self.profile
        }

        pub const fn base_congruence(&self) -> BaseCongruence {
            self.base
        }

        pub fn fields(&self) -> &[EffectiveFieldSupply] {
            &self.fields
        }

        pub fn field_regions(&self) -> &[FieldRegion] {
            &self.field_regions
        }
    }

    pub fn validate_access_resources(
        plan: &ValidatedPlacement,
        profile: &ValidatedResourceProfile,
    ) -> Result<AccessResourceCompatibility, AccessPlanDiagnostic> {
        if plan.access.layout_size_bytes > profile.length {
            return Err(AccessPlanDiagnostic(
                format!(
                    "{}-byte placed layout exceeds {}-byte resource profile",
                    plan.access.layout_size_bytes, profile.length
                )
                .into(),
            ));
        }
        let mut congruence = CongruenceAccumulator {
            value: BaseCongruence {
                modulus: 1,
                residue: 0,
            },
            source: None,
        };
        require_base_congruence(&mut congruence, "layout base", 0, plan.layout.align)?;

        let mut fields = Vec::with_capacity(plan.access.fields.len());
        for descriptor in &plan.access.fields {
            let width_bytes = u64::from(descriptor.transfer_width_bits / 8);
            let end = descriptor
                .container_byte_offset
                .checked_add(width_bytes)
                .ok_or_else(|| {
                    AccessPlanDiagnostic(
                        format!("field `{}` resource interval overflows", descriptor.field).into(),
                    )
                })?;
            let region_index =
                partition_point_regions(&profile.regions, descriptor.container_byte_offset);
            let region = profile
                .regions
                .get(region_index)
                .filter(|region| {
                    descriptor.container_byte_offset >= region.offset
                        && region
                            .offset
                            .checked_add(region.length)
                            .is_some_and(|region_end| end <= region_end)
                })
                .ok_or_else(|| {
                    AccessPlanDiagnostic(format!(
                        "field `{}` transfer at {}..{end} is not covered by one resource region",
                        descriptor.field, descriptor.container_byte_offset
                    ).into())
                })?;
            if !region.reach.contains_all(&plan.reach) {
                return Err(AccessPlanDiagnostic(format!(
                    "resource region covering field `{}` does not supply the placement's complete boundary reach",
                    descriptor.field
                ).into()));
            }
            let access = plan
                .access
                .field(descriptor.key)
                .expect("validated descriptor must retain its source access decision")
                .access();
            let (kind, alignment_bytes) =
                select_effective_supply(&descriptor.field, access, region)?;
            require_base_congruence(
                &mut congruence,
                descriptor.field.as_ref(),
                descriptor.container_byte_offset,
                alignment_bytes,
            )?;
            fields.push(EffectiveFieldSupply {
                key: descriptor.key,
                field: descriptor.field.clone(),
                offset: descriptor.container_byte_offset,
                width_bits: descriptor.transfer_width_bits,
                alignment_bytes,
                kind,
            });
        }
        for region in &plan.access.field_regions {
            if region.observation == crate::ObservationModel::Stable {
                let (read, write) = region.permissions.ordinary().supply_requirements();
                require_stable_region_supply(
                    profile,
                    region.byte_offset,
                    region.byte_length,
                    read,
                    write,
                    &plan.reach,
                    &format!("stable structural field `{}`", region.field),
                )?;
            } else {
                let width = u64::from(region.transfer_width_bits / 8);
                if width == 0 {
                    return Err(AccessPlanDiagnostic(
                        format!(
                            "structural field `{}` has invalid zero-byte transfer width",
                            region.field
                        )
                        .into(),
                    ));
                }
                let access = region.scalar_access();
                let mut offset = region.byte_offset;
                let end = offset.checked_add(region.byte_length).ok_or_else(|| {
                    AccessPlanDiagnostic(
                        format!(
                            "structural field `{}` resource interval overflows",
                            region.field
                        )
                        .into(),
                    )
                })?;
                let mut supply_index = 0usize;
                while offset < end {
                    let transfer_end = offset.checked_add(width).ok_or_else(|| {
                        AccessPlanDiagnostic(
                            format!(
                                "structural field `{}` transfer at {offset} overflows",
                                region.field
                            )
                            .into(),
                        )
                    })?;
                    supply_index +=
                        partition_point_regions(&profile.regions[supply_index..], offset);
                    let supply = profile
                        .regions
                        .get(supply_index)
                        .filter(|supply| {
                            supply.offset <= offset
                                && supply
                                    .offset
                                    .checked_add(supply.length)
                                    .is_some_and(|supply_end| transfer_end <= supply_end)
                        })
                        .ok_or_else(|| {
                            AccessPlanDiagnostic(format!(
                                "structural field `{}` transfer at {offset} lacks one complete resource region",
                                region.field
                            ).into())
                        })?;
                    if !supply.reach.contains_all(&plan.reach) {
                        return Err(AccessPlanDiagnostic(
                            format!("structural field `{}` lacks boundary reach", region.field)
                                .into(),
                        ));
                    }
                    let (_, alignment) = select_effective_supply(&region.field, &access, supply)?;
                    require_base_congruence(&mut congruence, &region.field, offset, alignment)?;
                    let supply_end = supply.offset.checked_add(supply.length).ok_or_else(|| {
                        AccessPlanDiagnostic(
                            format!(
                                "structural field `{}` supply region interval overflows",
                                region.field
                            )
                            .into(),
                        )
                    })?;
                    let covered_end = end.min(supply_end);
                    if !(covered_end - offset).is_multiple_of(width) {
                        return Err(AccessPlanDiagnostic(
                            format!(
                                "structural field `{}` transfer straddles a resource boundary",
                                region.field
                            )
                            .into(),
                        ));
                    }
                    if covered_end - offset > width && !width.is_multiple_of(alignment) {
                        return Err(AccessPlanDiagnostic(
                            format!(
                                "structural field `{}` transfer stride violates supplied alignment",
                                region.field
                            )
                            .into(),
                        ));
                    }
                    offset = covered_end;
                    supply_index += 1;
                }
            }
            require_base_congruence(
                &mut congruence,
                &region.field,
                region.byte_offset,
                region.byte_alignment,
            )?;
        }
        Ok(AccessResourceCompatibility {
            placement: plan.identity,
            profile: profile.identity,
            base: congruence.value,
            fields,
            field_regions: plan.access.field_regions.clone(),
        })
    }

    fn select_effective_supply(
        field: &str,
        access: &FieldAccess,
        region: &ResourceRegion,
    ) -> Result<(EffectiveSupplyKind, u64), AccessPlanDiagnostic> {
        match access {
            FieldAccess::Region { .. } => Err(AccessPlanDiagnostic(
                "structural region supply cannot be selected as one primitive transfer".into(),
            )),
            FieldAccess::Inaccessible => {
                unreachable!("inaccessible fields do not have validated descriptors")
            }
            FieldAccess::Stable {
                transfer_width_bits,
                operations,
                ..
            } => {
                let (read, write) = operations.supply_requirements();
                if !region.stable.permits(read, write) {
                    return Err(AccessPlanDiagnostic(format!(
                        "field `{field}` requests Stable read={read} write={write}, but its resource region does not supply them"
                    ).into()));
                }
                Ok((
                    EffectiveSupplyKind::Stable,
                    stable_transfer_alignment(*transfer_width_bits),
                ))
            }
            FieldAccess::External {
                transfer_width_bits,
                read,
                write,
                ..
            } => {
                if let ExternalCapability::Access {
                    read: supplied_read,
                    write: supplied_write,
                    transfers,
                } = &region.external
                    && external_read_compatible(*read, *supplied_read)
                    && (!*write || *supplied_write)
                    && let Some(rule) = transfers
                        .iter()
                        .find(|rule| rule.width_bits == *transfer_width_bits)
                {
                    return Ok((EffectiveSupplyKind::External, rule.alignment_bytes));
                }
                let stable_read = *read == ExternalRead::Read;
                if *read != ExternalRead::Take && region.stable.permits(stable_read, *write) {
                    return Ok((
                        EffectiveSupplyKind::Stable,
                        stable_transfer_alignment(*transfer_width_bits),
                    ));
                }
                Err(AccessPlanDiagnostic(format!(
                    "field `{field}` requests incompatible External {transfer_width_bits}-bit read={read:?} write={write}"
                ).into()))
            }
            FieldAccess::Atomic {
                transfer_width_bits,
                operations,
                ..
            } => {
                let AtomicCapability::Access { transfers } = &region.atomic else {
                    return Err(AccessPlanDiagnostic(format!(
                        "field `{field}` requests Atomic access, but its resource region supplies none"
                    ).into()));
                };
                let rule = transfers
                    .iter()
                    .find(|rule| {
                        rule.transfer.width_bits == *transfer_width_bits
                            && rule.operations.contains(*operations)
                    })
                    .ok_or_else(|| {
                        AccessPlanDiagnostic(format!(
                            "field `{field}` requests unsupported Atomic {transfer_width_bits}-bit operation families"
                        ).into())
                    })?;
                Ok((EffectiveSupplyKind::Atomic, rule.transfer.alignment_bytes))
            }
        }
    }

    const fn external_read_compatible(demand: ExternalRead, supply: ExternalReadBehavior) -> bool {
        matches!(
            (demand, supply),
            (ExternalRead::None, _)
                | (ExternalRead::Read, ExternalReadBehavior::Repeatable)
                | (ExternalRead::Take, ExternalReadBehavior::Destructive)
        )
    }

    const fn stable_transfer_alignment(width_bits: u16) -> u64 {
        let width_bytes = width_bits / 8;
        if width_bytes.is_power_of_two() {
            width_bytes as u64
        } else {
            1
        }
    }

    struct CongruenceAccumulator<'a> {
        value: BaseCongruence,
        source: Option<(&'a str, u64, u64)>,
    }

    // Merges power-of-two modular alignment constraints (`base + offset ≡ 0 (mod alignment)`).
    // Because every modulus is a power of two, two constraints are compatible iff their residues
    // agree modulo the smaller modulus, and the stricter constraint is simply the larger modulus.
    fn require_base_congruence<'a>(
        accumulated: &mut CongruenceAccumulator<'a>,
        source: &'a str,
        offset: u64,
        alignment: u64,
    ) -> Result<(), AccessPlanDiagnostic> {
        if alignment == 0 || !alignment.is_power_of_two() {
            return Err(AccessPlanDiagnostic(
                format!("field `{source}` requires invalid transfer alignment {alignment}").into(),
            ));
        }
        let required = BaseCongruence {
            modulus: alignment,
            residue: (alignment - offset % alignment) % alignment,
        };
        let shared_modulus = accumulated.value.modulus.min(required.modulus);
        if accumulated.value.residue % shared_modulus != required.residue % shared_modulus {
            let prior = match accumulated.source {
                Some((prior_source, prior_offset, prior_alignment)) => format!(
                    "field `{prior_source}` at offset {prior_offset} with {prior_alignment}-byte transfer alignment"
                ),
                None => "unconstrained base".into(),
            };
            return Err(AccessPlanDiagnostic(format!(
                "field `{source}` at offset {offset} with {alignment}-byte transfer alignment conflicts with {prior} (base mod {} = {}, required base mod {alignment} = {})",
                accumulated.value.modulus, accumulated.value.residue, required.residue
            ).into()));
        }
        if required.modulus > accumulated.value.modulus {
            accumulated.value = required;
            accumulated.source = Some((source, offset, alignment));
        }
        Ok(())
    }
}

pub(crate) mod resource_profile {
    use crate::validate_resource_profile;
    use crate::{AccessPlanDiagnostic, BoundaryReach, ResourceProfile, ResourceRegion};

    #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct ResourceProfileId(pub(crate) u64);

    impl ResourceProfileId {
        pub const fn compatibility_fingerprint(self) -> u64 {
            self.0
        }
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct ValidatedResourceProfile {
        pub(crate) identity: ResourceProfileId,
        pub(crate) length: u64,
        pub(crate) regions: Vec<ResourceRegion>,
    }

    impl ValidatedResourceProfile {
        pub const fn identity(&self) -> ResourceProfileId {
            self.identity
        }

        pub const fn length(&self) -> u64 {
            self.length
        }

        pub fn regions(&self) -> &[ResourceRegion] {
            &self.regions
        }

        pub fn restrict(
            &self,
            offset: u64,
            length: u64,
            permitted_reach: &BoundaryReach,
        ) -> Result<Self, AccessPlanDiagnostic> {
            let end = offset.checked_add(length).ok_or_else(|| {
                AccessPlanDiagnostic("resource-profile restriction range overflows".into())
            })?;
            if end > self.length {
                return Err(AccessPlanDiagnostic(
                    format!(
                        "resource-profile restriction {offset}..{end} exceeds {}-byte parent",
                        self.length
                    )
                    .into(),
                ));
            }
            let start_index =
                super::resource_compatibility::partition_point_regions(&self.regions, offset);
            let mut regions = Vec::new();
            for region in &self.regions[start_index..] {
                if region.offset >= end {
                    break;
                }
                let region_end = region.offset.checked_add(region.length).ok_or_else(|| {
                    AccessPlanDiagnostic("resource-profile region range overflows".into())
                })?;
                let start = region.offset.max(offset);
                let retained_end = region_end.min(end);
                if start >= retained_end {
                    continue;
                }
                regions.push(ResourceRegion {
                    offset: start - offset,
                    length: retained_end - start,
                    peer: region.peer,
                    stable: region.stable,
                    external: region.external.clone(),
                    atomic: region.atomic.clone(),
                    reach: region.reach.intersection(permitted_reach),
                });
            }
            validate_resource_profile(ResourceProfile { regions }, length)
        }
    }
}

pub(crate) mod resource_profile_validation {
    use crate::access_fields::diagnostic::reject_when;
    use crate::plan_policy::normalized_identities::non_authoritative_resource_profile_compatibility_fingerprint;
    use crate::{
        AccessPlanDiagnostic, AtomicCapability, ExternalCapability, ExternalReadBehavior,
        PeerWritability, ResourceProfile, ResourceRegion, TransferRule, ValidatedResourceProfile,
    };

    pub fn validate_resource_profile(
        mut profile: ResourceProfile,
        length: u64,
    ) -> Result<ValidatedResourceProfile, AccessPlanDiagnostic> {
        if !profile
            .regions
            .is_sorted_by_key(|region| (region.offset, region.length))
        {
            profile
                .regions
                .sort_by_key(|region| (region.offset, region.length));
        }
        let mut normalized: Vec<ResourceRegion> = Vec::with_capacity(profile.regions.len());
        for mut region in profile.regions {
            reject_when! { region.length == 0 => "resource-profile region cannot be empty" }
            let end = region.offset.checked_add(region.length).ok_or_else(|| {
                AccessPlanDiagnostic("resource-profile region range overflows".into())
            })?;
            if end > length {
                return Err(AccessPlanDiagnostic(
                    format!(
                        "resource-profile region {}..{end} exceeds {length}-byte profile",
                        region.offset
                    )
                    .into(),
                ));
            }
            normalize_external_capability(&mut region.external)?;
            normalize_atomic_capability(&mut region.atomic)?;
            if region.peer == PeerWritability::HostileShared && region.stable.any() {
                return Err(AccessPlanDiagnostic(format!(
                    "resource-profile region {}..{end} supplies stable access over hostile-shared memory",
                    region.offset
                ).into()));
            }
            if !region.stable.any() && !region.external.any() && !region.atomic.any() {
                return Err(AccessPlanDiagnostic(
                    format!(
                        "resource-profile region {}..{end} supplies no operation",
                        region.offset
                    )
                    .into(),
                ));
            }
            if let Some(previous) = normalized.last_mut() {
                let previous_end =
                    previous
                        .offset
                        .checked_add(previous.length)
                        .ok_or_else(|| {
                            AccessPlanDiagnostic("resource-profile region range overflows".into())
                        })?;
                if region.offset < previous_end {
                    return Err(AccessPlanDiagnostic(
                        format!(
                            "resource-profile regions {}..{} and {}..{end} overlap",
                            previous.offset, previous_end, region.offset
                        )
                        .into(),
                    ));
                }
                // Coalesce adjacent regions with identical capabilities and reach so profile
                // fingerprints and lookups are invariant to how uniform ranges were split.
                if region.offset == previous_end
                    && previous.peer == region.peer
                    && previous.stable == region.stable
                    && previous.external == region.external
                    && previous.atomic == region.atomic
                    && previous.reach == region.reach
                {
                    previous.length =
                        previous.length.checked_add(region.length).ok_or_else(|| {
                            AccessPlanDiagnostic(
                                "merged resource-profile region length overflows".into(),
                            )
                        })?;
                    continue;
                }
            }
            normalized.push(region);
        }
        let identity =
            non_authoritative_resource_profile_compatibility_fingerprint(length, &normalized);
        Ok(ValidatedResourceProfile {
            identity,
            length,
            regions: normalized,
        })
    }

    fn normalize_external_capability(
        capability: &mut ExternalCapability,
    ) -> Result<(), AccessPlanDiagnostic> {
        let ExternalCapability::Access {
            read,
            write,
            transfers,
        } = capability
        else {
            return Ok(());
        };
        if *read == ExternalReadBehavior::None && !*write {
            return Err(AccessPlanDiagnostic(
                "external capability supplies no operation; use None".into(),
            ));
        }
        normalize_transfer_rules(transfers)?;
        reject_when! {
            transfers.is_empty() => "external capability must list at least one transfer rule",
        }
        Ok(())
    }

    fn normalize_atomic_capability(
        capability: &mut AtomicCapability,
    ) -> Result<(), AccessPlanDiagnostic> {
        let AtomicCapability::Access { transfers } = capability else {
            return Ok(());
        };
        if !transfers.is_sorted_by_key(|rule| rule.transfer.width_bits) {
            transfers.sort_by_key(|rule| rule.transfer.width_bits);
        }
        let mut prior_width = None;
        for rule in transfers.iter() {
            validate_transfer_rule(rule.transfer)?;
            if !rule.operations.any() {
                return Err(AccessPlanDiagnostic(
                    format!(
                        "atomic {}-bit transfer supplies no operation",
                        rule.transfer.width_bits
                    )
                    .into(),
                ));
            }
            if prior_width.replace(rule.transfer.width_bits) == Some(rule.transfer.width_bits) {
                return Err(AccessPlanDiagnostic(
                    format!(
                        "atomic capability repeats {}-bit transfer width",
                        rule.transfer.width_bits
                    )
                    .into(),
                ));
            }
        }
        reject_when! {
            transfers.is_empty() => "atomic capability must list at least one transfer rule",
        }
        Ok(())
    }

    fn normalize_transfer_rules(
        transfers: &mut [TransferRule],
    ) -> Result<(), AccessPlanDiagnostic> {
        if !transfers.is_sorted_by_key(|rule| rule.width_bits) {
            transfers.sort_by_key(|rule| rule.width_bits);
        }
        let mut prior_width = None;
        for rule in transfers.iter().copied() {
            validate_transfer_rule(rule)?;
            if prior_width.replace(rule.width_bits) == Some(rule.width_bits) {
                return Err(AccessPlanDiagnostic(
                    format!(
                        "external capability repeats {}-bit transfer width",
                        rule.width_bits
                    )
                    .into(),
                ));
            }
        }
        Ok(())
    }

    fn validate_transfer_rule(rule: TransferRule) -> Result<(), AccessPlanDiagnostic> {
        if rule.width_bits == 0 || rule.width_bits > 128 || !rule.width_bits.is_multiple_of(8) {
            return Err(AccessPlanDiagnostic(
                format!(
                    "resource transfer width {} is not a supported whole-byte width in 8..=128",
                    rule.width_bits
                )
                .into(),
            ));
        }
        if rule.alignment_bytes == 0 || !rule.alignment_bytes.is_power_of_two() {
            return Err(AccessPlanDiagnostic(
                format!(
                    "resource transfer alignment {} is not a positive power of two",
                    rule.alignment_bytes
                )
                .into(),
            ));
        }
        Ok(())
    }
}

pub(crate) mod run_relocation {
    use crate::{
        AccessPlanDiagnostic, InitializationResourceCompatibility, ValidatedPlacement,
        ValidatedResourceProfile, require_stable_region_supply, validate_initialization_resources,
    };

    pub fn validate_run_relocation_resources(
        plan: &ValidatedPlacement,
        count: u64,
        destination_base: u64,
        source: &ValidatedResourceProfile,
        destination: &ValidatedResourceProfile,
    ) -> Result<Option<InitializationResourceCompatibility>, AccessPlanDiagnostic> {
        let footprint = plan.layout().size.ok_or_else(|| {
            AccessPlanDiagnostic("run relocation requires a fixed cell footprint".into())
        })?;
        let occupied = count.checked_mul(footprint).ok_or_else(|| {
            AccessPlanDiagnostic("run relocation occupied byte length overflows".into())
        })?;
        if source.length() != occupied || destination.length() != occupied {
            return Err(AccessPlanDiagnostic(
                "run relocation requires two exact occupied-length windows".into(),
            ));
        }
        destination_base.checked_add(occupied).ok_or_else(|| {
            AccessPlanDiagnostic("run relocation destination address range overflows".into())
        })?;
        require_stable_region_supply(
            source,
            0,
            occupied,
            true,
            false,
            plan.reach(),
            "run relocation source",
        )?;
        require_stable_region_supply(
            destination,
            0,
            occupied,
            false,
            true,
            plan.reach(),
            "run relocation destination",
        )?;
        if count == 0 {
            return Ok(None);
        }

        // Instead of validating all `count` cells, check cells 0, 1, `count - 1`, and a small
        // window around every destination region boundary: interior cells within a uniform
        // region share identical supply and periodic alignment.
        let mut cells = vec![0];
        if count > 1 {
            cells.push(1);
            cells.push(count - 1);
        }
        if let Some(footprint) = std::num::NonZeroU64::new(footprint) {
            for region in destination.regions() {
                let region_end = region.offset.checked_add(region.length).ok_or_else(|| {
                    AccessPlanDiagnostic("run relocation destination region overflows".into())
                })?;
                for boundary in [region.offset, region_end] {
                    let cell = boundary / footprint;
                    if cell > 0 && cell - 1 < count {
                        cells.push(cell - 1);
                    }
                    if cell < count {
                        cells.push(cell);
                    }
                    for distance in [1, 2] {
                        if let Some(next) = cell.checked_add(distance).filter(|next| *next < count)
                        {
                            cells.push(next);
                        }
                    }
                }
            }
        } else {
            cells.truncate(1);
        }
        let mut needs_sort = false;
        let mut needs_dedup = false;
        for pair in cells.windows(2) {
            match pair[0].cmp(&pair[1]) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => needs_dedup = true,
                std::cmp::Ordering::Greater => {
                    needs_sort = true;
                    needs_dedup = true;
                    break;
                }
            }
        }
        if needs_sort {
            cells.sort_unstable();
        }
        if needs_dedup {
            cells.dedup();
        }
        let mut first = None;
        for cell in cells {
            let offset = cell.checked_mul(footprint).ok_or_else(|| {
                AccessPlanDiagnostic("run relocation cell byte offset overflows".into())
            })?;
            let cell_address = destination_base.checked_add(offset).ok_or_else(|| {
                AccessPlanDiagnostic("run relocation destination cell address overflows".into())
            })?;
            let profile = destination.restrict(offset, footprint, plan.reach())?;
            let compatibility = validate_initialization_resources(plan, &profile)?;
            if !compatibility
                .placement()
                .base_congruence()
                .admits(cell_address)
            {
                return Err(AccessPlanDiagnostic(
                    format!("run relocation destination cell {cell} violates placement alignment",)
                        .into(),
                ));
            }
            if cell == 0 {
                first = Some(compatibility);
            }
        }
        Ok(first)
    }
}
