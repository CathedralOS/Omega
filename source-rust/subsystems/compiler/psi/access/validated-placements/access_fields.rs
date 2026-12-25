// Per-field access decisions (`AccessFields`), logical bit extents, byte footprints, and sealed `ValidatedAccessFields` descriptors.

pub(crate) mod diagnostic {
    macro_rules! reject_when {
        ($($condition:expr => $message:expr),+ $(,)?) => {
            $(
                if $condition {
                    return Err(AccessPlanDiagnostic($message.into()));
                }
            )+
        };
    }

    pub(crate) use reject_when;
}

use self::diagnostic::reject_when;
use crate::plan_policy::normalized_identities::authoritative_access_layout_commitment;
use crate::{
    AccessExposure, AccessPermissions, AccessPlanDiagnostic, ExternalRead, FieldAccess,
    ObservationModel,
};
use layout_plans::{LayoutPlanReport, normalized_layout_plan_report_fingerprint};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub(crate) struct AccessLayoutCommitment(pub(crate) [u8; 32]);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct AccessFieldKey {
    pub(crate) layout_report_fingerprint: u64,
    pub(crate) layout_commitment: AccessLayoutCommitment,
    pub(crate) slot: u32,
}

impl AccessFieldKey {
    pub const fn slot(self) -> u32 {
        self.slot
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, record_storage::Record)]
pub struct AccessFieldEntry {
    pub(crate) key: AccessFieldKey,
    pub(crate) field: std::sync::Arc<str>,
    pub(crate) access: FieldAccess,
}

impl AccessFieldEntry {
    pub const fn key(&self) -> AccessFieldKey {
        self.key
    }

    pub fn field(&self) -> &str {
        &self.field
    }

    pub const fn access(&self) -> &FieldAccess {
        &self.access
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct AccessFields {
    pub(crate) layout_report_fingerprint: u64,
    pub(crate) layout_commitment: AccessLayoutCommitment,
    pub(crate) retained_layout: LayoutPlanReport,
    pub(crate) entries: Vec<AccessFieldEntry>,
}

// Omits `retained_layout` because `layout_report_fingerprint` and `layout_commitment` already
// commit to the layout structure.
impl std::hash::Hash for AccessFields {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&self.layout_report_fingerprint, state);
        std::hash::Hash::hash(&self.layout_commitment, state);
        std::hash::Hash::hash(&self.entries, state);
    }
}

impl AccessFields {
    pub fn inaccessible(layout: &LayoutPlanReport) -> Result<Self, AccessPlanDiagnostic> {
        let layout_report_fingerprint = normalized_layout_plan_report_fingerprint(layout);
        let layout_commitment = authoritative_access_layout_commitment(layout);
        let mut canonical_fields: Vec<(CanonicalFieldIdentity<'_>, &str)> =
            Vec::with_capacity(layout.entries.len());
        let mut has_numbered = false;
        let mut strictly_sorted = true;
        let mut non_decreasing = true;
        for entry in &layout.entries {
            reject_when! { entry.field.is_empty() => "layout field name cannot be empty" }
            let field_name = entry.field.as_ref();
            let identity = match entry.member_identity {
                Some(identity) => {
                    has_numbered = true;
                    CanonicalFieldIdentity::Numbered(identity)
                }
                None => CanonicalFieldIdentity::Positional(field_name),
            };
            if let Some((prior_identity, _)) = canonical_fields.last() {
                match prior_identity.cmp(&identity) {
                    std::cmp::Ordering::Less => {}
                    std::cmp::Ordering::Equal => strictly_sorted = false,
                    std::cmp::Ordering::Greater => {
                        strictly_sorted = false;
                        non_decreasing = false;
                    }
                }
            }
            canonical_fields.push((identity, field_name));
        }
        if !strictly_sorted && canonical_fields.len() > 1 {
            if !non_decreasing {
                canonical_fields.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            }
            let mut unique_len = 0usize;
            for entry_index in 0..canonical_fields.len() {
                let (identity, field_name) = canonical_fields[entry_index];
                if unique_len > 0 && canonical_fields[unique_len - 1].0 == identity {
                    let prior = canonical_fields[unique_len - 1].1;
                    if prior != field_name {
                        return Err(AccessPlanDiagnostic(
                            format!(
                                "layout field identity names both `{prior}` and `{field_name}`"
                            )
                            .into(),
                        ));
                    }
                } else {
                    canonical_fields[unique_len] = (identity, field_name);
                    unique_len += 1;
                }
            }
            canonical_fields.truncate(unique_len);
        }

        // Positional entries always map a field name to `Positional(name)`, so a
        // name-to-identity conflict is only possible when numbered identities exist.
        // Duplicate fragments with identical identities were already verified and
        // compacted into `canonical_fields`, so checking conflicts over the
        // deduplicated slice covers every distinct `(field_name, identity)` pair.
        if has_numbered && canonical_fields.len() > 1 {
            let mut names_non_decreasing = true;
            let mut first_adjacent_conflict = None;
            for pair in canonical_fields.windows(2) {
                let (prior_id, prior_name) = pair[0];
                let (next_id, next_name) = pair[1];
                match prior_name.cmp(next_name) {
                    std::cmp::Ordering::Less => {}
                    std::cmp::Ordering::Equal => {
                        if first_adjacent_conflict.is_none() && prior_id != next_id {
                            first_adjacent_conflict = Some((prior_id, next_id, next_name));
                        }
                    }
                    std::cmp::Ordering::Greater => {
                        names_non_decreasing = false;
                        break;
                    }
                }
            }
            if names_non_decreasing {
                if let Some((prior_id, next_id, next_name)) = first_adjacent_conflict {
                    return Err(AccessPlanDiagnostic(
                        format!(
                            "layout field `{next_name}` identifies both {} and {}",
                            canonical_field_identity_label(&prior_id),
                            canonical_field_identity_label(&next_id),
                        )
                        .into(),
                    ));
                }
            } else {
                let mut presentation_identities: Vec<(&str, CanonicalFieldIdentity<'_>)> =
                    canonical_fields
                        .iter()
                        .map(|&(identity, field_name)| (field_name, identity))
                        .collect();
                if presentation_identities.len() > 1
                    && !presentation_identities.is_sorted_by_key(|&(name, _)| name)
                {
                    presentation_identities.sort_unstable_by(|left, right| left.0.cmp(right.0));
                }
                for pair in presentation_identities.windows(2) {
                    let (prior_name, prior_id) = pair[0];
                    let (next_name, next_id) = pair[1];
                    if prior_name == next_name && prior_id != next_id {
                        return Err(AccessPlanDiagnostic(
                            format!(
                                "layout field `{next_name}` identifies both {} and {}",
                                canonical_field_identity_label(&prior_id),
                                canonical_field_identity_label(&next_id),
                            )
                            .into(),
                        ));
                    }
                }
            }
        }
        let entries = canonical_fields
            .into_iter()
            .enumerate()
            .map(|(slot, (_, field))| {
                let slot = u32::try_from(slot).map_err(|_| {
                    AccessPlanDiagnostic("layout has more than u32::MAX schema fields".into())
                })?;
                Ok(AccessFieldEntry {
                    key: AccessFieldKey {
                        layout_report_fingerprint,
                        layout_commitment,
                        slot,
                    },
                    field: std::sync::Arc::from(field),
                    access: FieldAccess::Inaccessible,
                })
            })
            .collect::<Result<Vec<_>, AccessPlanDiagnostic>>()?;
        Ok(Self {
            layout_report_fingerprint,
            layout_commitment,
            retained_layout: layout.clone(),
            entries,
        })
    }

    pub const fn layout_report_fingerprint(&self) -> u64 {
        self.layout_report_fingerprint
    }

    pub fn entries(&self) -> &[AccessFieldEntry] {
        &self.entries
    }

    pub fn key_at(&self, slot: usize) -> Option<AccessFieldKey> {
        self.entries.get(slot).map(AccessFieldEntry::key)
    }

    pub fn set(
        &mut self,
        key: AccessFieldKey,
        access: FieldAccess,
    ) -> Result<(), AccessPlanDiagnostic> {
        if key.layout_report_fingerprint != self.layout_report_fingerprint
            || key.layout_commitment != self.layout_commitment
        {
            return Err(AccessPlanDiagnostic(
                "access field key belongs to a different validated layout".into(),
            ));
        }
        let entry = self.entries.get_mut(key.slot as usize).ok_or_else(|| {
            AccessPlanDiagnostic("access field key is outside the schema cardinality".into())
        })?;
        reject_when! { entry.key != key => "access field key does not identify this schema slot" }
        entry.access = access;
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum CanonicalFieldIdentity<'a> {
    Numbered(u64),
    Positional(&'a str),
}

fn canonical_field_identity_label(identity: &CanonicalFieldIdentity<'_>) -> String {
    match identity {
        CanonicalFieldIdentity::Numbered(identity) => {
            format!("stable member identity #{identity}")
        }
        CanonicalFieldIdentity::Positional(field) => {
            format!("positional field identity `{field}`")
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AccessFieldsId(pub(crate) u64);

impl record_storage::Record for AccessFieldsId {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.0, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let value = u64::read(input)?;
        if value == 0 {
            return Err(input.error("access fields compatibility fingerprint cannot be zero"));
        }
        Ok(Self(value))
    }
}

impl AccessFieldsId {
    pub const fn compatibility_fingerprint(self) -> u64 {
        self.0
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct FieldAccessDescriptor {
    pub(crate) key: AccessFieldKey,
    pub(crate) field: std::sync::Arc<str>,
    pub(crate) container_byte_offset: u64,
    pub(crate) transfer_width_bits: u16,
    pub(crate) logical_extent: LogicalFieldExtent,
    pub(crate) effect_footprint: RelativeEffectFootprint,
    pub(crate) observation: ObservationModel,
    pub(crate) permissions: AccessPermissions,
    pub(crate) exposure: AccessExposure,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct LogicalFieldExtent {
    pub(crate) fragments: Vec<LogicalFieldFragment>,
}

impl LogicalFieldExtent {
    pub fn fragments(&self) -> &[LogicalFieldFragment] {
        &self.fragments
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LogicalFieldFragment {
    pub(crate) layout_bit_offset: u64,
    pub(crate) source_bit_offset: u64,
    pub(crate) width_bits: u64,
}

impl record_storage::Record for LogicalFieldFragment {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.layout_bit_offset, output)?;
        record_storage::Record::write(&self.source_bit_offset, output)?;
        record_storage::Record::write(&self.width_bits, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let layout_bit_offset: u64 = record_storage::Record::read(input)?;
        let source_bit_offset: u64 = record_storage::Record::read(input)?;
        let width_bits: u64 = record_storage::Record::read(input)?;
        if width_bits == 0 {
            return Err(input.error("logical field fragment width cannot be zero"));
        }
        let last_delta = width_bits - 1;
        layout_bit_offset
            .checked_add(last_delta)
            .ok_or_else(|| input.error("logical field fragment layout bit range overflows"))?;
        source_bit_offset
            .checked_add(last_delta)
            .ok_or_else(|| input.error("logical field fragment source bit range overflows"))?;
        Ok(Self {
            layout_bit_offset,
            source_bit_offset,
            width_bits,
        })
    }
}

impl LogicalFieldFragment {
    pub(crate) fn from_layout_placement(
        container_byte_offset: u64,
        destination_lsb: u64,
        source_bit_offset: u64,
        width_bits: u64,
    ) -> Option<Self> {
        if width_bits == 0 {
            return None;
        }
        let layout_bit_offset = container_byte_offset
            .checked_mul(8)?
            .checked_add(destination_lsb)?;
        let last_delta = width_bits - 1;
        // A fragment may include the final bit without a representable one-past-the-end offset.
        layout_bit_offset.checked_add(last_delta)?;
        source_bit_offset.checked_add(last_delta)?;
        Some(Self {
            layout_bit_offset,
            source_bit_offset,
            width_bits,
        })
    }

    pub const fn layout_bit_offset(self) -> u64 {
        self.layout_bit_offset
    }

    pub const fn source_bit_offset(self) -> u64 {
        self.source_bit_offset
    }

    pub const fn width_bits(self) -> u64 {
        self.width_bits
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ByteFootprint<const ABSOLUTE: bool> {
    pub(crate) start: u64,
    pub(crate) length_bytes: u64,
}

pub type RelativeEffectFootprint = ByteFootprint<false>;
pub type EffectFootprint = ByteFootprint<true>;

impl<const ABSOLUTE: bool> ByteFootprint<ABSOLUTE> {
    pub(crate) const fn new(start: u64, length_bytes: u64) -> Self {
        Self {
            start,
            length_bytes,
        }
    }

    pub const fn length_bytes(self) -> u64 {
        self.length_bytes
    }

    pub const fn end(self) -> u64 {
        self.start.saturating_add(self.length_bytes)
    }

    pub const fn overlaps(self, other: Self) -> bool {
        self.start < other.end() && other.start < self.end()
    }
}

impl RelativeEffectFootprint {
    pub const fn byte_offset(self) -> u64 {
        self.start
    }
}

impl record_storage::Record for RelativeEffectFootprint {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.start, output)?;
        record_storage::Record::write(&self.length_bytes, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let start: u64 = record_storage::Record::read(input)?;
        let length_bytes: u64 = record_storage::Record::read(input)?;
        start
            .checked_add(length_bytes)
            .ok_or_else(|| input.error("relative effect footprint byte range overflows"))?;
        Ok(Self {
            start,
            length_bytes,
        })
    }
}

impl EffectFootprint {
    pub const fn address(self) -> u64 {
        self.start
    }
}

impl FieldAccessDescriptor {
    pub const fn key(&self) -> AccessFieldKey {
        self.key
    }

    pub fn field(&self) -> &str {
        &self.field
    }

    pub const fn container_byte_offset(&self) -> u64 {
        self.container_byte_offset
    }

    pub const fn transfer_width_bits(&self) -> u16 {
        self.transfer_width_bits
    }

    pub const fn logical_extent(&self) -> &LogicalFieldExtent {
        &self.logical_extent
    }

    pub const fn effect_footprint(&self) -> RelativeEffectFootprint {
        self.effect_footprint
    }

    pub const fn observation(&self) -> ObservationModel {
        self.observation
    }

    pub const fn permissions(&self) -> AccessPermissions {
        self.permissions
    }

    pub const fn exposure(&self) -> AccessExposure {
        self.exposure
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedAccessFields {
    pub(crate) identity: AccessFieldsId,
    pub(crate) layout_report_fingerprint: u64,
    pub(crate) layout_commitment: AccessLayoutCommitment,
    pub(crate) plan: AccessFields,
    pub(crate) fields: Vec<FieldAccessDescriptor>,
    pub(crate) field_regions: Vec<FieldRegion>,
    pub(crate) layout_size_bytes: u64,
}

// Re-validate restored `ValidatedAccessFields` against its carried layout and field plan so
// deserializing untrusted bytes cannot forge sealed descriptors, footprints, or fingerprints.
impl record_storage::Record for ValidatedAccessFields {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.identity, output)?;
        record_storage::Record::write(&self.layout_report_fingerprint, output)?;
        record_storage::Record::write(&self.layout_commitment, output)?;
        record_storage::Record::write(&self.plan, output)?;
        record_storage::Record::write(&self.fields, output)?;
        record_storage::Record::write(&self.field_regions, output)?;
        record_storage::Record::write(&self.layout_size_bytes, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let decoded = Self {
            identity: record_storage::Record::read(input)?,
            layout_report_fingerprint: record_storage::Record::read(input)?,
            layout_commitment: record_storage::Record::read(input)?,
            plan: record_storage::Record::read(input)?,
            fields: record_storage::Record::read(input)?,
            field_regions: record_storage::Record::read(input)?,
            layout_size_bytes: record_storage::Record::read(input)?,
        };
        let layout = decoded.plan.retained_layout.clone();
        let revalidated = crate::validate_access_fields(decoded.plan.clone(), &layout)
            .map_err(|reason| input.error(reason.to_string()))?;
        if revalidated != decoded {
            return Err(input
                .error("deserialized validated access fields differ from canonical revalidation"));
        }
        Ok(revalidated)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct FieldRegion {
    pub(crate) key: AccessFieldKey,
    pub(crate) field: std::sync::Arc<str>,
    pub(crate) byte_offset: u64,
    pub(crate) byte_length: u64,
    pub(crate) byte_alignment: u64,
    pub(crate) transfer_width_bits: u16,
    pub(crate) observation: ObservationModel,
    pub(crate) permissions: AccessPermissions,
    pub(crate) exposure: AccessExposure,
}

impl FieldRegion {
    pub const fn key(&self) -> AccessFieldKey {
        self.key
    }
    pub fn field(&self) -> &str {
        &self.field
    }
    pub const fn byte_offset(&self) -> u64 {
        self.byte_offset
    }
    pub const fn byte_length(&self) -> u64 {
        self.byte_length
    }
    pub const fn byte_alignment(&self) -> u64 {
        self.byte_alignment
    }
    pub const fn observation(&self) -> ObservationModel {
        self.observation
    }
    pub const fn transfer_width_bits(&self) -> u16 {
        self.transfer_width_bits
    }
    pub const fn permissions(&self) -> AccessPermissions {
        self.permissions
    }
    pub fn scalar_access(&self) -> FieldAccess {
        match self.observation {
            ObservationModel::Stable => FieldAccess::Stable {
                transfer_width_bits: self.transfer_width_bits,
                operations: self.permissions.ordinary(),
                exposure: self.exposure,
            },
            ObservationModel::External => FieldAccess::External {
                transfer_width_bits: self.transfer_width_bits,
                read: if self.permissions.take {
                    ExternalRead::Take
                } else if self.permissions.read {
                    ExternalRead::Read
                } else {
                    ExternalRead::None
                },
                write: self.permissions.write,
                exposure: self.exposure,
            },
            ObservationModel::Atomic => FieldAccess::Atomic {
                transfer_width_bits: self.transfer_width_bits,
                operations: self.permissions.atomic,
                exposure: self.exposure,
            },
        }
    }
    pub const fn exposure(&self) -> AccessExposure {
        self.exposure
    }
}

impl ValidatedAccessFields {
    pub const fn identity(&self) -> AccessFieldsId {
        self.identity
    }

    pub const fn layout_report_fingerprint(&self) -> u64 {
        self.layout_report_fingerprint
    }

    pub const fn plan(&self) -> &AccessFields {
        &self.plan
    }

    pub fn field(&self, key: AccessFieldKey) -> Option<&AccessFieldEntry> {
        if key.layout_report_fingerprint != self.layout_report_fingerprint
            || key.layout_commitment != self.layout_commitment
        {
            return None;
        }
        self.plan
            .entries
            .get(key.slot as usize)
            .filter(|entry| entry.key == key)
    }

    // Checks endpoints and direct `key.slot` indexing before binary-searching the interior,
    // falling back to a linear scan if descriptor slots are non-dense.
    pub fn field_descriptor(&self, key: AccessFieldKey) -> Option<&FieldAccessDescriptor> {
        if key.layout_report_fingerprint != self.layout_report_fingerprint
            || key.layout_commitment != self.layout_commitment
        {
            return None;
        }
        let first = self.fields.first()?;
        if first.key == key {
            return Some(first);
        }
        if self.fields.len() == 1 {
            return None;
        }
        let last_index = self.fields.len() - 1;
        let last = &self.fields[last_index];
        if last.key == key {
            return Some(last);
        }
        if last_index <= 1 {
            return None;
        }
        if let Some(entry) = self.fields.get(key.slot as usize)
            && entry.key == key
        {
            return Some(entry);
        }
        let interior = &self.fields[1..last_index];
        interior
            .binary_search_by_key(&key.slot, |entry| entry.key.slot)
            .ok()
            .map(|index| &interior[index])
            .filter(|entry| entry.key == key)
            .or_else(|| interior.iter().find(|entry| entry.key == key))
    }

    pub fn field_descriptors(&self) -> &[FieldAccessDescriptor] {
        &self.fields
    }

    pub fn field_region(&self, key: AccessFieldKey) -> Option<&FieldRegion> {
        self.field(key)?;
        let first = self.field_regions.first()?;
        if first.key == key {
            return Some(first);
        }
        if self.field_regions.len() == 1 {
            return None;
        }
        let last_index = self.field_regions.len() - 1;
        let last = &self.field_regions[last_index];
        if last.key == key {
            return Some(last);
        }
        if last_index <= 1 {
            return None;
        }
        if let Some(region) = self.field_regions.get(key.slot as usize)
            && region.key == key
        {
            return Some(region);
        }
        let interior = &self.field_regions[1..last_index];
        interior
            .binary_search_by_key(&key.slot, |region| region.key.slot)
            .ok()
            .map(|index| &interior[index])
            .filter(|region| region.key == key)
            .or_else(|| interior.iter().find(|region| region.key == key))
    }

    pub fn field_regions(&self) -> &[FieldRegion] {
        &self.field_regions
    }

    pub const fn layout_size_bytes(&self) -> u64 {
        self.layout_size_bytes
    }

    // Verifies the projected leaf matches the region's exact power-of-two byte transfer width
    // (1..=16 bytes), stays in bounds, and aligns with both the region start and `byte_alignment`.
    pub fn validate_region_projection(
        &self,
        key: AccessFieldKey,
        byte_offset: u64,
        transfer_width_bits: u16,
    ) -> Result<FieldAccessDescriptor, AccessPlanDiagnostic> {
        let region = self.field_region(key).ok_or_else(|| {
            AccessPlanDiagnostic(
                "projected field key does not name a repeated region in this plan".into(),
            )
        })?;
        let length_bytes = u64::from(transfer_width_bits / 8);
        let region_end = region.byte_offset.checked_add(region.byte_length);
        if transfer_width_bits != region.transfer_width_bits
            || transfer_width_bits == 0
            || transfer_width_bits > 128
            || !transfer_width_bits.is_multiple_of(8)
            || !length_bytes.is_power_of_two()
            || byte_offset < region.byte_offset
            || region_end.is_none_or(|region_end| {
                byte_offset
                    .checked_add(length_bytes)
                    .is_none_or(|end| end > region_end)
            })
            || !(byte_offset - region.byte_offset).is_multiple_of(length_bytes)
            || region.byte_alignment % length_bytes != 0
        {
            return Err(AccessPlanDiagnostic(
                "projection exceeds its parent region, exact leaf width or alignment".into(),
            ));
        }
        let fragment = LogicalFieldFragment::from_layout_placement(
            byte_offset,
            0,
            0,
            u64::from(transfer_width_bits),
        )
        .ok_or_else(|| AccessPlanDiagnostic("region projection bit offset overflows".into()))?;
        let descriptor = FieldAccessDescriptor {
            key,
            field: region.field.clone(),
            container_byte_offset: byte_offset,
            transfer_width_bits,
            logical_extent: LogicalFieldExtent {
                fragments: vec![fragment],
            },
            effect_footprint: RelativeEffectFootprint::new(byte_offset, length_bytes),
            observation: region.observation,
            permissions: region.permissions,
            exposure: region.exposure,
        };
        Ok(descriptor)
    }
}
