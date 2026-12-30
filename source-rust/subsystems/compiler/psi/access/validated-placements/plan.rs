// Descriptive `AccessPlan` normalization, sealed `ValidatedPlacement` wrapper, and round-trippable `PlacementSnapshot`.

use crate::validate_placement;
use crate::{AccessFields, AccessPlanDiagnostic, BoundaryReach, ValidatedAccessFields};
use layout_plans::LayoutPlanReport;

/// Rules describe who may use a value. Layout and storage are checked
/// separately; these descriptions alone grant no access permission.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AccessPlan<
    Region = schema_reflection::SchemaNodeHandle,
    Caller = schema_reflection::CallableDescription,
> {
    pub schema: schema_reflection::SemanticSchemaGraph,
    /// None adds no restriction; Some(empty) explicitly admits nobody.
    pub issuance: Option<Vec<Caller>>,
    /// Rows intersect and their coordinates belong to `schema`. An absent
    /// row adds no restriction; an empty caller list denies that region.
    pub readers: Vec<(Region, Vec<Caller>)>,
    pub writers: Vec<(Region, Vec<Caller>)>,
    /// Whole-subject consumer allowlists (intersecting). Absent adds no
    /// restriction; an empty inner list denies all dismantling/retirement.
    pub consumers: Vec<Vec<Caller>>,
    /// Optional single automatic scope-exit cleanup callable. Must be
    /// permitted by every `consumers` row (and requires at least one row).
    pub auto_cleanup: Option<Caller>,
    /// Only authored demands appear here. Missing rows do not manufacture
    /// Inaccessible, Stable, External or Atomic supply.
    pub observations: Vec<(
        Region,
        Option<(crate::ObservationDemand, crate::AccessExposure)>,
    )>,
    pub reach: BoundaryReach,
}

impl<Region, Caller> AccessPlan<Region, Caller> {
    /// Rules for using an issued value remain attached to it. Issuer choice
    /// and consumer allowlists alone place no restriction on ordinary reads,
    /// writes, observations, or boundary reach.
    pub fn has_operation_rules(&self) -> bool {
        !self.readers.is_empty()
            || !self.writers.is_empty()
            || !self.observations.is_empty()
            || self.reach.services().len() != 0
    }

    /// True when the access plan restricts whole-subject consumption or
    /// selects automatic cleanup.
    pub fn has_consumer_rules(&self) -> bool {
        !self.consumers.is_empty() || self.auto_cleanup.is_some()
    }

    /// Inaccessible fields demand no transfer. Every other observation must
    /// be checked against the operations supported by its actual backing.
    pub fn requires_observation_backing(&self) -> bool {
        self.observations.iter().any(|(_, demand)| demand.is_some())
    }

    /// Replace descriptions with the exact fields and functions they name.
    /// Keep every rule: later rules must not override earlier restrictions or
    /// discard the independent issuer, caller, consumer, cleanup, observation
    /// and reach choices.
    pub fn try_bind<BoundRegion, BoundCaller, Error>(
        self,
        mut region: impl FnMut(Region) -> Result<BoundRegion, Error>,
        mut caller: impl FnMut(Caller) -> Result<BoundCaller, Error>,
    ) -> Result<AccessPlan<BoundRegion, BoundCaller>, Error> {
        let mut callers = |values: Vec<Caller>| {
            values
                .into_iter()
                .map(&mut caller)
                .collect::<Result<Vec<_>, Error>>()
        };
        let issuance = self.issuance.map(&mut callers).transpose()?;
        let mut rules = |rows: Vec<(Region, Vec<Caller>)>| {
            rows.into_iter()
                .map(|(coordinate, allowed)| Ok((region(coordinate)?, callers(allowed)?)))
                .collect::<Result<Vec<_>, Error>>()
        };
        let readers = rules(self.readers)?;
        let writers = rules(self.writers)?;
        let consumers = self
            .consumers
            .into_iter()
            .map(&mut callers)
            .collect::<Result<Vec<_>, Error>>()?;
        let auto_cleanup = self.auto_cleanup.map(&mut caller).transpose()?;
        let observations = self
            .observations
            .into_iter()
            .map(|(coordinate, observation)| Ok((region(coordinate)?, observation)))
            .collect::<Result<Vec<_>, Error>>()?;
        Ok(AccessPlan {
            schema: self.schema,
            issuance,
            readers,
            writers,
            consumers,
            auto_cleanup,
            observations,
            reach: self.reach,
        })
    }
}

// A restored compiler snapshot crosses a byte-input boundary. Reapply the
// existing normalization rules before any consumer relies on region handles
// or sorted rows; this does not authenticate a caller or supply backing.
impl record_storage::Record for AccessPlan {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.schema, output)?;
        record_storage::Record::write(&self.issuance, output)?;
        record_storage::Record::write(&self.readers, output)?;
        record_storage::Record::write(&self.writers, output)?;
        record_storage::Record::write(&self.consumers, output)?;
        record_storage::Record::write(&self.auto_cleanup, output)?;
        record_storage::Record::write(&self.observations, output)?;
        record_storage::Record::write(&self.reach, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let plan = Self {
            schema: record_storage::Record::read(input)?,
            issuance: record_storage::Record::read(input)?,
            readers: record_storage::Record::read(input)?,
            writers: record_storage::Record::read(input)?,
            consumers: record_storage::Record::read(input)?,
            auto_cleanup: record_storage::Record::read(input)?,
            observations: record_storage::Record::read(input)?,
            reach: record_storage::Record::read(input)?,
        };
        normalize_access_plan(plan).map_err(|reason| input.error(reason.to_string()))
    }
}

/// Canonicalize descriptive policy data before it is joined to an actual
/// invocation and backing. Keeping independent rows preserves intersection:
/// an empty row denies its region, while an absent row adds no restriction.
pub fn normalize_access_plan(mut plan: AccessPlan) -> Result<AccessPlan, AccessPlanDiagnostic> {
    use schema_reflection::CallableDescription;

    fn callers(values: &mut Vec<CallableDescription>) -> Result<(), AccessPlanDiagnostic> {
        for (_, payload) in values.iter() {
            if payload.iter().any(Vec::is_empty)
                || std::str::from_utf8(&payload[0]).is_err()
                || std::str::from_utf8(&payload[1]).is_err()
            {
                return Err(AccessPlanDiagnostic(
                    "a callable description lost its complete identity or source revision".into(),
                ));
            }
        }
        if values.windows(2).any(|pair| pair[0] >= pair[1]) {
            values.sort_unstable();
            values.dedup();
        }
        Ok(())
    }

    fn find_governed_field(
        fields: &[(
            schema_reflection::SchemaNodeHandle,
            &schema_reflection::FieldDescription,
        )],
        region: schema_reflection::SchemaNodeHandle,
    ) -> Option<usize> {
        let &(first, _) = fields.first()?;
        if region <= first {
            return (region == first).then_some(0);
        }
        // Fast path: when governed field handles are dense from `first`, probe `region - first`
        // in O(1) before falling back to endpoint checks and binary search.
        if let Some(slot) = region.index().checked_sub(first.index())
            && fields
                .get(slot)
                .is_some_and(|&(handle, _)| handle == region)
        {
            return Some(slot);
        }
        let last_index = fields.len() - 1;
        let last = fields[last_index].0;
        if region >= last {
            return (region == last).then_some(last_index);
        }
        if last_index <= 1 {
            return None;
        }
        fields[1..last_index]
            .binary_search_by_key(&region, |(handle, _)| *handle)
            .ok()
            .map(|offset| 1 + offset)
    }

    let fields = plan
        .schema
        .governed_fields()
        .map_err(|message| AccessPlanDiagnostic(message.into()))?;

    if let Some(issuers) = &mut plan.issuance {
        callers(issuers)?;
    }
    for rows in [&mut plan.readers, &mut plan.writers] {
        for (region, allowed) in rows.iter_mut() {
            if *region != plan.schema.root() && find_governed_field(&fields, *region).is_none() {
                return Err(AccessPlanDiagnostic(
                    "a caller rule has no exact semantic subject or field".into(),
                ));
            }
            callers(allowed)?;
        }
        if rows.windows(2).any(|pair| pair[0] >= pair[1]) {
            rows.sort_unstable();
            rows.dedup();
        }
    }
    for allowed in &mut plan.consumers {
        callers(allowed)?;
    }
    if plan.consumers.windows(2).any(|pair| pair[0] >= pair[1]) {
        plan.consumers.sort_unstable();
        plan.consumers.dedup();
    }
    if let Some(cleanup) = &plan.auto_cleanup {
        let mut single = vec![cleanup.clone()];
        callers(&mut single)?;
        if plan.consumers.is_empty()
            || !plan
                .consumers
                .iter()
                .all(|allowed| allowed.binary_search(cleanup).is_ok())
        {
            return Err(AccessPlanDiagnostic(
                "auto_cleanup requires an explicit allow_consumers rule authorizing the cleanup machine"
                    .into(),
            ));
        }
    }
    for (region, demand) in &plan.observations {
        let index = find_governed_field(&fields, *region).ok_or_else(|| {
            AccessPlanDiagnostic("an observation demand has no exact semantic field".into())
        })?;
        let field = fields[index].1;
        if field.erased && demand.is_some_and(|(operations, _)| operations.any()) {
            return Err(AccessPlanDiagnostic(
                "an erased field has no physical observation or operation".into(),
            ));
        }
    }
    if plan.observations.windows(2).any(|pair| pair[0] >= pair[1]) {
        plan.observations.sort_unstable();
        plan.observations.dedup();
    }
    Ok(plan)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PlacementId(pub(crate) u64);

impl record_storage::Record for PlacementId {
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
            return Err(input.error("placement compatibility fingerprint cannot be zero"));
        }
        Ok(Self(value))
    }
}

impl PlacementId {
    pub const fn from_compatibility_fingerprint(fingerprint: u64) -> Option<Self> {
        if fingerprint == 0 {
            None
        } else {
            Some(Self(fingerprint))
        }
    }

    pub const fn compatibility_fingerprint(self) -> u64 {
        self.0
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedPlacement {
    pub(crate) identity: PlacementId,
    pub(crate) content_interpretation:
        access_vocabulary::extent_contracts::ExtentContentInterpretation,
    pub(crate) layout: LayoutPlanReport,
    pub(crate) access: ValidatedAccessFields,
    pub(crate) reach: BoundaryReach,
}

// Re-validate restored `ValidatedPlacement` bytes through `validate_placement` so deserializing
// untrusted records cannot forge sealed identities, SHA-256 commitments, or access descriptors.
impl record_storage::Record for ValidatedPlacement {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        record_storage::Record::write(&self.identity, output)?;
        record_storage::Record::write(&self.content_interpretation, output)?;
        record_storage::Record::write(&self.layout, output)?;
        record_storage::Record::write(&self.access, output)?;
        record_storage::Record::write(&self.reach, output)
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let decoded = Self {
            identity: record_storage::Record::read(input)?,
            content_interpretation: record_storage::Record::read(input)?,
            layout: record_storage::Record::read(input)?,
            access: record_storage::Record::read(input)?,
            reach: record_storage::Record::read(input)?,
        };
        let revalidated = validate_placement(
            decoded.layout.clone(),
            decoded.access.plan.clone(),
            decoded.reach.clone(),
        )
        .map_err(|reason| input.error(reason.to_string()))?;
        if revalidated != decoded {
            return Err(
                input.error("deserialized validated placement differs from canonical revalidation")
            );
        }
        Ok(revalidated)
    }
}

impl ValidatedPlacement {
    pub const fn identity(&self) -> PlacementId {
        self.identity
    }

    pub const fn content_interpretation(
        &self,
    ) -> access_vocabulary::extent_contracts::ExtentContentInterpretation {
        self.content_interpretation
    }

    pub const fn layout(&self) -> &LayoutPlanReport {
        &self.layout
    }

    pub const fn access(&self) -> &ValidatedAccessFields {
        &self.access
    }

    pub const fn reach(&self) -> &BoundaryReach {
        &self.reach
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlacementSnapshot {
    pub layout: LayoutPlanReport,
    pub access: Vec<crate::FieldAccess>,
    pub reach: BoundaryReach,
}

impl ValidatedPlacement {
    pub fn snapshot(&self) -> PlacementSnapshot {
        PlacementSnapshot {
            layout: self.layout.clone(),
            access: self
                .access
                .plan()
                .entries()
                .iter()
                .map(|entry| entry.access().clone())
                .collect(),
            reach: self.reach.clone(),
        }
    }
}

impl PlacementSnapshot {
    // Rebuilds `AccessFields` from `inaccessible(&self.layout)` so every slot key is freshly
    // bound to the layout's fingerprint and commitment rather than trusting snapshot indices.
    pub fn validate(self) -> Result<ValidatedPlacement, AccessPlanDiagnostic> {
        let mut access = AccessFields::inaccessible(&self.layout)?;
        if access.entries().len() != self.access.len() {
            return Err(AccessPlanDiagnostic(
                "placement snapshot access cardinality differs from its exact layout".into(),
            ));
        }
        for (slot, field_access) in self.access.into_iter().enumerate() {
            let key = access.key_at(slot).ok_or_else(|| {
                AccessPlanDiagnostic("placement snapshot lost its canonical access slot".into())
            })?;
            access.set(key, field_access)?;
        }
        validate_placement(self.layout, access, self.reach)
    }
}
