// Support module for component-description: authenticates and parses bounded
// v8 provider-plan commitment preimages without minting a `ProviderPlan` or
// granting execution authority.

use ::wire::digest_encoder::content_identity;
use service_surface::ServiceMembershipSubject;

// @Volatile: `PROVIDER_PLAN_DOMAIN` and the field layout parsed in
// `ProviderPlanInput::read` must stay in lockstep with the v8 provider-plan
// commitment writer in `build-providers`.
const PROVIDER_PLAN_DOMAIN: &[u8] = b"omega.provider-plan.blake3.v8\0";

// Matches `MAX_COMPONENT_DESCRIPTION_BYTES` and `terminal-wire`'s 64 MiB load budget.
const MAX_BYTES: usize = 64 * 1024 * 1024;
const MAX_ROWS: usize = 4096;
const EMPTY_REQUIREMENT_SLOT: u32 = u32::MAX;
const LINEAR_REQUIREMENT_SCAN_LIMIT: usize = 8;

struct RequirementNameIndex {
    slots: Vec<u32>, // Empty for <= LINEAR_REQUIREMENT_SCAN_LIMIT (linear scan); otherwise power-of-two open-addressed FNV-1a table storing entry indices, with EMPTY_REQUIREMENT_SLOT sentinel.
}

impl RequirementNameIndex {
    fn with_expected_len(expected_len: usize) -> Self {
        if expected_len <= LINEAR_REQUIREMENT_SCAN_LIMIT {
            return Self { slots: Vec::new() };
        }
        let slot_count = expected_len.saturating_mul(2).next_power_of_two().max(32);
        Self {
            slots: vec![EMPTY_REQUIREMENT_SLOT; slot_count],
        }
    }

    fn fnv1a(bytes: &[u8]) -> usize {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for &byte in bytes {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        hash as usize
    }

    fn insert_unique<'a, T>(
        &mut self,
        entries: &[T],
        requirement: &'a str,
        mut get_requirement: impl FnMut(&T) -> &'a str,
    ) -> bool {
        if self.slots.is_empty() {
            return !entries
                .iter()
                .any(|entry| get_requirement(entry) == requirement);
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::fnv1a(requirement.as_bytes()) & mask;
        loop {
            let existing = self.slots[slot_index];
            if existing == EMPTY_REQUIREMENT_SLOT {
                self.slots[slot_index] = entries.len() as u32;
                return true;
            }
            if get_requirement(&entries[existing as usize]) == requirement {
                return false;
            }
            slot_index = (slot_index + 1) & mask;
        }
    }
}

enum MethodCoverageSet {
    Inline(u64),         // Zero-allocation bitmask for schemas with <= 64 methods.
    Overflow(Vec<bool>), // Fallback for > 64 methods.
}

impl MethodCoverageSet {
    fn new(method_count: usize) -> Self {
        if method_count <= 64 {
            Self::Inline(0)
        } else {
            Self::Overflow(vec![false; method_count])
        }
    }

    #[inline]
    fn mark(&mut self, method_index: usize) -> bool {
        match self {
            Self::Inline(mask) => {
                let bit = 1u64 << method_index;
                if (*mask & bit) != 0 {
                    false
                } else {
                    *mask |= bit;
                    true
                }
            }
            Self::Overflow(flags) => {
                if flags[method_index] {
                    false
                } else {
                    flags[method_index] = true;
                    true
                }
            }
        }
    }
}

#[derive(Debug)]
pub struct ProviderPlanInput<'a> {
    pub provider: &'a str,
    pub target: &'a str,
    pub provider_package: Option<[u8; 32]>,
    pub origin_package: Option<[u8; 32]>,
    pub rows: Vec<ProviderPlanInputRow<'a>>,
}

#[derive(Debug)]
pub struct ProviderPlanInputRow<'a> {
    pub requirement: &'a str,
    pub declared_requirement: &'a str,
    pub calling_signature: Option<semantic_vocabulary::CallingSignatureId>,
    pub checked_adapter: Option<(&'a str, Option<[u8; 32]>)>,
}

impl<'a> ProviderPlanInput<'a> {
    pub fn read(bytes: &'a [u8], expected: &[u8; 32]) -> Result<Self, &'static str> {
        if bytes.len() > MAX_BYTES || content_identity(bytes) != *expected {
            return Err("provider plan input differs from its complete commitment");
        }
        let mut reader = Reader { bytes, offset: 0 };
        if reader.take(PROVIDER_PLAN_DOMAIN.len())? != PROVIDER_PLAN_DOMAIN {
            return Err("unknown provider plan input schema");
        }
        reader.nonempty_string()?;
        let provider = reader.string()?;
        reader.string()?;
        let provider_package = reader.package()?;
        let target = reader.string()?;
        reader.nonempty_string()?;
        reader.package()?;
        for _ in 0..reader.count()? {
            reader.string()?;
            reader.nonempty_string()?;
            reader.package()?;
            reader.skip_strings()?;
            reader.skip_strings()?;
            reader.skip_strings()?;
        }
        let method_count = reader.count()?;
        let mut methods = Vec::with_capacity(method_count);
        let mut seen_method_requirements = RequirementNameIndex::with_expected_len(method_count);
        let mut prev_projections: Vec<&'a str> = Vec::new();
        let mut cur_projections: Vec<&'a str> = Vec::new();
        let mut prev_membership_steps: Vec<BorrowedMembershipStep<'a>> = Vec::new();
        let mut cur_membership_steps: Vec<BorrowedMembershipStep<'a>> = Vec::new();
        let mut prev_sync_steps: Vec<BorrowedSyncStep<'a>> = Vec::new();
        let mut cur_sync_steps: Vec<BorrowedSyncStep<'a>> = Vec::new();
        let mut prev_call_operands: Vec<(u32, u8, &'a str)> = Vec::new();
        let mut cur_call_operands: Vec<(u32, u8, &'a str)> = Vec::new();
        for _ in 0..method_count {
            let name = reader.nonempty_string()?;
            reader.nonempty_string()?;
            reader.package()?;
            let requirement = reader.nonempty_string()?;
            let key = (name, requirement);
            let duplicate_requirement =
                !seen_method_requirements
                    .insert_unique(&methods, requirement, |&(_, previous)| previous);
            if methods.last().is_some_and(|previous| *previous >= key) || duplicate_requirement {
                return Err("provider plan schema repeats or reorders a method");
            }
            methods.push(key);
            let parameter_count = reader.skip_strings()?;
            let mut previous_claim = None;
            for _ in 0..reader.count()? {
                let position = reader.number()?;
                let carrier = reader.nonempty_string()?;
                let domain = reader.string()?;
                let key = (position, carrier, domain);
                if previous_claim.is_some_and(|previous| previous >= key) {
                    return Err("provider plan entry claims repeat or reorder");
                }
                previous_claim = Some(key);
                reader.tag(1)?;
                reader.carry()?;
                reader.tag(0)?;
            }
            reader.tag(1)?;
            let has_result = reader.tag(1)? == 1;
            if reader.tag(1)? == 1 {
                reader.nonempty_string()?;
            }
            let mut previous_domain = None;
            for _ in 0..reader.count()? {
                let domain = reader.string()?;
                if previous_domain.is_some_and(|previous| previous >= domain) {
                    return Err("provider plan result claims repeat or reorder");
                }
                previous_domain = Some(domain);
                reader.carry()?;
            }
            reader.domain_memberships(
                parameter_count,
                has_result,
                &mut prev_membership_steps,
                &mut cur_membership_steps,
            )?;
            reader.skip_strings()?;
            reader.synchronous_invocations(
                parameter_count,
                &mut prev_sync_steps,
                &mut cur_sync_steps,
            )?;
            reader.tag(1)?;
            reader.tag(1)?;
            // The service method records its caller-stack byte count before the termination flag.
            reader.number()?;
            reader.tag(1)?;
            let mut previous_premise: Option<(&'a str, u64)> = None;
            prev_projections.clear();
            for _ in 0..reader.count()? {
                let profile = reader.nonempty_string()?;
                if reader.tag(1)? != 1 {
                    return Err("unknown provider plan progress subject");
                }
                let parameter = reader.number()?;
                reader.strings_into(&mut cur_projections)?;
                if let Some((prev_profile, prev_parameter)) = previous_premise
                    && (prev_profile, prev_parameter, prev_projections.as_slice())
                        >= (profile, parameter, cur_projections.as_slice())
                {
                    return Err("provider plan progress premises repeat or reorder");
                }
                previous_premise = Some((profile, parameter));
                std::mem::swap(&mut prev_projections, &mut cur_projections);
                let mut previous_route = None;
                for _ in 0..reader.count()? {
                    let key = (reader.tag(1)?, reader.nonempty_string()?);
                    if previous_route.is_some_and(|previous| previous >= key) {
                        return Err("provider plan progress routes repeat or reorder");
                    }
                    previous_route = Some(key);
                }
            }
            reader.calling_applications(
                requirement,
                &mut prev_call_operands,
                &mut cur_call_operands,
            )?;
        }
        // The service contract commits one SHA-256 type signature per method
        // after the complete method roster. The digest above authenticates
        // these signatures before this reader recovers the provider rows.
        reader.take(methods.len() * 32)?;
        let row_count = reader.count()?;
        let mut rows = Vec::with_capacity(row_count);
        let mut seen_row_requirements = RequirementNameIndex::with_expected_len(row_count);
        let mut previous_row_key: Option<(&'a str, &'a str)> = None;
        let mut prev_partition: Vec<u64> = Vec::new();
        let mut cur_partition: Vec<u64> = Vec::new();
        let mut covered = MethodCoverageSet::new(methods.len());
        let mut covered_count = 0usize;
        for _ in 0..row_count {
            let name = reader.nonempty_string()?;
            let requirement = reader.nonempty_string()?;
            let declared_requirement = reader.nonempty_string()?;
            let calling_signature = match reader.tag(1)? {
                0 => None,
                1 => Some(
                    semantic_vocabulary::CallingSignatureId::new(reader.number()?)
                        .ok_or("provider row has an invalid calling signature")?,
                ),
                _ => unreachable!(),
            };
            let partition_count = reader.count()?;
            cur_partition.clear();
            cur_partition.reserve(partition_count);
            for _ in 0..partition_count {
                cur_partition.push(reader.number()?);
            }
            let out_of_order = previous_row_key.is_some_and(|(prev_name, prev_req)| {
                (prev_name, prev_req, prev_partition.as_slice())
                    >= (name, requirement, cur_partition.as_slice())
            });
            let duplicate_requirement = !seen_row_requirements.insert_unique(
                &rows,
                requirement,
                |previous: &ProviderPlanInputRow<'a>| previous.requirement,
            );
            let method_index = if out_of_order || duplicate_requirement {
                return Err("provider plan rows repeat, reorder, or escape the schema");
            } else if let Ok(index) = methods.binary_search(&(name, declared_requirement)) {
                index
            } else {
                return Err("provider plan rows repeat, reorder, or escape the schema");
            };
            previous_row_key = Some((name, requirement));
            std::mem::swap(&mut prev_partition, &mut cur_partition);
            reader.number()?;
            let binding_tag = reader.tag(7)?;
            let checked_adapter = match binding_tag {
                0 => {
                    reader.nonempty_string()?;
                    match reader.tag(3)? {
                        0 | 3 => {
                            reader.blob()?;
                            reader.blob()?;
                        }
                        1 => {
                            reader.blob()?;
                            reader.take(2)?;
                        }
                        2 => {
                            reader.blob()?;
                            reader.blob()?;
                            reader.blob()?;
                        }
                        _ => unreachable!(),
                    }
                    if reader.blob()?.len() != 32 {
                        return Err("provider evaluated binding commitment has the wrong width");
                    }
                    None
                }
                2 => {
                    reader.number()?;
                    None
                }
                3 => {
                    reader.nonempty_string()?;
                    None
                }
                7 => Some((reader.nonempty_string()?, reader.package()?)),
                _ => return Err("unsupported provider binding tag"),
            };
            if requirement != declared_requirement
                && (calling_signature.is_none() || !matches!(binding_tag, 0 | 2))
            {
                return Err("closed provider row lost its exact native calling application");
            }
            if covered.mark(method_index) {
                covered_count += 1;
            }
            rows.push(ProviderPlanInputRow {
                requirement,
                declared_requirement,
                calling_signature,
                checked_adapter,
            });
        }
        if covered_count != methods.len() {
            return Err("provider plan input does not cover its complete schema");
        }
        let origin_package = reader.package()?;
        if reader.offset != bytes.len() {
            return Err("provider plan input has trailing bytes");
        }
        Ok(Self {
            provider,
            provider_package,
            target,
            origin_package,
            rows,
        })
    }
}

/// Variant order matches `ContentPlaceSegment<true>` (`ServiceMembershipProjection`):
/// `Field` (0), `Case` (1), `FixedIndex` (2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum BorrowedMembershipStep<'a> {
    Field(&'a str),
    Case(&'a str),
    FixedIndex(u64),
}

/// Variant order matches `semantic_vocabulary::InvocationStep`:
/// `Field`, `FixedIndex`, `Case`, `Referent`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum BorrowedSyncStep<'a> {
    Field(&'a str),
    FixedIndex(u64),
    Case(&'a str),
    Referent,
}

/// Variant order matches `semantic_vocabulary::SynchronousInvocation<String>`:
/// `Parameter`, `Service`, `ProjectedParameter`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BorrowedSyncEntry<'a> {
    Parameter(u32),
    Service(&'a str),
    ProjectedParameter(u32),
}

fn cmp_borrowed_sync_entry(
    left: (BorrowedSyncEntry<'_>, &[BorrowedSyncStep<'_>]),
    right: (BorrowedSyncEntry<'_>, &[BorrowedSyncStep<'_>]),
) -> std::cmp::Ordering {
    use BorrowedSyncEntry as Entry;
    match (left.0, right.0) {
        (Entry::Parameter(left_param), Entry::Parameter(right_param)) => {
            left_param.cmp(&right_param)
        }
        (Entry::Parameter(_), _) => std::cmp::Ordering::Less,
        (_, Entry::Parameter(_)) => std::cmp::Ordering::Greater,
        (Entry::Service(left_service), Entry::Service(right_service)) => {
            left_service.cmp(right_service)
        }
        (Entry::Service(_), Entry::ProjectedParameter(_)) => std::cmp::Ordering::Less,
        (Entry::ProjectedParameter(_), Entry::Service(_)) => std::cmp::Ordering::Greater,
        (Entry::ProjectedParameter(left_projected), Entry::ProjectedParameter(right_projected)) => {
            left_projected
                .cmp(&right_projected)
                .then_with(|| left.1.cmp(right.1))
        }
    }
}

fn has_membership_subject(
    subject: ServiceMembershipSubject,
    parameter_count: usize,
    has_result: bool,
) -> bool {
    match subject {
        ServiceMembershipSubject::Input(parameter_index)
        | ServiceMembershipSubject::NormalInput(parameter_index) => {
            (parameter_index as usize) < parameter_count
        }
        ServiceMembershipSubject::NormalResult => has_result,
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    offset: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, count: usize) -> Result<&'a [u8], &'static str> {
        let end = self
            .offset
            .checked_add(count)
            .ok_or("provider plan input offset overflow")?;
        let bytes = self
            .bytes
            .get(self.offset..end)
            .ok_or("provider plan input truncated")?;
        self.offset = end;
        Ok(bytes)
    }
    fn number(&mut self) -> Result<u64, &'static str> {
        Ok(u64::from_le_bytes(
            self.take(8)?
                .try_into()
                .map_err(|_| "provider plan integer width")?,
        ))
    }
    fn count(&mut self) -> Result<usize, &'static str> {
        let value = usize::try_from(self.number()?).map_err(|_| "provider plan length overflow")?;
        if value > MAX_ROWS {
            return Err("provider plan roster exceeds its bound");
        }
        Ok(value)
    }
    fn blob(&mut self) -> Result<&'a [u8], &'static str> {
        let length =
            usize::try_from(self.number()?).map_err(|_| "provider plan byte length overflow")?;
        self.take(length)
    }
    fn string(&mut self) -> Result<&'a str, &'static str> {
        std::str::from_utf8(self.blob()?).map_err(|_| "provider plan identity is not UTF-8")
    }
    fn nonempty_string(&mut self) -> Result<&'a str, &'static str> {
        let value = self.string()?;
        if value.is_empty() {
            return Err("provider plan identity is empty");
        }
        Ok(value)
    }
    fn strings_into(&mut self, out: &mut Vec<&'a str>) -> Result<(), &'static str> {
        let count = self.count()?;
        out.clear();
        out.reserve(count);
        for _ in 0..count {
            out.push(self.string()?);
        }
        Ok(())
    }
    fn skip_strings(&mut self) -> Result<usize, &'static str> {
        let count = self.count()?;
        for _ in 0..count {
            self.string()?;
        }
        Ok(count)
    }
    fn tag(&mut self, maximum: u8) -> Result<u8, &'static str> {
        let tag = self.take(1)?[0];
        if tag > maximum {
            return Err("provider plan input has an unknown tag");
        }
        Ok(tag)
    }
    fn package(&mut self) -> Result<Option<[u8; 32]>, &'static str> {
        match self.tag(1)? {
            0 => Ok(None),
            1 => Ok(Some(
                self.take(32)?
                    .try_into()
                    .map_err(|_| "provider package width")?,
            )),
            _ => Err("provider plan input has an unknown tag"),
        }
    }
    fn carry(&mut self) -> Result<(), &'static str> {
        let tags = self.take(4)?;
        if tags.iter().any(|&tag| tag > 1) {
            return Err("provider plan input has an unknown tag");
        }
        Ok(())
    }

    fn domain_memberships(
        &mut self,
        parameter_count: usize,
        has_result: bool,
        prev_steps: &mut Vec<BorrowedMembershipStep<'a>>,
        cur_steps: &mut Vec<BorrowedMembershipStep<'a>>,
    ) -> Result<(), &'static str> {
        let mut previous: Option<(ServiceMembershipSubject, &'a str)> = None;
        prev_steps.clear();
        for _ in 0..self.count()? {
            let mut subject = ServiceMembershipSubject::NormalResult;
            let selector_count = self.count()?;
            cur_steps.clear();
            cur_steps.reserve(selector_count);
            for ordinal in 0..selector_count {
                cur_steps.push(match self.tag(5)? {
                    1 => BorrowedMembershipStep::Field(self.nonempty_string()?),
                    2 => BorrowedMembershipStep::Case(self.nonempty_string()?),
                    3 => BorrowedMembershipStep::FixedIndex(self.number()?),
                    tag @ (4 | 5) if ordinal == 0 => {
                        let index = u32::from_le_bytes(
                            self.take(4)?
                                .try_into()
                                .map_err(|_| "membership parameter width")?,
                        );
                        subject = if tag == 4 {
                            ServiceMembershipSubject::Input(index)
                        } else {
                            ServiceMembershipSubject::NormalInput(index)
                        };
                        continue;
                    }
                    _ => return Err("invalid provider membership selector"),
                });
            }
            let domain = self.nonempty_string()?;
            if !has_membership_subject(subject, parameter_count, has_result) {
                return Err("membership outside method signature");
            }
            if let Some((prev_subject, prev_domain)) = previous
                && (prev_subject, prev_steps.as_slice(), prev_domain)
                    >= (subject, cur_steps.as_slice(), domain)
            {
                return Err("provider plan domain memberships repeat or reorder");
            }
            previous = Some((subject, domain));
            std::mem::swap(prev_steps, cur_steps);
        }
        Ok(())
    }

    fn synchronous_invocations(
        &mut self,
        parameter_count: usize,
        prev_steps: &mut Vec<BorrowedSyncStep<'a>>,
        cur_steps: &mut Vec<BorrowedSyncStep<'a>>,
    ) -> Result<(), &'static str> {
        let entry_count = self.count()?;
        let mut previous: Option<BorrowedSyncEntry<'a>> = None;
        prev_steps.clear();
        let mut unordered = false;
        let mut first_param_error: Option<&'static str> = None;
        for _ in 0..entry_count {
            cur_steps.clear();
            let entry = match self.tag(3)? {
                1 => {
                    let position = u32::from_le_bytes(
                        self.take(4)?
                            .try_into()
                            .map_err(|_| "provider invocation position width")?,
                    );
                    if first_param_error.is_none() && position as usize >= parameter_count {
                        first_param_error = Some(
                            "synchronous invocation refers to a parameter outside the signature",
                        );
                    }
                    BorrowedSyncEntry::Parameter(position)
                }
                2 => BorrowedSyncEntry::Service(self.nonempty_string()?),
                3 => {
                    let parameter = u32::from_le_bytes(
                        self.take(4)?
                            .try_into()
                            .map_err(|_| "provider invocation position width")?,
                    );
                    let step_count = self.count()?;
                    cur_steps.reserve(step_count);
                    for _ in 0..step_count {
                        cur_steps.push(match self.tag(4)? {
                            1 => BorrowedSyncStep::Field(self.nonempty_string()?),
                            2 => BorrowedSyncStep::FixedIndex(u64::from_le_bytes(
                                self.take(8)?
                                    .try_into()
                                    .map_err(|_| "provider invocation index width")?,
                            )),
                            3 => BorrowedSyncStep::Case(self.nonempty_string()?),
                            4 => BorrowedSyncStep::Referent,
                            _ => return Err("unknown synchronous invocation path segment"),
                        });
                    }
                    if first_param_error.is_none() {
                        if parameter as usize >= parameter_count {
                            first_param_error = Some(
                                "synchronous invocation refers to a parameter outside the signature",
                            );
                        } else if cur_steps.is_empty() {
                            first_param_error = Some(
                                "synchronous invocation needs a nonempty projection with named fields and cases",
                            );
                        }
                    }
                    BorrowedSyncEntry::ProjectedParameter(parameter)
                }
                _ => return Err("unknown provider plan synchronous invocation"),
            };
            if let Some(prev) = previous
                && cmp_borrowed_sync_entry(
                    (prev, prev_steps.as_slice()),
                    (entry, cur_steps.as_slice()),
                ) != std::cmp::Ordering::Less
            {
                unordered = true;
            }
            previous = Some(entry);
            std::mem::swap(prev_steps, cur_steps);
        }
        if unordered {
            return Err("synchronous invocations are unordered or repeated");
        }
        if let Some(error) = first_param_error {
            return Err(error);
        }
        Ok(())
    }

    fn calling_applications(
        &mut self,
        requirement: &str,
        prev_operands: &mut Vec<(u32, u8, &'a str)>,
        cur_operands: &mut Vec<(u32, u8, &'a str)>,
    ) -> Result<(), &'static str> {
        let mut previous_application: Option<(&'a str, &'a str)> = None;
        prev_operands.clear();
        for _ in 0..self.count()? {
            let actual_requirement = self.nonempty_string()?;
            if actual_requirement != requirement {
                return Err("provider calling application differs from its method requirement");
            }
            let declaring_application = self.nonempty_string()?;
            let operand_count = self.count()?;
            cur_operands.clear();
            cur_operands.reserve(operand_count);
            let mut previous_ordinal = None;
            for _ in 0..operand_count {
                let ordinal = u32::try_from(self.number()?)
                    .map_err(|_| "provider calling operand ordinal exceeds u32")?;
                if previous_ordinal.is_some_and(|previous| previous >= ordinal) {
                    return Err("provider calling operand ordinals repeat or reorder");
                }
                previous_ordinal = Some(ordinal);
                let kind = self.tag(semantic_vocabulary::CallingOperandKind::Proof as u8)?;
                let identity = self.nonempty_string()?;
                cur_operands.push((ordinal, kind, identity));
            }
            if let Some((prev_req, prev_decl)) = previous_application
                && (prev_req, prev_decl, prev_operands.as_slice())
                    >= (
                        actual_requirement,
                        declaring_application,
                        cur_operands.as_slice(),
                    )
            {
                return Err("provider calling applications repeat or reorder");
            }
            if self.number()? == 0 {
                return Err("provider calling report coordinate is zero");
            }
            let commitment = self.blob()?;
            if commitment.len() != 32 {
                return Err("provider calling commitment has the wrong width");
            }
            if commitment == [0; 32] {
                return Err("provider calling commitment is zero");
            }
            previous_application = Some((actual_requirement, declaring_application));
            std::mem::swap(prev_operands, cur_operands);
        }
        Ok(())
    }
}

#[cfg(test)]
mod borrowed_order_tests {
    use super::{
        BorrowedMembershipStep, BorrowedSyncEntry, BorrowedSyncStep, cmp_borrowed_sync_entry,
    };
    use service_surface::{ServiceMembershipProjection, ServiceSynchronousInvocation};

    #[test]
    fn borrowed_membership_step_ord_matches_service_membership_projection() {
        let samples = [
            (
                BorrowedMembershipStep::Field("a"),
                ServiceMembershipProjection::Field("a".into()),
            ),
            (
                BorrowedMembershipStep::Field("b"),
                ServiceMembershipProjection::Field("b".into()),
            ),
            (
                BorrowedMembershipStep::Case("a"),
                ServiceMembershipProjection::Case("a".into()),
            ),
            (
                BorrowedMembershipStep::Case("b"),
                ServiceMembershipProjection::Case("b".into()),
            ),
            (
                BorrowedMembershipStep::FixedIndex(0),
                ServiceMembershipProjection::FixedIndex(0),
            ),
            (
                BorrowedMembershipStep::FixedIndex(2),
                ServiceMembershipProjection::FixedIndex(2),
            ),
        ];
        for (b_left, o_left) in &samples {
            for (b_right, o_right) in &samples {
                assert_eq!(b_left.cmp(b_right), o_left.cmp(o_right));
            }
        }
    }

    #[test]
    fn borrowed_sync_entry_ord_matches_service_synchronous_invocation() {
        use semantic_vocabulary::InvocationPathSegment as Step;
        let samples: Vec<(
            (BorrowedSyncEntry<'static>, Vec<BorrowedSyncStep<'static>>),
            ServiceSynchronousInvocation,
        )> = vec![
            (
                (BorrowedSyncEntry::Parameter(0), Vec::new()),
                ServiceSynchronousInvocation::Parameter(0),
            ),
            (
                (BorrowedSyncEntry::Parameter(1), Vec::new()),
                ServiceSynchronousInvocation::Parameter(1),
            ),
            (
                (BorrowedSyncEntry::Service("a"), Vec::new()),
                ServiceSynchronousInvocation::Service("a".into()),
            ),
            (
                (BorrowedSyncEntry::Service("b"), Vec::new()),
                ServiceSynchronousInvocation::Service("b".into()),
            ),
            (
                (
                    BorrowedSyncEntry::ProjectedParameter(0),
                    vec![BorrowedSyncStep::Field("x")],
                ),
                ServiceSynchronousInvocation::ProjectedParameter {
                    parameter: 0,
                    path: vec![Step::Field("x".into())],
                },
            ),
            (
                (
                    BorrowedSyncEntry::ProjectedParameter(0),
                    vec![BorrowedSyncStep::FixedIndex(1)],
                ),
                ServiceSynchronousInvocation::ProjectedParameter {
                    parameter: 0,
                    path: vec![Step::FixedIndex(1)],
                },
            ),
            (
                (
                    BorrowedSyncEntry::ProjectedParameter(0),
                    vec![BorrowedSyncStep::Case("k")],
                ),
                ServiceSynchronousInvocation::ProjectedParameter {
                    parameter: 0,
                    path: vec![Step::Case("k".into())],
                },
            ),
            (
                (
                    BorrowedSyncEntry::ProjectedParameter(0),
                    vec![BorrowedSyncStep::Referent],
                ),
                ServiceSynchronousInvocation::ProjectedParameter {
                    parameter: 0,
                    path: vec![Step::Referent],
                },
            ),
            (
                (
                    BorrowedSyncEntry::ProjectedParameter(1),
                    vec![BorrowedSyncStep::Field("a")],
                ),
                ServiceSynchronousInvocation::ProjectedParameter {
                    parameter: 1,
                    path: vec![Step::Field("a".into())],
                },
            ),
        ];
        for ((le, ls), lo) in &samples {
            for ((re, rs), ro) in &samples {
                assert_eq!(
                    cmp_borrowed_sync_entry((*le, ls.as_slice()), (*re, rs.as_slice())),
                    lo.cmp(ro)
                );
            }
        }
    }

    #[test]
    fn requirement_name_index_rejects_duplicates_in_linear_and_indexed_modes() {
        use super::{LINEAR_REQUIREMENT_SCAN_LIMIT, RequirementNameIndex};
        let mut small_entries: Vec<&str> = Vec::new();
        let mut small_index =
            RequirementNameIndex::with_expected_len(LINEAR_REQUIREMENT_SCAN_LIMIT);
        assert!(small_index.slots.is_empty());
        for name in ["r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7"] {
            assert!(small_index.insert_unique(&small_entries, name, |&s| s));
            small_entries.push(name);
            assert!(!small_index.insert_unique(&small_entries, name, |&s| s));
        }

        let owned: Vec<String> = (0..40).map(|entry| format!("req_name_{entry}")).collect();
        let mut large_entries: Vec<&str> = Vec::new();
        let mut large_index = RequirementNameIndex::with_expected_len(owned.len());
        assert!(!large_index.slots.is_empty());
        assert!(large_index.slots.len().is_power_of_two());
        for name in &owned {
            assert!(large_index.insert_unique(&large_entries, name.as_str(), |&s| s));
            large_entries.push(name.as_str());
            assert!(!large_index.insert_unique(&large_entries, name.as_str(), |&s| s));
        }
        assert!(!large_index.insert_unique(&large_entries, "req_name_17", |&s| s));
    }

    #[test]
    fn method_coverage_set_handles_inline_and_overflow() {
        use super::MethodCoverageSet;
        let mut inline = MethodCoverageSet::new(64);
        assert!(matches!(inline, MethodCoverageSet::Inline(_)));
        for index in [0usize, 1, 31, 32, 63] {
            assert!(inline.mark(index));
            assert!(!inline.mark(index));
        }

        let mut overflow = MethodCoverageSet::new(80);
        assert!(matches!(overflow, MethodCoverageSet::Overflow(_)));
        for index in [0usize, 63, 64, 79] {
            assert!(overflow.mark(index));
            assert!(!overflow.mark(index));
        }
    }
}
