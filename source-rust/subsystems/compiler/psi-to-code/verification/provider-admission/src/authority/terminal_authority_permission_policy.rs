/*
Receiving permission policy and package-permission custody for service/terminal
containment.

`TerminalAuthorityPermissionPolicy` holds the exact sorted `(service_schema,
requirement_identity)` permission rows accepted for one native realization. Both
authority-bearing and authority-free terminal leaves require explicit
schema/requirement permission rows under this deny-by-absence policy.

`validate_retained_package_terminal_authority_permissions` rejoins the rows
retained before checked-state destruction to the exact package-acceptance policy
supplied independently at retained re-entry: unlike the receiving policy, it
admits no unrelated extra rows and requires every retained rule and every
accepted rule to match one-for-one.
`validate_package_terminal_authority_permission_custody` rejects repeated
`(service_schema, requirement)` coordinates across the checked compilation's
resolved bindings even when no receiving policy was supplied.
*/

pub use build_providers::acceptance::ServiceTerminalAuthorityPermission as TerminalAuthorityPermissionPolicyRow;
use build_providers::acceptance::ServiceTerminalAuthorityPermission;
use diagnostics::Diagnostic;
use semantic_vocabulary::TerminalAuthorityDisposition;
use semantic_vocabulary::provider_identity::ServiceSchemaDigest;
use terminal_authority_receipts::TerminalAuthorityPermissionPolicyIdentity;

pub(crate) const TERMINAL_AUTHORITY_PERMISSION_POLICY_VERSION: u32 = 1;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalAuthorityPermissionPolicy {
    identity: TerminalAuthorityPermissionPolicyIdentity,
    identities: terminal_psi::TerminalIdentityTable, // Table every row's `requirement_identity` index resolves against.
    rows: Vec<TerminalAuthorityPermissionPolicyRow>,
}

impl TerminalAuthorityPermissionPolicy {
    pub const fn identity(&self) -> TerminalAuthorityPermissionPolicyIdentity {
        self.identity
    }

    pub const fn identities(&self) -> &terminal_psi::TerminalIdentityTable {
        &self.identities
    }

    pub fn rows(&self) -> &[TerminalAuthorityPermissionPolicyRow] {
        &self.rows
    }

    fn find_row(
        &self,
        service_schema: ServiceSchemaDigest,
        requirement_identity: &str,
    ) -> Option<&TerminalAuthorityPermissionPolicyRow> {
        let index = self
            .rows
            .binary_search_by(|row| {
                row.service_schema()
                    .as_bytes()
                    .cmp(service_schema.as_bytes())
                    .then_with(|| {
                        self.identities
                            .text(row.requirement_identity())
                            .cmp(&Some(requirement_identity))
                    })
            })
            .ok()?;
        Some(&self.rows[index])
    }

    pub(crate) fn permission_for(
        &self,
        service_schema: ServiceSchemaDigest,
        requirement_identity: &str,
    ) -> Result<TerminalAuthorityDisposition, MissingTerminalAuthorityPermission> {
        self.find_row(service_schema, requirement_identity)
            .map(|row| row.permitted().clone())
            .ok_or_else(|| MissingTerminalAuthorityPermission {
                service_schema,
                requirement_identity: requirement_identity.to_owned(),
            })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct MissingTerminalAuthorityPermission {
    service_schema: ServiceSchemaDigest,
    requirement_identity: String,
}

impl MissingTerminalAuthorityPermission {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalAuthorityPermissionPolicyBuildError {
    EmptyRequirement,
    InvalidRequirement,
    DuplicatePermission {
        service_schema: ServiceSchemaDigest,
        requirement_identity: String,
    },
}

pub fn terminal_authority_permission_policy_with_rows(
    mut rows: Vec<TerminalAuthorityPermissionPolicyRow>,
    identities: terminal_psi::TerminalIdentityTable,
) -> Result<TerminalAuthorityPermissionPolicy, TerminalAuthorityPermissionPolicyBuildError> {
    let mut saw_invalid = false;
    for row in &rows {
        if row.requirement_identity().is_absent() {
            return Err(TerminalAuthorityPermissionPolicyBuildError::EmptyRequirement);
        }
        if !saw_invalid
            && identities
                .text(row.requirement_identity())
                .is_none_or(|name| name.is_empty() || name.chars().any(char::is_control))
        {
            saw_invalid = true;
        }
    }
    if saw_invalid {
        return Err(TerminalAuthorityPermissionPolicyBuildError::InvalidRequirement);
    }
    if rows.len() > 1 {
        let compare_rows =
            |left: &TerminalAuthorityPermissionPolicyRow,
             right: &TerminalAuthorityPermissionPolicyRow| {
                left.service_schema()
                    .as_bytes()
                    .cmp(right.service_schema().as_bytes())
                    .then_with(|| {
                        identities
                            .text(left.requirement_identity())
                            .cmp(&identities.text(right.requirement_identity()))
                    })
            };
        let strictly_sorted = rows
            .windows(2)
            .all(|pair| compare_rows(&pair[0], &pair[1]).is_lt());
        if !strictly_sorted {
            rows.sort_unstable_by(compare_rows);
            if let Some(pair) = rows.windows(2).find(|pair| {
                pair[0].service_schema() == pair[1].service_schema()
                    && (pair[0].requirement_identity() == pair[1].requirement_identity()
                        || identities.text(pair[0].requirement_identity())
                            == identities.text(pair[1].requirement_identity()))
            }) {
                return Err(
                    TerminalAuthorityPermissionPolicyBuildError::DuplicatePermission {
                        service_schema: pair[0].service_schema(),
                        requirement_identity: identities
                            .text(pair[0].requirement_identity())
                            .unwrap_or_default()
                            .to_owned(),
                    },
                );
            }
        }
    }
    let identity = permission_policy_identity(&rows, &identities);
    Ok(TerminalAuthorityPermissionPolicy {
        identity,
        identities,
        rows,
    })
}

fn permission_policy_identity(
    rows: &[TerminalAuthorityPermissionPolicyRow],
    identities: &terminal_psi::TerminalIdentityTable,
) -> TerminalAuthorityPermissionPolicyIdentity {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
        b"omega.terminal-authority.permission-policy.v1\0",
    );
    digest.raw(&TERMINAL_AUTHORITY_PERMISSION_POLICY_VERSION.to_be_bytes());
    digest.raw(&(rows.len() as u64).to_be_bytes());
    for row in rows {
        digest.raw(row.service_schema().as_bytes());
        let requirement = identities
            .text(row.requirement_identity())
            .unwrap_or_default();
        digest.raw(&(requirement.len() as u64).to_be_bytes());
        digest.raw(requirement.as_bytes());
        digest.raw(&(row.permitted().classes().len() as u64).to_be_bytes());
        for class in row.permitted().classes() {
            digest.byte(class.canonical_tag());
        }
    }
    TerminalAuthorityPermissionPolicyIdentity::from_parts(
        TERMINAL_AUTHORITY_PERMISSION_POLICY_VERSION,
        digest.finish(),
    )
}

type PermissionCoordinate<'a> = (ServiceSchemaDigest, &'a str);

struct FlatCoordinateSet<'a> {
    entries: Vec<PermissionCoordinate<'a>>,
    buckets: Vec<usize>,
}

impl<'a> FlatCoordinateSet<'a> {
    const EMPTY: usize = usize::MAX;

    fn with_capacity(expected_len: usize) -> Self {
        Self {
            entries: Vec::with_capacity(expected_len),
            buckets: Vec::new(),
        }
    }

    fn hash_coordinate(coordinate: PermissionCoordinate<'_>) -> usize {
        let mut state: u64 = 0xcbf2_9ce4_8422_2325;
        for &byte in coordinate.0.as_bytes() {
            state ^= u64::from(byte);
            state = state.wrapping_mul(0x0000_0100_0000_01b3);
        }
        state ^= 0xff;
        state = state.wrapping_mul(0x0000_0100_0000_01b3);
        for &byte in coordinate.1.as_bytes() {
            state ^= u64::from(byte);
            state = state.wrapping_mul(0x0000_0100_0000_01b3);
        }
        (state ^ (state >> 33)) as usize
    }

    fn rebuild_buckets(&mut self, min_buckets: usize) {
        let bucket_count = min_buckets.next_power_of_two().max(16);
        let mask = bucket_count - 1;
        self.buckets.clear();
        self.buckets.resize(bucket_count, Self::EMPTY);
        for (entry_index, &entry) in self.entries.iter().enumerate() {
            let mut slot = Self::hash_coordinate(entry) & mask;
            while self.buckets[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = entry_index;
        }
    }

    fn insert(&mut self, coordinate: PermissionCoordinate<'a>) -> bool {
        if self.buckets.is_empty() {
            match self.entries.last() {
                None => {
                    self.entries.push(coordinate);
                    return true;
                }
                Some(&last) if last < coordinate => {
                    self.entries.push(coordinate);
                    return true;
                }
                Some(&last) if last == coordinate => return false,
                Some(_) => {
                    let target_buckets = self
                        .entries
                        .capacity()
                        .max(self.entries.len() + 1)
                        .saturating_mul(2);
                    self.rebuild_buckets(target_buckets);
                }
            }
        } else if (self.entries.len() + 1).saturating_mul(2) > self.buckets.len() {
            self.rebuild_buckets(self.buckets.len().saturating_mul(2));
        }

        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_coordinate(coordinate) & mask;
        loop {
            let existing_index = self.buckets[slot];
            if existing_index == Self::EMPTY {
                let entry_index = self.entries.len();
                self.entries.push(coordinate);
                self.buckets[slot] = entry_index;
                return true;
            }
            if self.entries[existing_index] == coordinate {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn contains(&self, coordinate: PermissionCoordinate<'_>) -> bool {
        if self.buckets.is_empty() {
            return self.entries.binary_search(&coordinate).is_ok();
        }
        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_coordinate(coordinate) & mask;
        loop {
            let existing_index = self.buckets[slot];
            if existing_index == Self::EMPTY {
                return false;
            }
            if self.entries[existing_index] == coordinate {
                return true;
            }
            slot = (slot + 1) & mask;
        }
    }
}

pub fn validate_retained_package_terminal_authority_permissions(
    retained: &[ServiceTerminalAuthorityPermission],
    retained_identities: &terminal_psi::TerminalIdentityTable,
    accepted: &crate::TerminalAuthorityPermissionPolicy,
) -> Result<(), Vec<Diagnostic>> {
    // Fast path: `accepted.rows()` is strictly sorted with unique coordinates, so a
    // lockstep 1:1 match proves uniqueness, disposition equality, and full coverage
    // with zero heap allocations and zero binary searches.
    let accepted_rows = accepted.rows();
    if retained.len() == accepted_rows.len()
        && retained
            .iter()
            .zip(accepted_rows.iter())
            .all(|(permission, row)| {
                permission.service_schema() == row.service_schema()
                    && retained_identities
                        .text(permission.requirement_identity())
                        .unwrap_or_default()
                        == accepted
                            .identities()
                            .text(row.requirement_identity())
                            .unwrap_or_default()
                    && permission.permitted() == row.permitted()
            })
    {
        return Ok(());
    }
    let mut seen = FlatCoordinateSet::with_capacity(retained.len());
    let mut diagnostics = Vec::new();
    for permission in retained {
        let requirement = retained_identities
            .text(permission.requirement_identity())
            .unwrap_or_default();
        let coordinate = (permission.service_schema(), requirement);
        if !seen.insert(coordinate) {
            diagnostics.push(Diagnostic::error(format!(
                "retained Terminal package permission custody repeats terminal-authority permission `{requirement}` for one exact service schema",
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
            continue;
        }
        match accepted.find_row(permission.service_schema(), requirement) {
            Some(row) if row.permitted() == permission.permitted() => {}
            Some(_) => diagnostics.push(Diagnostic::error(format!(
                "retained Terminal package permission for `{requirement}` alters the accepted disposition",
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)),
            None => diagnostics.push(Diagnostic::error(format!(
                "retained Terminal package permission for `{requirement}` has no accepted package row",
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)),
        }
    }
    for row in accepted_rows {
        let requirement = accepted
            .identities()
            .text(row.requirement_identity())
            .unwrap_or_default();
        if !seen.contains((row.service_schema(), requirement)) {
            diagnostics.push(Diagnostic::error(format!(
                "accepted package terminal-authority permission for `{requirement}` was not retained",
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
        }
    }
    if diagnostics.is_empty() {
        Ok(())
    } else {
        let mut all = vec![Diagnostic::error(
            "retained Terminal package permissions differ from the independently accepted package policy",
        ).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)];
        all.append(&mut diagnostics);
        Err(all)
    }
}

fn validate_package_terminal_authority_permission_custody_slice(
    permissions: &[ServiceTerminalAuthorityPermission],
    identities: &terminal_psi::TerminalIdentityTable,
) -> Result<(), Vec<Diagnostic>> {
    if permissions.len() <= 1 {
        return Ok(());
    }
    let mut prev: Option<PermissionCoordinate<'_>> = None;
    let mut strictly_sorted = true;
    for permission in permissions {
        let requirement = identities
            .text(permission.requirement_identity())
            .unwrap_or_default();
        let coordinate = (permission.service_schema(), requirement);
        if let Some(last) = prev
            && last >= coordinate
        {
            strictly_sorted = false;
            break;
        }
        prev = Some(coordinate);
    }
    if strictly_sorted {
        return Ok(());
    }
    validate_package_terminal_authority_permission_custody(permissions.iter(), identities)
}

/// Check the package's permission coordinates before issuing the receiving policy.
pub fn admit_package_terminal_authority_permissions(
    permissions: Vec<ServiceTerminalAuthorityPermission>,
    identities: terminal_psi::TerminalIdentityTable,
    invalid_policy_context: &'static str,
) -> Result<TerminalAuthorityPermissionPolicy, Vec<Diagnostic>> {
    validate_package_terminal_authority_permission_custody_slice(&permissions, &identities)?;
    terminal_authority_permission_policy_with_rows(permissions, identities).map_err(|error| {
        vec![
            Diagnostic::error(format!("{invalid_policy_context}: {error:?}"))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
        ]
    })
}

pub fn validate_package_terminal_authority_permission_custody<'a>(
    mut permissions: impl Iterator<Item = &'a ServiceTerminalAuthorityPermission>,
    identities: &terminal_psi::TerminalIdentityTable,
) -> Result<(), Vec<Diagnostic>> {
    let Some(first) = permissions.next() else {
        return Ok(());
    };
    let Some(second) = permissions.next() else {
        return Ok(());
    };
    let mut seen = FlatCoordinateSet::with_capacity(permissions.size_hint().0.saturating_add(2));
    let mut diagnostics = Vec::new();
    for permission in [first, second].into_iter().chain(permissions) {
        let requirement = identities
            .text(permission.requirement_identity())
            .unwrap_or_default();
        let coordinate = (permission.service_schema(), requirement);
        if !seen.insert(coordinate) {
            diagnostics.push(Diagnostic::error(format!(
                "package permission custody repeats terminal-authority permission `{requirement}` for one exact service schema",
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
        }
    }
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

#[cfg(test)]
mod tests;
