// Support module mapping reviewed filesystem, time, and Darwin clock service
// cohorts to permission rows and libSystem mechanism classifications.

#[cfg(test)]
mod tests;

use build_providers::acceptance::ServiceTerminalAuthorityPermission;
use build_providers::plans::{ServiceMethod, ServiceSchema, ServiceSchemaDigest};
#[cfg(test)]
pub(super) use host_provider_inputs::capabilities::services::darwin_libsystem_locator;
use host_provider_inputs::capabilities::services::{
    ReviewedDarwinClockSymbol, cached_darwin_clock_locator, permitted_filesystem_facets,
    reviewed_darwin_clock_symbol, settled_time_host_cohort,
};
use semantic_vocabulary::TerminalAuthorityDisposition;
use terminal_authority_receipts::{NormalizedForeignArgumentContract, TerminalMechanismIdentity};

use super::TerminalAuthorityPolicyRow;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnsettledFilesystemRequirement {
    UnknownRequirement,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnsettledTimeHostRequirement {
    UnknownRequirement,
}

pub(crate) fn filesystem_host_permission_row(
    schema: &ServiceSchema,
    service_schema: ServiceSchemaDigest,
    method: &ServiceMethod,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Result<ServiceTerminalAuthorityPermission, UnsettledFilesystemRequirement> {
    let facets = permitted_filesystem_facets(&method.name)
        .ok_or(UnsettledFilesystemRequirement::UnknownRequirement)?;
    Ok(ServiceTerminalAuthorityPermission::for_filesystem_facets(
        service_schema,
        identities.intern(schema.identity_text(method.requirement_identity)),
        facets.iter().copied(),
    ))
}

pub fn filesystem_host_permission_rows(
    schema: &ServiceSchema,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Result<Vec<ServiceTerminalAuthorityPermission>, UnsettledFilesystemRequirement> {
    let digest = schema.identity_digest();
    let mut rows = Vec::with_capacity(schema.declaration.methods.len());
    for method in &schema.declaration.methods {
        rows.push(filesystem_host_permission_row(
            schema, digest, method, identities,
        )?);
    }
    Ok(rows)
}

pub(crate) fn time_host_permission_row(
    schema: &ServiceSchema,
    service_schema: ServiceSchemaDigest,
    method: &ServiceMethod,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Result<ServiceTerminalAuthorityPermission, UnsettledTimeHostRequirement> {
    if !settled_time_host_cohort(&method.name) {
        return Err(UnsettledTimeHostRequirement::UnknownRequirement);
    }
    Ok(ServiceTerminalAuthorityPermission::new(
        service_schema,
        identities.intern(schema.identity_text(method.requirement_identity)),
        TerminalAuthorityDisposition::from_classes([]),
    ))
}

pub fn time_host_permission_rows(
    schema: &ServiceSchema,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Result<Vec<ServiceTerminalAuthorityPermission>, UnsettledTimeHostRequirement> {
    let digest = schema.identity_digest();
    let mut rows = Vec::with_capacity(schema.declaration.methods.len());
    for method in &schema.declaration.methods {
        rows.push(time_host_permission_row(
            schema, digest, method, identities,
        )?);
    }
    Ok(rows)
}

fn is_reviewed_darwin_clock_import(
    mechanism: TerminalMechanismIdentity,
    symbol: ReviewedDarwinClockSymbol,
) -> bool {
    let TerminalMechanismIdentity::NormalizedForeign(foreign) = mechanism else {
        return false;
    };
    foreign.argument_contract() == NormalizedForeignArgumentContract::AdmittedPlan
        && cached_darwin_clock_locator(foreign.target(), symbol) == Some(foreign.locator_identity())
}

pub(crate) fn darwin_clock_mechanism_row(
    mechanism: TerminalMechanismIdentity,
    schema: &ServiceSchema,
    method: &ServiceMethod,
) -> Option<TerminalAuthorityPolicyRow> {
    let symbol = reviewed_darwin_clock_symbol(schema, method)?;
    is_reviewed_darwin_clock_import(mechanism, symbol).then(|| {
        TerminalAuthorityPolicyRow::new(mechanism, TerminalAuthorityDisposition::from_classes([]))
    })
}
