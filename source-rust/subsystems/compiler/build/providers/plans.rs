/*
We define the `ProviderPlan` carrier — one value per `(provider type, service
schema, target)` — unifying checked `satisfies` closures and irreducible
external leaves (`ProviderBinding`) with structural schema coverage checks and
canonical SHA-256 commitments (`ProviderPlanDigest`). Construction is free, and
no author-selected trust field exists on these types; admission and trust
classification belong to downstream review receipts.
*/

mod digest_encoder;
mod evaluated_bindings;
#[cfg(test)]
mod retained_inputs_tests;
#[cfg(test)]
pub(crate) mod selected_plan_fixture;
mod service_schemas;

use service_surface::ServiceSynchronousInvocation;

pub use evaluated_bindings::{
    BuildNativeBindingOrigin, EvaluatedBindingEvaluationDigest,
    EvaluatedBindingMaterializationDigest, EvaluatedBindingProducerClosureDigest,
    EvaluatedBindingReceipt, EvaluatedBindingUsage, EvaluatedForeignImport,
    EvaluatedForeignSyscall, EvaluatedFunctionField, EvaluatedNativeBinding,
    evaluated_syscall_identity_digest,
};
pub use service_schemas::{BoundaryCallingPlanCommitment, BoundaryCallingPlanPromise};
pub use service_schemas::{
    ProviderPlanDigest, ServiceCallingApplication, ServiceCallingPlan, ServiceEntryAuthorityFlow,
    ServiceEntryClaim, ServiceMethod, ServiceProgressEstablishmentRoute,
    ServiceProgressEstablishmentRouteKind, ServiceProgressPremise, ServiceProgressSubject,
    ServiceReceiverApplication, ServiceResultClaim, ServiceSchema, ServiceSchemaDigest,
    ServiceSurface,
};
pub use service_surface::identities::ProviderIdentityId;
pub use service_surface::identities::ProviderIdentityTable;

use crate::plans::digest_encoder::ProviderPlanDigestEncoder;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProviderBinding {
    FunctionField {
        evaluated: EvaluatedFunctionField,
    },
    Import {
        evaluated: EvaluatedForeignImport,
    },
    Syscall {
        number: i64,
    },
    CompilerIntrinsic {
        machine: String,
    },
    VtableSlot {
        index: i64,
    },
    VtableField {
        table: String,
        field: String,
        storage: Result<TableFieldStorage, String>,
    },
    TableFunction {
        table: String,
        field: String,
        storage: Result<TableFieldStorage, String>,
    },
    CheckedAdapter {
        machine_identity: ProviderIdentityId,
        machine_package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TableFieldStorage {
    pub table_application: String,
    pub field_declaration: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProviderPlanRow {
    pub method: String,
    pub requirement_identity: ProviderIdentityId,
    // Several closed calls can implement one declared method. Keep the method
    // contract separately so their distinct bindings share one whole schema.
    pub declared_requirement_identity: ProviderIdentityId,
    pub calling_signature: Option<semantic_vocabulary::CallingSignatureId>,
    pub requirement_lifetime_partition: Vec<u32>,
    pub admitted_same_stack_bytes: u64,
    pub binding: ProviderBinding,
}

#[derive(Debug, Clone, Default)]
pub struct ProviderPlan {
    pub name: String,
    pub provider_type: String,
    pub provider_application: ProviderIdentityId,
    pub provider_type_package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    /// Exact selecting declaration and row-aligned external declarations.
    /// These retain selection custody, not a different ABI meaning: the
    /// semantic plan digest excludes them; the selected-closure digest binds them.
    pub provider_declaration: Option<String>,
    pub row_numeric_realizations: Vec<Option<String>>,
    pub target: String,
    pub schema: ServiceSchema,
    pub identities: ProviderIdentityTable,
    pub rows: Vec<ProviderPlanRow>,
    pub origin_package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub origin_package: String,
}

struct Fnv1aWriter<'a>(&'a mut wire::fnv1a::Fnv1a);

impl std::fmt::Write for Fnv1aWriter<'_> {
    fn write_str(&mut self, value: &str) -> std::fmt::Result {
        self.0.bytes(value.as_bytes());
        Ok(())
    }
}

fn write_hex_bytes(hash: &mut wire::fnv1a::Fnv1a, bytes: &[u8]) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for &byte in bytes {
        hash.bytes(&[HEX[(byte >> 4) as usize], HEX[(byte & 0x0f) as usize]]);
    }
}

fn write_package_identity(
    hash: &mut wire::fnv1a::Fnv1a,
    label: &str,
    identity: Option<semantic_vocabulary::PackageKeyIdentity>,
) {
    hash.byte(b'\n');
    hash.bytes(label.as_bytes());
    hash.byte(b':');
    match identity {
        Some(identity) => write_hex_bytes(hash, &identity.digest()),
        None => hash.bytes(b"<unbound>"),
    }
}

impl PartialEq for ProviderPlan {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
            && self.provider_type == other.provider_type
            && self.identity_text(self.provider_application)
                == other.identity_text(other.provider_application)
            && self.provider_type_package_identity == other.provider_type_package_identity
            && self.provider_declaration == other.provider_declaration
            && self.row_numeric_realizations == other.row_numeric_realizations
            && self.target == other.target
            && self.schema == other.schema
            && self.rows.len() == other.rows.len()
            && self
                .rows
                .iter()
                .zip(&other.rows)
                .all(|(left, right)| left.eq_in(&self.identities, right, &other.identities))
            && self.origin_package_identity == other.origin_package_identity
            && self.origin_package == other.origin_package
    }
}

impl Eq for ProviderPlan {}

impl ProviderPlanRow {
    fn eq_in(
        &self,
        left_table: &ProviderIdentityTable,
        other: &Self,
        right_table: &ProviderIdentityTable,
    ) -> bool {
        self.method == other.method
            && left_table.text(self.requirement_identity)
                == right_table.text(other.requirement_identity)
            && left_table.text(self.declared_requirement_identity)
                == right_table.text(other.declared_requirement_identity)
            && self.calling_signature == other.calling_signature
            && self.requirement_lifetime_partition == other.requirement_lifetime_partition
            && self.admitted_same_stack_bytes == other.admitted_same_stack_bytes
            && match (&self.binding, &other.binding) {
                (
                    ProviderBinding::CheckedAdapter {
                        machine_identity: left_identity,
                        machine_package_identity: left_package,
                    },
                    ProviderBinding::CheckedAdapter {
                        machine_identity: right_identity,
                        machine_package_identity: right_package,
                    },
                ) => {
                    left_table.text(*left_identity) == right_table.text(*right_identity)
                        && left_package == right_package
                }
                (left, right) => left == right,
            }
    }
}

impl ProviderPlan {
    pub fn identity_text(&self, identity: ProviderIdentityId) -> &str {
        self.identities.text(identity)
    }

    pub fn application_identity(&self) -> Option<&str> {
        let identity = self.identity_text(self.provider_application);
        (!identity.is_empty()).then_some(identity)
    }

    /// Two selected plans do not compete over a shared inherited receiver when
    /// both slots bind the exact same provider implementation.
    pub fn same_selected_provider(&self, other: &Self) -> bool {
        self.provider_type == other.provider_type
            && self.provider_type_package_identity == other.provider_type_package_identity
            && self.provider_declaration == other.provider_declaration
            && self.identity_text(self.provider_application)
                == other.identity_text(other.provider_application)
    }

    pub fn identity_digest(&self) -> ProviderPlanDigest {
        self.encode_identity_digest()
    }

    pub fn schema_identity_digest(&self) -> ServiceSchemaDigest {
        self.schema.identity_digest()
    }

    fn encode_identity_digest(&self) -> ProviderPlanDigest {
        ProviderPlanDigest::from_digest(
            self.encode_identity(ProviderPlanDigestEncoder::for_provider_plan())
                .finish(),
        )
    }

    pub fn identity_preimage(&self) -> Vec<u8> {
        self.encode_identity(ProviderPlanDigestEncoder::for_provider_plan_preimage())
            .finish_preimage()
    }

    fn encode_identity(&self, mut encoder: ProviderPlanDigestEncoder) -> ProviderPlanDigestEncoder {
        encoder.string(&self.name);
        encoder.string(&self.provider_type);
        encoder.string(self.identity_text(self.provider_application));
        encoder.package_identity(self.provider_type_package_identity);
        encoder.string(&self.target);
        self.schema
            .declaration
            .encode_contract(&mut encoder, |method, encoder| {
                encoder.calling_applications(
                    self.schema
                        .calling_for_requirement(method.requirement_identity),
                );
            });

        let mut rows = self.rows.iter().collect::<Vec<_>>();
        rows.sort_by_cached_key(|row| {
            (
                row.method.clone(),
                self.identities.text(row.requirement_identity).to_owned(),
                row.requirement_lifetime_partition.clone(),
            )
        });
        encoder.len(rows.len());
        for row in rows {
            encoder.string(&row.method);
            encoder.string(self.identities.text(row.requirement_identity));
            encoder.string(self.identities.text(row.declared_requirement_identity));
            match row.calling_signature {
                Some(signature) => {
                    encoder.byte(1);
                    encoder.u64(signature.get());
                }
                None => encoder.byte(0),
            }
            encoder.len(row.requirement_lifetime_partition.len());
            for ordinal in &row.requirement_lifetime_partition {
                encoder.u64(u64::from(*ordinal));
            }
            encoder.u64(row.admitted_same_stack_bytes);
            encoder.provider_binding(&row.binding, &self.identities);
        }
        encoder.package_identity(self.origin_package_identity);
        encoder
    }

    pub fn report_fingerprint(&self) -> u64 {
        self.compute_report_fingerprint()
    }

    fn compute_report_fingerprint(&self) -> u64 {
        use std::fmt::Write as _;

        // Stream directly into FNV-1a instead of materializing an intermediate
        // report string. The emitted byte sequence matches the legacy rendered
        // layout byte-for-byte so every retained report identity is unchanged.
        let mut hash = wire::fnv1a::Fnv1a::new();
        hash.bytes(self.name.as_bytes());
        hash.byte(b'\n');
        hash.bytes(self.provider_type.as_bytes());
        hash.byte(b'\n');
        hash.bytes(self.target.as_bytes());
        hash.byte(b'\n');
        hash.bytes(
            self.schema
                .identity_text(self.schema.declaration.trait_name)
                .as_bytes(),
        );
        write_package_identity(
            &mut hash,
            "provider-type-package",
            self.provider_type_package_identity,
        );
        write_package_identity(
            &mut hash,
            "schema-package",
            self.schema.declaration.trait_package_identity,
        );
        write_package_identity(&mut hash, "package", self.origin_package_identity);
        let mut methods: Vec<&ServiceMethod> = self.schema.declaration.methods.iter().collect();
        methods.sort_by(|left, right| {
            left.name
                .cmp(&right.name)
                .then_with(|| left.requirement_identity.cmp(&right.requirement_identity))
        });
        for method in methods {
            write_package_identity(
                &mut hash,
                "requirement-owner-package",
                method.requirement_owner_package_identity,
            );
            let _ = write!(
                Fnv1aWriter(&mut hash),
                "\ncompletion:{:?}",
                method.completion
            );
            let _ = write!(
                Fnv1aWriter(&mut hash),
                "\nm:{}/{}/{}/{}/services:",
                method.name,
                self.schema.identity_text(method.requirement_identity),
                method.parameter_count,
                method.has_result,
            );
            for (index, service) in method.service_reach.iter().enumerate() {
                if index > 0 {
                    hash.byte(b'+');
                }
                hash.bytes(service.as_bytes());
            }
            hash.bytes(b"/invokes:");
            for (index, entry) in method.synchronous_invocations.iter().enumerate() {
                if index > 0 {
                    hash.byte(b'+');
                }
                match entry {
                    ServiceSynchronousInvocation::Parameter(position) => {
                        let _ = write!(Fnv1aWriter(&mut hash), "parameter {position}");
                    }
                    ServiceSynchronousInvocation::ProjectedParameter { parameter, path } => {
                        let _ = write!(
                            Fnv1aWriter(&mut hash),
                            "parameter {parameter}{}",
                            semantic_vocabulary::display_invocation_path(path),
                        );
                    }
                    ServiceSynchronousInvocation::Service(name) => hash.bytes(name.as_bytes()),
                }
            }
            let _ = write!(
                Fnv1aWriter(&mut hash),
                "/suspend:{}/block:{}/same_stack_bytes:{}/terminates:{}",
                method.may_suspend,
                method.may_block,
                method.admitted_same_stack_bytes,
                method.terminates_guarantee,
            );
            let mut premises = method.termination_premises.iter().collect::<Vec<_>>();
            premises.sort_by(|left, right| {
                left.profile
                    .cmp(&right.profile)
                    .then_with(|| left.subject.cmp(&right.subject))
                    .then_with(|| left.subject_projections.cmp(&right.subject_projections))
            });
            for premise in premises {
                hash.bytes(b"\nmt:");
                hash.bytes(premise.profile.as_bytes());
                hash.byte(b'/');
                match premise.subject {
                    ServiceProgressSubject::Parameter(index) => {
                        let _ = write!(Fnv1aWriter(&mut hash), "parameter:{index}");
                    }
                }
                hash.byte(b'/');
                for (index, projection) in premise.subject_projections.iter().enumerate() {
                    if index > 0 {
                        hash.bytes(b"::");
                    }
                    hash.bytes(projection.as_bytes());
                }
                let mut establishment_routes =
                    premise.establishment_routes.iter().collect::<Vec<_>>();
                establishment_routes.sort_by(|left, right| {
                    left.kind.cmp(&right.kind).then_with(|| {
                        self.schema
                            .identity_text(left.requirement_identity)
                            .cmp(self.schema.identity_text(right.requirement_identity))
                    })
                });
                for route in establishment_routes {
                    hash.bytes(b"\nmtr:");
                    hash.bytes(route.kind.as_str().as_bytes());
                    hash.byte(b'/');
                    hash.bytes(
                        self.schema
                            .identity_text(route.requirement_identity)
                            .as_bytes(),
                    );
                }
            }
            for parameter in &method.parameter_type_identities {
                hash.bytes(b"\nmp:");
                hash.bytes(
                    self.schema
                        .declaration
                        .identities
                        .text(*parameter)
                        .as_bytes(),
                );
            }
            let mut entry_claims = method.entry_claims.iter().collect::<Vec<_>>();
            entry_claims.sort_by(|left, right| {
                left.parameter_index
                    .cmp(&right.parameter_index)
                    .then_with(|| left.carrier_identity.cmp(&right.carrier_identity))
                    .then_with(|| left.domain.cmp(&right.domain))
            });
            for claim in entry_claims {
                let _ = write!(
                    Fnv1aWriter(&mut hash),
                    "\nmc:{}/{}/{}/{}/{}/{}",
                    claim.parameter_index,
                    self.schema
                        .declaration
                        .identities
                        .text(claim.carrier_identity),
                    claim.domain,
                    claim.predicate_presence.as_str(),
                    claim.authority_flow.as_str(),
                    claim.effective_carry,
                );
            }
            if method.result_type_identity.is_valid() {
                hash.bytes(b"\nmr:");
                hash.bytes(
                    self.schema
                        .declaration
                        .identities
                        .text(method.result_type_identity)
                        .as_bytes(),
                );
            }
            for membership in &method.domain_memberships {
                let path = &membership.path;
                let domain = &membership.domain;
                match membership.subject {
                    service_surface::ServiceMembershipSubject::Input(index) => {
                        let _ = write!(
                            Fnv1aWriter(&mut hash),
                            "\ninput-membership:{index}:{path:?}:{domain:?}"
                        );
                    }
                    service_surface::ServiceMembershipSubject::NormalInput(index) => {
                        let _ = write!(
                            Fnv1aWriter(&mut hash),
                            "\nnormal-input-membership:{index}:{path:?}:{domain:?}"
                        );
                    }
                    service_surface::ServiceMembershipSubject::NormalResult => {
                        // Existing provider reports committed the original record's Debug spelling.
                        let _ = write!(
                            Fnv1aWriter(&mut hash),
                            "\nnormal-membership:ServiceNormalResultMembership {{ path: {path:?}, domain: {domain:?} }}"
                        );
                    }
                }
            }
            let mut result_claims = method.result_claims.iter().collect::<Vec<_>>();
            result_claims.sort_by(|left, right| left.domain.cmp(&right.domain));
            for claim in result_claims {
                let _ = write!(
                    Fnv1aWriter(&mut hash),
                    "\nmrc:{}/{}",
                    claim.domain,
                    claim.effective_carry
                );
            }
            for calling in self
                .schema
                .calling_for_requirement(method.requirement_identity)
            {
                let fingerprint = calling.plan.report_fingerprint;
                let _ = write!(
                    Fnv1aWriter(&mut hash),
                    "/calling:{:?}:{fingerprint:016x}",
                    calling.abi
                );
            }
        }
        let mut rows: Vec<&ProviderPlanRow> = self.rows.iter().collect();
        rows.sort_by(|left, right| {
            left.method.cmp(&right.method).then_with(|| {
                self.identities
                    .text(left.requirement_identity)
                    .cmp(self.identities.text(right.requirement_identity))
            })
        });
        for row in rows {
            let _ = write!(
                Fnv1aWriter(&mut hash),
                "\nr:{}/{}/declared:{}/calling:{:?}/lifetimes:{:?}/stack:{}/",
                row.method,
                self.identities.text(row.requirement_identity),
                self.identities.text(row.declared_requirement_identity),
                row.calling_signature,
                row.requirement_lifetime_partition,
                row.admitted_same_stack_bytes,
            );
            match &row.binding {
                ProviderBinding::Import { evaluated } => {
                    let locator = evaluated.locator();
                    let _ = write!(
                        Fnv1aWriter(&mut hash),
                        "EvaluatedImport:{:016x}/",
                        locator.non_authoritative_compatibility_fingerprint(),
                    );
                    write_hex_bytes(&mut hash, &evaluated.receipt().identity_digest());
                }
                ProviderBinding::CompilerIntrinsic { machine, .. } => {
                    let _ = write!(
                        Fnv1aWriter(&mut hash),
                        "CompilerIntrinsic {{ machine: {machine:?} }}"
                    );
                }
                ProviderBinding::CheckedAdapter {
                    machine_identity,
                    machine_package_identity,
                } => {
                    hash.bytes(b"CheckedAdapter:");
                    hash.bytes(self.identity_text(*machine_identity).as_bytes());
                    write_package_identity(
                        &mut hash,
                        "checked-adapter-package",
                        *machine_package_identity,
                    );
                }
                binding => {
                    let _ = write!(Fnv1aWriter(&mut hash), "{binding:?}");
                }
            }
        }
        hash.bytes(self.schema_identity_digest().as_bytes());
        hash.finish()
    }

    pub fn selection_order(&self, other: &ProviderPlan) -> std::cmp::Ordering {
        self.selection_order_prefix(other)
            .then_with(|| self.report_fingerprint().cmp(&other.report_fingerprint()))
    }

    pub(crate) fn selection_order_with_fingerprints(
        &self,
        left_fingerprint: u64,
        other: &ProviderPlan,
        right_fingerprint: u64,
    ) -> std::cmp::Ordering {
        self.selection_order_prefix(other)
            .then_with(|| left_fingerprint.cmp(&right_fingerprint))
    }

    fn selection_order_prefix(&self, other: &ProviderPlan) -> std::cmp::Ordering {
        self.name
            .cmp(&other.name)
            .then_with(|| {
                self.origin_package_identity
                    .cmp(&other.origin_package_identity)
            })
            .then_with(|| {
                self.provider_type_package_identity
                    .cmp(&other.provider_type_package_identity)
            })
            .then_with(|| {
                self.schema
                    .declaration
                    .trait_package_identity
                    .cmp(&other.schema.declaration.trait_package_identity)
            })
    }

    pub fn validate_against_schema(&self) -> Vec<String> {
        let mut errors = self.validate_candidate_against_schema();
        for method in &self.schema.declaration.methods {
            let count = self
                .rows
                .iter()
                .filter(|row| self.schema.row_binds_method(row, method, &self.identities))
                .count();
            if count == 0
                && !self
                    .schema
                    .identity_text(method.requirement_identity)
                    .contains("$T")
            {
                errors.push(format!(
                    "plan `{}` does not bind `{}::{}`",
                    self.name,
                    self.schema
                        .identity_text(self.schema.declaration.trait_name),
                    method.name
                ));
            }
        }
        errors
    }

    pub fn validate_candidate_against_schema(&self) -> Vec<String> {
        let mut errors = Vec::new();
        if self
            .provider_declaration
            .as_ref()
            .is_some_and(String::is_empty)
        {
            errors.push("selected provider has an empty selecting declaration".to_owned());
        }
        if !self.row_numeric_realizations.is_empty()
            && self.row_numeric_realizations.len() != self.rows.len()
        {
            errors.push("selected provider has incomplete external row declarations".to_owned());
        }
        if let Err(reason) = self.schema.validate_receiver_applications() {
            errors.push(format!(
                "plan `{}` has an invalid applied receiver roster: {reason}",
                self.name
            ));
        }
        if self.name.is_empty() {
            errors.push("provider plan has no exact selection name".to_owned());
        }
        if self
            .schema
            .identity_text(self.schema.declaration.trait_name)
            .is_empty()
        {
            errors.push(format!(
                "plan `{}` schema has no exact boundary-slot identity",
                self.name
            ));
        }
        for (method_index, method) in self.schema.declaration.methods.iter().enumerate() {
            let context = || {
                format!(
                    "plan `{}` schema method `{}::{}`",
                    self.name,
                    self.schema
                        .identity_text(self.schema.declaration.trait_name),
                    method.name
                )
            };
            if self
                .schema
                .calling_for_requirement(method.requirement_identity)
                .iter()
                .any(|application| application.plan.commitment.is_zero())
            {
                errors.push(format!(
                    "{} retains an empty calling-plan commitment",
                    context()
                ));
            }
            if method.name.is_empty() {
                errors.push(format!(
                    "plan `{}` schema `{}` has a method with no readable drift name",
                    self.name,
                    self.schema
                        .identity_text(self.schema.declaration.trait_name),
                ));
            }
            if method.requirement_owner.is_empty() {
                errors.push(format!("{} has no exact requirement owner", context()));
            }
            if !method.requirement_identity.is_valid() {
                errors.push(format!("{} has no exact requirement identity", context()));
            } else if let Some(previous_index) = self.schema.declaration.methods[..method_index]
                .iter()
                .position(|previous| previous.requirement_identity == method.requirement_identity)
            {
                errors.push(format!(
                    "plan `{}` schema methods at indexes {previous_index} and {method_index} repeat exact requirement identity `{}`",
                    self.name, self.schema.identity_text(method.requirement_identity),
                ));
            }
            if method.parameter_type_identities.len() != method.parameter_count {
                errors.push(format!(
                    "{} declares {} parameters but retains {} exact parameter type identities",
                    context(),
                    method.parameter_count,
                    method.parameter_type_identities.len()
                ));
            }
            for (parameter_index, identity) in method.parameter_type_identities.iter().enumerate() {
                if !identity.is_valid() {
                    errors.push(format!(
                        "{} parameter {} has no exact semantic type identity",
                        context(),
                        parameter_index
                    ));
                }
            }
            for premise in &method.termination_premises {
                if !method.terminates_guarantee {
                    errors.push(format!(
                        "{} retains a progress premise without a termination guarantee",
                        context()
                    ));
                }
                if premise.profile.is_empty() {
                    errors.push(format!(
                        "{} has a progress premise with no exact profile identity",
                        context()
                    ));
                }
                if premise.establishment_routes.is_empty() {
                    errors.push(format!(
                        "{} progress premise `{}` has no authorized establishment route",
                        context(),
                        premise.profile
                    ));
                }
                if premise
                    .establishment_routes
                    .iter()
                    .any(|route| !route.requirement_identity.is_valid())
                {
                    errors.push(format!("{} progress premise `{}` has an establishment route with no exact requirement identity", context(), premise.profile));
                }
                if premise.establishment_routes.iter().any(|route| {
                    route.kind != ServiceProgressEstablishmentRouteKind::BoundaryRequirement
                }) {
                    errors.push(format!(
                        "{} progress premise `{}` has a non-boundary establishment route",
                        context(),
                        premise.profile
                    ));
                }
                let mut normalized_routes = premise.establishment_routes.clone();
                normalized_routes.sort_by(|left, right| {
                    left.kind.cmp(&right.kind).then_with(|| {
                        self.schema
                            .identity_text(left.requirement_identity)
                            .cmp(self.schema.identity_text(right.requirement_identity))
                    })
                });
                normalized_routes.dedup();
                if normalized_routes.len() != premise.establishment_routes.len() {
                    errors.push(format!(
                        "{} progress premise `{}` repeats an establishment route",
                        context(),
                        premise.profile
                    ));
                }
                if let ServiceProgressSubject::Parameter(index) = premise.subject
                    && index >= method.parameter_count
                {
                    errors.push(format!(
                        "{} progress premise names out-of-range parameter {index} of {}",
                        context(),
                        method.parameter_count
                    ));
                }
                if premise
                    .subject_projections
                    .iter()
                    .any(|projection| projection.is_empty())
                {
                    errors.push(format!(
                        "{} progress premise has an empty subject projection identity",
                        context()
                    ));
                }
            }
            for claim in &method.entry_claims {
                if claim.parameter_index >= method.parameter_count {
                    errors.push(format!(
                        "{} entry claim names out-of-range parameter {} of {}",
                        context(),
                        claim.parameter_index,
                        method.parameter_count
                    ));
                }
                if claim.domain.is_empty() {
                    errors.push(format!(
                        "{} entry claim for parameter {} has no exact semantic domain identity",
                        context(),
                        claim.parameter_index
                    ));
                }
                if !claim.carrier_identity.is_valid() {
                    errors.push(format!(
                        "{} entry claim for parameter {} has no exact carrier identity",
                        context(),
                        claim.parameter_index
                    ));
                }
                if claim.effective_carry != language_core::CarryPolicy::STRICT {
                    errors.push(format!(
                        "{} entry claim for parameter {} and domain `{}` is not born-strict",
                        context(),
                        claim.parameter_index,
                        claim.domain
                    ));
                }
            }
            for (index, pair) in method.entry_claims.windows(2).enumerate() {
                let left = (
                    pair[0].parameter_index,
                    self.schema
                        .declaration
                        .identities
                        .text(pair[0].carrier_identity),
                    pair[0].domain.as_str(),
                );
                let right = (
                    pair[1].parameter_index,
                    self.schema
                        .declaration
                        .identities
                        .text(pair[1].carrier_identity),
                    pair[1].domain.as_str(),
                );
                if left >= right {
                    errors.push(format!(
                        "{} entry claims are not strictly increasing at indexes {index} and {}",
                        context(),
                        index + 1
                    ));
                }
            }
            // Result presence describes the logical declaration, including an
            // empty result. Canonical callable admission owns whether normal
            // completion is possible; opaque type identity presence cannot
            // establish that semantic judgment here.
            if method.has_result == !method.result_type_identity.is_valid() {
                errors.push(format!(
                    "{} result presence disagrees with its exact result type identity",
                    context()
                ));
            }
            if method.has_result
                && self
                    .schema
                    .declaration
                    .identities
                    .text(method.result_type_identity)
                    .is_empty()
            {
                errors.push(format!(
                    "{} result has no exact semantic type identity",
                    context()
                ));
            }
            if let Err(reason) = service_surface::ServiceDomainMembership::validate_entries(
                &method.domain_memberships,
                method.parameter_count,
                method.has_result,
            ) {
                errors.push(format!("{} {reason}", context()));
            }
            for claim in &method.result_claims {
                if !method.has_result || !method.result_type_identity.is_valid() {
                    errors.push(format!(
                        "{} retains a result claim without a real result",
                        context()
                    ));
                }
                if claim.domain.is_empty() {
                    errors.push(format!(
                        "{} result claim has no exact semantic domain identity",
                        context()
                    ));
                }
                if claim.effective_carry != language_core::CarryPolicy::STRICT {
                    errors.push(format!(
                        "{} result claim for domain `{}` is not born-strict",
                        context(),
                        claim.domain
                    ));
                }
            }
            for (index, pair) in method.result_claims.windows(2).enumerate() {
                if pair[0].domain.as_str() >= pair[1].domain.as_str() {
                    errors.push(format!(
                        "{} result claims are not strictly increasing at indexes {index} and {}",
                        context(),
                        index + 1
                    ));
                }
            }
            if method.service_reach.iter().any(|name| name.is_empty())
                || method
                    .service_reach
                    .windows(2)
                    .any(|pair| pair[0] >= pair[1])
            {
                errors.push(format!("{} has an invalid service-reach row", context()));
            }
            if let Err(reason) = ServiceSynchronousInvocation::validate_entries(
                &method.synchronous_invocations,
                method.parameter_count,
            ) {
                errors.push(format!("{}: {reason}", context()));
            }
        }
        let mut selected_requirements = self
            .rows
            .iter()
            .map(|row| row.requirement_identity)
            .collect::<Vec<_>>();
        selected_requirements.sort_unstable();
        for pair in selected_requirements
            .windows(2)
            .filter(|pair| pair[0] == pair[1])
        {
            errors.push(format!(
                "plan `{}` repeats selected requirement `{}`",
                self.name,
                self.identities.text(pair[0])
            ));
        }
        for row in &self.rows {
            if !row.declared_requirement_identity.is_valid()
                || self
                    .identities
                    .text(row.declared_requirement_identity)
                    .is_empty()
            {
                errors.push(format!(
                    "plan `{}` row `{}` has no declared method coordinate",
                    self.name, row.method
                ));
            }
            if row.requirement_identity != row.declared_requirement_identity
                && (row.calling_signature.is_none()
                    || !matches!(
                        row.binding,
                        ProviderBinding::Import { .. } | ProviderBinding::Syscall { .. }
                    ))
            {
                errors.push(format!(
                    "plan `{}` row `{}` has no exact native application ABI",
                    self.name, row.method
                ));
            }
            if !row.requirement_identity.is_valid()
                || self.identities.text(row.requirement_identity).is_empty()
            {
                errors.push(format!(
                    "plan `{}` row `{}` has no exact requirement identity",
                    self.name, row.method
                ));
            }
            if application_identity::type_identity::normalize_requirement_lifetime_partition(
                &row.requirement_lifetime_partition,
            ) != row.requirement_lifetime_partition
            {
                errors.push(format!(
                    "plan `{}` row `{}` has a noncanonical requirement lifetime partition",
                    self.name, row.method,
                ));
            }
            match &row.binding {
                ProviderBinding::FunctionField { evaluated } => {
                    if self.target != evaluated.target().target_name()
                        || evaluated.selector().table.requirement_application
                            != self.identities.text(row.requirement_identity).as_bytes()
                    {
                        errors.push(format!("plan `{}` row `{}` has a function field for another target or requirement", self.name, row.method));
                    }
                }
                ProviderBinding::Import { evaluated } => {
                    let locator = evaluated.locator();
                    if self.target != locator.target().target_name() {
                        errors.push(format!(
                            "plan `{}` row `{}` normalized import targets `{}`, but the provider plan targets `{}`",
                            self.name,
                            row.method,
                            locator.target().target_name(),
                            self.target,
                        ));
                    }
                }
                ProviderBinding::Syscall { number } => {
                    if u32::try_from(*number).is_err() {
                        errors.push(format!(
                            "provider binding `{}::{}` has syscall number {number}, but the target syscall plan requires a value in 0..={}",
                            self.schema.identity_text(self.schema.declaration.trait_name),
                            row.method,
                            u32::MAX,
                        ));
                    }
                }
                ProviderBinding::CompilerIntrinsic { machine } => {
                    if machine.is_empty() {
                        errors.push(format!(
                            "plan `{}` row `{}` compiler intrinsic has no exact realization-machine identity",
                            self.name, row.method,
                        ));
                    }
                }
                ProviderBinding::VtableSlot { index } => {
                    if *index < 0 {
                        errors.push(format!(
                            "plan `{}` row `{}` vtable slot index {index} is negative",
                            self.name, row.method,
                        ));
                    }
                }
                ProviderBinding::VtableField { table, field, .. }
                | ProviderBinding::TableFunction { table, field, .. } => {
                    if table.is_empty() {
                        errors.push(format!(
                            "external leaf for `{}::{}` uses a table field, but its first parameter is not a readable borrow of a data declaration",
                            self.schema.identity_text(self.schema.declaration.trait_name),
                            row.method,
                        ));
                    }
                    if field.is_empty() {
                        errors.push(format!(
                            "plan `{}` row `{}` table binding has no exact field identity",
                            self.name, row.method,
                        ));
                    }
                }
                ProviderBinding::CheckedAdapter {
                    machine_identity,
                    machine_package_identity,
                } => {
                    if !machine_identity.is_valid() {
                        errors.push(format!(
                            "plan `{}` row `{}` checked adapter has no exact machine identity",
                            self.name, row.method,
                        ));
                    }
                    if self.provider_type.is_empty() {
                        errors.push(format!(
                            "checked adapter `{}` for `{}::{}` has no nominal provider type; attach it as an ordinary checked machine satisfying {}::{}` and select that provider for the boundary slot",
                            self.identity_text(*machine_identity),
                            self.schema.identity_text(self.schema.declaration.trait_name),
                            row.method,
                            self.schema.identity_text(self.schema.declaration.trait_name),
                            row.method,
                        ));
                    }
                    if *machine_package_identity != self.origin_package_identity {
                        errors.push(format!(
                            "plan `{}` row `{}` checked-adapter package identity does not match the realizing package",
                            self.name, row.method,
                        ));
                    }
                }
            }
        }
        for row in &self.rows {
            if !self
                .schema
                .declaration
                .methods
                .iter()
                .any(|method| self.schema.row_binds_method(row, method, &self.identities))
            {
                errors.push(format!(
                    "plan `{}` binds `{}`, which is not a `{}` method",
                    self.name,
                    row.method,
                    self.schema
                        .identity_text(self.schema.declaration.trait_name)
                ));
            }
        }
        errors
    }
}

#[cfg(test)]
mod digest_tests {
    use super::ProviderPlan;

    #[test]
    fn digests_reflect_field_mutations_immediately() {
        let mut plan = ProviderPlan {
            name: "alpha".to_string(),
            target: "linux_x86_64".to_string(),
            ..ProviderPlan::default()
        };
        let initial_digest = plan.identity_digest();
        let initial_fingerprint = plan.report_fingerprint();
        let initial_schema = plan.schema_identity_digest();

        plan.name = "beta".to_string();
        assert_ne!(plan.identity_digest(), initial_digest);
        assert_ne!(plan.report_fingerprint(), initial_fingerprint);

        let declaration = std::sync::Arc::make_mut(&mut plan.schema.declaration);
        declaration.trait_name = declaration.identities.intern("UpdatedService");
        assert_ne!(plan.schema_identity_digest(), initial_schema);
    }

    #[test]
    fn streaming_report_fingerprint_matches_order_independent_contract_and_rows() {
        use super::{ProviderBinding, ProviderPlanRow, ServiceMethod, ServiceResultClaim};

        let build = |reverse_rows: bool| {
            let mut plan = ProviderPlan {
                name: "posix.fs".to_string(),
                provider_type: "PosixFs".to_string(),
                target: "macos_arm64".to_string(),
                origin_package_identity: semantic_vocabulary::PackageKeyIdentity::from_digest(
                    [0x1a; 32],
                ),
                ..ProviderPlan::default()
            };
            let declaration = std::sync::Arc::make_mut(&mut plan.schema.declaration);
            declaration.trait_name = declaration.identities.intern("Fs");
            let open_req = declaration.identities.intern("Fs::open()");
            let close_req = declaration.identities.intern("Fs::close()");
            declaration.methods.push(ServiceMethod {
                name: "open".to_string(),
                requirement_identity: open_req,
                parameter_count: 2,
                has_result: true,
                service_reach: vec!["Clock".to_string(), "Fs".to_string()],
                result_claims: vec![ServiceResultClaim {
                    domain: "OpenHandle".to_string(),
                    effective_carry: language_core::CarryPolicy::STRICT,
                }],
                ..ServiceMethod::default()
            });
            declaration.methods.push(ServiceMethod {
                name: "close".to_string(),
                requirement_identity: close_req,
                parameter_count: 1,
                has_result: false,
                ..ServiceMethod::default()
            });
            let row_open_req = plan.identities.intern("Fs::open()");
            let row_close_req = plan.identities.intern("Fs::close()");
            let adapter_id = plan.identities.intern("PosixFs::close_adapter");
            let mut rows = vec![
                ProviderPlanRow {
                    method: "open".to_string(),
                    requirement_identity: row_open_req,
                    declared_requirement_identity: row_open_req,
                    calling_signature: None,
                    requirement_lifetime_partition: vec![0, 1],
                    admitted_same_stack_bytes: 4096,
                    binding: ProviderBinding::Syscall { number: 5 },
                },
                ProviderPlanRow {
                    method: "close".to_string(),
                    requirement_identity: row_close_req,
                    declared_requirement_identity: row_close_req,
                    calling_signature: None,
                    requirement_lifetime_partition: Vec::new(),
                    admitted_same_stack_bytes: 0,
                    binding: ProviderBinding::CheckedAdapter {
                        machine_identity: adapter_id,
                        machine_package_identity: plan.origin_package_identity,
                    },
                },
            ];
            if reverse_rows {
                rows.reverse();
            }
            plan.rows = rows;
            plan
        };

        let forward = build(false);
        let reversed = build(true);
        assert_eq!(forward.report_fingerprint(), reversed.report_fingerprint());
        assert_ne!(forward.report_fingerprint(), 0);
    }
}
