// We define the `ProviderPlan` carrier — one value per `(provider type, service
// schema, target)` — unifying checked `satisfies` closures and irreducible
// external leaves (`ProviderBinding`) with structural schema coverage checks
// (`validation.rs`) and canonical domain-separated BLAKE3 commitments
// (`ProviderPlanDigest` via `digest_encoder.rs`).
//
// Each plan carries its own interned `ProviderIdentityTable` so identity
// equality and digest encoding compare canonical strings across tables.
// Compact report keys come from the same digest. Selection custody fields
// (`provider_declaration`, `row_numeric_realizations`) are deliberately
// excluded from `identity_digest()` so two owners selecting the same ABI
// implementation share one plan digest, while `SelectedProviderPlanFacts` binds
// those custody fields into its closure digest.
//
// Scope boundary: construction is free and no author-selected trust field
// exists on these types; admission and trust classification belong to
// downstream review receipts.

mod digest_encoder;
mod evaluated_bindings;
#[cfg(test)]
mod retained_inputs_tests;
#[cfg(test)]
pub(crate) mod selected_plan_fixture;
mod service_schemas;
mod validation;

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
    CheckedAdapter {
        machine_identity: ProviderIdentityId,
        machine_package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    },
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
    pub provider_application: ProviderIdentityId, // Interned in `self.identities`.
    pub provider_type_package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    /// Exact selecting declaration and row-aligned external declarations.
    /// These retain selection custody, not a different ABI meaning: the
    /// semantic plan digest excludes them; the selected-closure digest binds them.
    pub provider_declaration: Option<String>,
    pub row_numeric_realizations: Vec<Option<String>>, // Empty, or 1:1 row-aligned with `self.rows`.
    pub target: String,
    pub schema: ServiceSchema,
    pub identities: ProviderIdentityTable, // Owns all `ProviderIdentityId`s in `self.provider_application` and `self.rows`.
    pub rows: Vec<ProviderPlanRow>,
    pub origin_package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub origin_package: String,
}

// Report coordinates are compact lookup keys. Retain the full digest and
// exact plan for evidence checks. Selection rejects zero and collisions.
pub(crate) const fn report_key(digest: &[u8; 32]) -> u64 {
    u64::from_le_bytes(*digest.first_chunk().unwrap())
}

fn visit_sorted<'a, T>(
    items: &'a [T],
    scratch: &mut Vec<&'a T>,
    mut cmp: impl FnMut(&T, &T) -> std::cmp::Ordering,
    mut visit: impl FnMut(&'a T),
) {
    if items.len() <= 1
        || items
            .windows(2)
            .all(|pair| cmp(&pair[0], &pair[1]) != std::cmp::Ordering::Greater)
    {
        for item in items {
            visit(item);
        }
        return;
    }
    scratch.clear();
    scratch.extend(items.iter());
    scratch.sort_by(|left, right| cmp(left, right));
    for &item in scratch.iter() {
        visit(item);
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
        let mut calling_buf = Vec::new();
        self.schema
            .declaration
            .encode_contract(&mut encoder, |method, encoder| {
                self.schema
                    .calling_for_requirement_into(method.requirement_identity, &mut calling_buf);
                encoder.calling_applications(&calling_buf);
            });

        let mut rows_buf = Vec::new();
        encoder.len(self.rows.len());
        visit_sorted(
            &self.rows,
            &mut rows_buf,
            |left, right| {
                left.method
                    .cmp(&right.method)
                    .then_with(|| {
                        self.identities
                            .text(left.requirement_identity)
                            .cmp(self.identities.text(right.requirement_identity))
                    })
                    .then_with(|| {
                        left.requirement_lifetime_partition
                            .cmp(&right.requirement_lifetime_partition)
                    })
            },
            |row| {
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
            },
        );
        encoder.package_identity(self.origin_package_identity);
        encoder
    }

    pub fn report_fingerprint(&self) -> u64 {
        report_key(self.identity_digest().as_bytes())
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
        validation::validate_against_schema(self)
    }

    pub fn validate_candidate_against_schema(&self) -> Vec<String> {
        validation::validate_candidate_against_schema(self)
    }
}

#[cfg(test)]
mod digest_tests {
    use super::ProviderPlan;

    #[test]
    fn report_keys_project_canonical_plan_identity() {
        let mut digest = [0xff; 32];
        digest[..8].copy_from_slice(&[1, 2, 3, 4, 5, 6, 7, 0x88]);
        assert_eq!(super::report_key(&digest), 0x8807_0605_0403_0201);
        let mut plan = ProviderPlan::default();
        plan.provider_application = plan.identities.intern("Alpha");
        let key = plan.report_fingerprint();
        assert_eq!(key.to_le_bytes(), plan.identity_digest().as_bytes()[..8]);
        plan.provider_application = plan.identities.intern("Beta");
        assert_ne!(plan.report_fingerprint(), key);
    }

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
    fn report_key_matches_order_independent_contract_and_rows() {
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
