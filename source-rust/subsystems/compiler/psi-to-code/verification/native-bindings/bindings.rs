// Build bindings supply one exact native boundary without naming an Omega
// provider. Keeping the evaluated receipt, full service schema, and calling
// plan together is load-bearing: a symbol locator or syscall number alone
// establishes neither the boundary's contract nor permission to execute it.
//
// `RetainedNativeBindings::retain` is the ingestion gate. It rejects duplicate
// boundaries, re-validates every `EvaluatedBindingReceipt` by reconstructing
// its digest from the producer and completed Build occurrence, re-interns
// producer identities into one shared `TerminalIdentityTable`, and interns
// identical `ServiceSchema` payloads by digest.
//
// `CheckedNativeBinding::admit` checks a retained row against the published
// `TerminalModule` and target profile: schema commitment, specialized vs.
// unspecialized callable identity, declared parameter/result types,
// completion/termination/suspension/blocking parity, and (for `FunctionField`
// bindings) external table provenance via `function_field::check_table_issuers`.
// `execution` and `validate_native_binding_realization` then check the
// `BoundaryCallingApplication` (telescope parameters, scalar/owned/reference
// geometry, opaque representation custody, callback context closure, and exact
// physical mechanism match) and mint a `NativeBindingExecution` commitment.
//
// Scope boundary: this crate only verifies retained bindings, calling plans,
// and physical mechanisms. It does not evaluate Build code, choose providers,
// or emit machine code.
//
// Unit tests live in `unit_tests/mod.rs` (receipts, declared types, foreign
// scalar reference ABI, calling-plan width, opaque representation drift, and
// entry table provenance) and `unit_tests/provenance.rs` (`view_extent` and
// `AccessView` wrapper provenance).

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
#[path = "../../targets/layout/src/lib.rs"]
pub mod layout;

mod function_field;
mod result_erasure;
pub use function_field::{FunctionFieldDispatch, function_field_dispatch, resolve_function_field};

use std::sync::Arc;

use build_providers::plans::{EvaluatedBindingReceipt, EvaluatedNativeBinding, ServiceSchema};
use semantic_vocabulary::BoundaryMachineId;
use terminal_psi::{TerminalIdentityTable, TerminalIdentityTableBuilder};

#[derive(Debug, Clone, Copy)]
pub struct NativeBindingInput<'input> {
    pub boundary: BoundaryMachineId, // Must be unique across a retained batch.
    pub binding: &'input EvaluatedNativeBinding,
    pub identities: &'input TerminalIdentityTable, // Interning table that owns the receipt's producer and requirement IDs.
    pub schema: &'input ServiceSchema,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetainedNativeBinding {
    pub boundary: BoundaryMachineId,
    pub binding: EvaluatedNativeBinding, // Producer/requirement IDs are re-interned into `RetainedNativeBindings::identities`.
    pub schema: Arc<ServiceSchema>, // Deduplicated by `ServiceSchema::identity_digest` across rows.
}

/// Accepted entry, handoff, or foreign export whose external caller supplies
/// a borrowed function table under the entry's checked contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EntryTableSupplier {
    /// Target physical entry or handoff adapter (such as `ProgramEntry` or
    /// `UefiPhysicalEntry`).
    PhysicalEntry {
        machine: semantic_vocabulary::MachineId,
        boundary: Option<BoundaryMachineId>,
    },
    /// Foreign export created by `Build::export_native` (including callback slots
    /// inside exported foreign data tables).
    ForeignExport {
        machine: semantic_vocabulary::MachineId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RetainedNativeBindings {
    pub identities: Arc<TerminalIdentityTable>, // Shared identity table for all `rows` after `retain`.
    pub rows: Arc<[RetainedNativeBinding]>,     // Unique per `BoundaryMachineId`.
    pub entry_table_suppliers: Arc<[EntryTableSupplier]>, // Sorted and deduplicated by `with_entry_table_suppliers`.
}

impl RetainedNativeBindings {
    pub fn with_entry_table_suppliers(mut self, mut suppliers: Vec<EntryTableSupplier>) -> Self {
        if suppliers.len() > 1 && !suppliers.windows(2).all(|pair| pair[0] < pair[1]) {
            if !suppliers.is_sorted() {
                suppliers.sort_unstable();
            }
            suppliers.dedup();
        }
        self.entry_table_suppliers = suppliers.into();
        self
    }

    pub fn inputs(&self) -> Vec<NativeBindingInput<'_>> {
        self.rows
            .iter()
            .map(|row| NativeBindingInput {
                boundary: row.boundary,
                binding: &row.binding,
                identities: &self.identities,
                schema: &row.schema,
            })
            .collect()
    }

    pub fn identity_digest(&self) -> [u8; 32] {
        let mut digest =
            wire::digest_encoder::DomainDigestEncoder::new(b"omega.native-build-bindings.v1\0");
        digest.u64(self.rows.len() as u64);
        for row in self.rows.iter() {
            digest.u64(row.boundary.get());
            digest.raw(&row.binding.receipt().identity_digest());
            digest.raw(row.schema.identity_digest().as_bytes());
        }
        digest.u64(self.entry_table_suppliers.len() as u64);
        for supplier in self.entry_table_suppliers.iter() {
            match *supplier {
                EntryTableSupplier::PhysicalEntry { machine, boundary } => {
                    digest.byte(1);
                    digest.u64(machine.get());
                    digest.u64(boundary.map_or(0, BoundaryMachineId::get));
                }
                EntryTableSupplier::ForeignExport { machine } => {
                    digest.byte(2);
                    digest.u64(machine.get());
                }
            }
        }
        digest.finish()
    }

    pub fn retain(inputs: &[NativeBindingInput<'_>]) -> Result<Self, String> {
        if inputs.is_empty() {
            return Ok(Self::default());
        }
        if has_duplicate_boundaries(inputs) {
            return Err("native Build bindings repeat one exact boundary".into());
        }
        let mut identities = TerminalIdentityTableBuilder::default();
        let mut schemas = RetainedSchemaTable::with_capacity(inputs.len());
        let mut rows = Vec::with_capacity(inputs.len());
        for input in inputs {
            validate_receipt(input.binding, input.identities)?;
            let schema = schemas.intern(input.schema);
            rows.push(RetainedNativeBinding {
                boundary: input.boundary,
                binding: input
                    .binding
                    .reintern_producer(input.identities, &mut identities)?,
                schema,
            });
        }
        Ok(Self {
            identities: Arc::new(identities.build()),
            rows: rows.into(),
            entry_table_suppliers: Arc::from([]),
        })
    }
}

struct RetainedSchemaTable {
    entries: Vec<(
        build_providers::plans::ServiceSchemaDigest,
        Arc<ServiceSchema>,
    )>,
    buckets: Vec<u32>, // Empty for <= 8 schemas (linear scan); otherwise power-of-two open-addressed table storing 1-based entry indices (0 = empty).
}

impl RetainedSchemaTable {
    fn with_capacity(capacity: usize) -> Self {
        // Skip hashing overhead for tiny rosters; cap at u32::MAX / 2 so 1-based u32 indices never overflow.
        let use_buckets = capacity > 8 && capacity <= (u32::MAX as usize / 2);
        let buckets = if use_buckets {
            vec![0u32; capacity.saturating_mul(2).next_power_of_two().max(16)]
        } else {
            Vec::new()
        };
        Self {
            entries: Vec::with_capacity(capacity),
            buckets,
        }
    }

    fn intern(&mut self, schema: &ServiceSchema) -> Arc<ServiceSchema> {
        let digest = schema.identity_digest();
        if self.buckets.is_empty() {
            if let Some((_, existing)) = self.entries.iter().find(|(key, _)| *key == digest) {
                return Arc::clone(existing);
            }
            let arc = Arc::new(schema.clone());
            self.entries.push((digest, Arc::clone(&arc)));
            return arc;
        }
        // The schema digest is already cryptographic, so its low 64 bits make a uniform probe index without extra hashing.
        let mask = self.buckets.len() - 1;
        let bytes = digest.as_bytes();
        let mut slot = (u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]) as usize)
            & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                let index = self.entries.len();
                let arc = Arc::new(schema.clone());
                self.entries.push((digest, Arc::clone(&arc)));
                self.buckets[slot] = (index + 1) as u32;
                return arc;
            }
            let (existing_digest, existing_schema) = &self.entries[(entry - 1) as usize];
            if *existing_digest == digest {
                return Arc::clone(existing_schema);
            }
            slot = (slot + 1) & mask;
        }
    }
}

pub fn validate_receipt(
    binding: &EvaluatedNativeBinding,
    identities: &TerminalIdentityTable,
) -> Result<(), String> {
    let receipt = binding.receipt();
    let producer = identities
        .text(receipt.producer_callable_identity())
        .filter(|identity| !identity.is_empty())
        .ok_or("native Build receipt lost its exact producer")?;
    let origin = receipt
        .build_origin()
        .ok_or("native binding has no completed Build occurrence")?;
    if receipt.producer_package().is_none()
        || receipt.locator_identity_digest() != binding.identity_digest()
    {
        return Err("native Build receipt changed its supplier or locator".into());
    }
    // Reconstruct the receipt into a fresh identity table and compare digests so
    // any tampered field or stale identity index fails closed.
    let mut reconstructed_identities = TerminalIdentityTableBuilder::default();
    let mut reconstructed = EvaluatedBindingReceipt::from_evaluation(
        receipt.producer_package(),
        producer,
        &mut reconstructed_identities,
        receipt.producer_closure_digest(),
        receipt.evaluator_semantics_marker(),
        receipt.evaluation_usage(),
        receipt.evaluation_digest(),
        receipt.materializer_schema_version(),
        receipt.materialization_digest(),
        receipt.locator_identity_digest(),
    )?;
    let mut reconstructed_origin = origin.clone();
    let requirement = identities
        .text(origin.requirement_identity)
        .filter(|identity| !identity.is_empty())
        .ok_or("native Build receipt lost its exact requirement")?;
    reconstructed_origin.requirement_identity = reconstructed_identities.intern(requirement);
    reconstructed = reconstructed
        .with_build_origin(reconstructed_origin, reconstructed_identities.as_table())?;
    if reconstructed.identity_digest() != receipt.identity_digest() {
        return Err("native Build receipt does not match its retained evaluation".into());
    }
    // Reconstruct and verify both the binding mechanism and its receipt.
    match binding {
        EvaluatedNativeBinding::FunctionField(field) => {
            build_providers::plans::EvaluatedFunctionField::from_retained_evidence(
                field.target(),
                Box::new(field.selector().clone()),
                receipt.clone(),
            )?;
        }
        EvaluatedNativeBinding::Import(import) => {
            build_providers::plans::EvaluatedForeignImport::from_retained_evidence(
                import.locator().clone(),
                receipt.clone(),
            )?;
        }
        EvaluatedNativeBinding::Syscall(syscall) => {
            build_providers::plans::EvaluatedForeignSyscall::from_retained_evidence(
                syscall.target(),
                u64::try_from(syscall.number()).map_err(|_| "native syscall number is negative")?,
                receipt.clone(),
            )?;
        }
    }
    Ok(())
}

fn validate_schema_declaration(schema: &ServiceSchema, checked: [u8; 32]) -> Result<(), String> {
    schema
        .declaration
        .validate_receiver_applications()
        .map_err(str::to_owned)?;
    if checked == [0; 32] || checked != schema.declaration.declaration_commitment() {
        return Err("native binding service schema differs from the checked declaration".into());
    }
    Ok(())
}

/// A Build binding verified against its declaration in the Psi module.
pub struct CheckedNativeBinding<'input> {
    caller_stack_bytes: u64, // Admitted same-stack budget from the verified `ServiceMethod`.
    row: &'input RetainedNativeBinding,
    module: &'input terminal_psi::TerminalModule,
    profile: target::TargetProfile,
    boundary: &'input terminal_psi::BoundaryMachineDeclaration,
}

impl<'input> CheckedNativeBinding<'input> {
    pub fn caller_stack(
        &self,
        execution: target_vocabulary::NativeBindingExecution,
    ) -> Result<target_vocabulary::NativeBindingStack, String> {
        target_vocabulary::NativeBindingStack::for_requirement(
            self.profile,
            execution,
            self.caller_stack_bytes,
        )
    }

    pub fn boundary(&self) -> &terminal_psi::BoundaryMachineDeclaration {
        self.boundary
    }

    pub fn execution(
        &self,
        application: &calling_conventions::BoundaryCallingApplication,
    ) -> Result<target_vocabulary::NativeBindingExecution, String> {
        validate_native_calling(
            self.row,
            self.module,
            self.profile,
            self.boundary,
            application,
        )
    }

    pub fn admit(
        row: &'input RetainedNativeBinding,
        retained: &RetainedNativeBindings,
        module: &'input terminal_psi::TerminalModule,
        profile: target::TargetProfile,
    ) -> Result<Self, String> {
        let contract = Self::admit_requirement(row, &retained.identities, module, profile)?;
        if let EvaluatedNativeBinding::FunctionField(field) = &row.binding {
            function_field::check_table_issuers(
                module,
                contract.boundary,
                field,
                retained,
                profile,
            )?;
        }
        Ok(contract)
    }

    fn admit_requirement(
        row: &'input RetainedNativeBinding,
        identities: &TerminalIdentityTable,
        module: &'input terminal_psi::TerminalModule,
        profile: target::TargetProfile,
    ) -> Result<Self, String> {
        validate_receipt(&row.binding, identities)?;
        if row.binding.target() != profile {
            return Err("binding belongs to another target".into());
        }
        let boundary = module
            .boundary_machine(row.boundary)
            .ok_or_else(|| "binding has no canonical boundary declaration".to_owned())?;
        let declaration = boundary
            .declaration
            .as_ref()
            .ok_or_else(|| "binding has no checked requirement contract".to_owned())?;
        validate_schema_declaration(&row.schema, declaration.service_declaration)?;
        let callable = module
            .identities
            .text(declaration.source.callable)
            .filter(|text| !text.is_empty())
            .ok_or_else(|| "binding requirement lost its exact callable identity".to_owned())?;
        let origin = row
            .binding
            .receipt()
            .build_origin()
            .ok_or_else(|| "binding lost its Build occurrence".to_owned())?;
        if identities.text(origin.requirement_identity) != Some(callable) {
            return Err("receipt designates another exact requirement".into());
        }
        let schema_callable = match &declaration.source.specialization {
            Some(application) => {
                if application.capture.is_some()
                    || application.template != application.template_entry
                    || declaration.method_arguments.is_empty()
                {
                    return Err("specialized native requirement lost its closed application".into());
                }
                let abi = module.calling_abi_identity(row.boundary)?;
                if !declaration.matches_calling_abi(&module.identities, &abi)? {
                    return Err(
                        "specialized native requirement does not match its template ABI".into(),
                    );
                }
                module
                    .identities
                    .text(application.template_callable)
                    .filter(|text| !text.is_empty())
                    .ok_or_else(|| {
                        "specialized native requirement lost its template callable identity"
                            .to_owned()
                    })?
            }
            None => {
                if !declaration.method_arguments.is_empty() {
                    return Err(
                        "unspecialized native requirement carried unexpected static arguments"
                            .into(),
                    );
                }
                callable
            }
        };
        let target_id = row
            .schema
            .declaration
            .identities
            .id_at(schema_callable)
            .or_else(|| {
                let base = schema_callable
                    .rsplit_once('#')
                    .filter(|(_, suffix)| {
                        !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
                    })
                    .map(|(base, _)| base)?;
                row.schema.declaration.identities.id_at(base)
            });
        let mut methods = row
            .schema
            .declaration
            .methods
            .iter()
            .filter(|method| target_id == Some(method.requirement_identity));
        let method = methods
            .next()
            .filter(|_| methods.next().is_none())
            .ok_or_else(|| {
                format!(
                    "full service schema has no unique exact requirement for `{}`",
                    application_identity::type_identity::callable_display_signature(
                        schema_callable
                    )
                )
            })?;
        terminal_semantics::validate_boundary_memberships(module, boundary, method)?;
        if method.completion != boundary.completion {
            return Err("native requirement changes its declared completion".into());
        }
        if boundary.unconditional_termination
            != (method.terminates_guarantee && method.termination_premises.is_empty())
        {
            return Err("native requirement changes its declared termination guarantee".into());
        }
        if method.may_suspend != declaration.source.published_may_suspend {
            return Err("native requirement changes its declared suspension behavior".into());
        }
        if method.may_block != declaration.source.published_may_block {
            return Err("native requirement changes its declared blocking behavior".into());
        }
        if declaration.source.specialization.is_some() {
            validate_specialized_native_declared_types(
                &row.schema,
                method,
                &declaration.source.parameter_types,
                declaration.source.result_type,
                &boundary.result,
                &module.identities,
            )?;
        } else {
            validate_native_declared_types(
                method,
                &declaration.source.parameter_types,
                declaration.source.result_type,
                &boundary.result,
                &module.identities,
            )?;
        }
        Ok(Self {
            caller_stack_bytes: method.admitted_same_stack_bytes,
            row,
            module,
            profile,
            boundary,
        })
    }
}

fn validate_native_declared_types(
    method: &build_providers::plans::ServiceMethod,
    parameter_types: &[terminal_psi::TerminalIdentityIndex],
    result_type: terminal_psi::TerminalIdentityIndex,
    result: &terminal_psi::BoundaryMachineResult,
    identities: &TerminalIdentityTable,
) -> Result<(), String> {
    if method.parameter_count != parameter_types.len()
        || method.parameter_type_identities.len() != method.parameter_count
    {
        return Err("native requirement changes its declared parameter roster".into());
    }
    if !method.has_result && (!result.is_unit() || method.result_type_identity.is_valid()) {
        return Err("native requirement with an omitted result must retain exact Unit".into());
    }
    let parameters = parameter_types
        .iter()
        .enumerate()
        .map(|(ordinal, identity)| {
            identities
                .text(*identity)
                .filter(|identity| !identity.is_empty())
                .ok_or_else(|| format!("native parameter {ordinal} lost its exact declared type"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let result_text = identities
        .text(result_type)
        .filter(|identity| !identity.is_empty())
        .ok_or("native result lost its exact declared type")?;
    let signature =
        service_surface::declared_type_signature(parameters.iter().copied(), result_text)?;
    if method.declared_type_signature == [0; 32] || method.declared_type_signature != signature {
        let readable_parameters = parameters
            .iter()
            .map(|parameter| application_identity::type_identity::display_type(parameter))
            .collect::<Vec<_>>()
            .join(", ");
        let readable_result = application_identity::type_identity::display_type(result_text);
        return Err(format!(
            "native declared types differ from their authenticated service signature (({readable_parameters}) -> {readable_result})"
        ));
    }
    Ok(())
}

fn validate_specialized_native_declared_types(
    schema: &ServiceSchema,
    method: &build_providers::plans::ServiceMethod,
    parameter_types: &[terminal_psi::TerminalIdentityIndex],
    result_type: terminal_psi::TerminalIdentityIndex,
    result: &terminal_psi::BoundaryMachineResult,
    identities: &TerminalIdentityTable,
) -> Result<(), String> {
    if method.parameter_count != parameter_types.len()
        || method.parameter_type_identities.len() != method.parameter_count
    {
        return Err("native requirement changes its declared parameter roster".into());
    }
    if !method.has_result && (!result.is_unit() || method.result_type_identity.is_valid()) {
        return Err("native requirement with an omitted result must retain exact Unit".into());
    }
    for (ordinal, identity) in parameter_types.iter().enumerate() {
        identities
            .text(*identity)
            .filter(|identity| !identity.is_empty())
            .ok_or_else(|| format!("native parameter {ordinal} lost its exact declared type"))?;
    }
    identities
        .text(result_type)
        .filter(|identity| !identity.is_empty())
        .ok_or("native result lost its exact declared type")?;
    for (ordinal, &identity) in method.parameter_type_identities.iter().enumerate() {
        if schema.identity_text(identity).is_empty() {
            return Err(format!(
                "specialized native parameter {ordinal} lost its template type"
            ));
        }
    }
    if method.has_result && schema.identity_text(method.result_type_identity).is_empty() {
        return Err("specialized native result lost its template type".into());
    }
    if method.declared_type_signature == [0; 32] {
        return Err("specialized native template lost its authenticated service signature".into());
    }
    Ok(())
}

pub fn validate_native_binding_execution(
    row: &RetainedNativeBinding,
    retained: &RetainedNativeBindings,
    module: &terminal_psi::TerminalModule,
    profile: target::TargetProfile,
    application: &calling_conventions::BoundaryCallingApplication,
) -> Result<target_vocabulary::NativeBindingExecution, String> {
    CheckedNativeBinding::admit(row, retained, module, profile)?.execution(application)
}

fn validate_native_calling(
    row: &RetainedNativeBinding,
    module: &terminal_psi::TerminalModule,
    profile: target::TargetProfile,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    application: &calling_conventions::BoundaryCallingApplication,
) -> Result<target_vocabulary::NativeBindingExecution, String> {
    let abi = module.calling_abi_identity(row.boundary)?;
    if application.abi != abi
        || application.target != profile.native_target()
        || (application.dispatch_only_formal.is_some()
            && !matches!(row.binding, EvaluatedNativeBinding::FunctionField(_)))
    {
        return Err("calling application changed its exact ABI, target or dispatch".into());
    }
    validate_native_calling_plan(application)?;
    row.schema
        .validate_calling_applications()
        .map_err(str::to_owned)?;
    for retained in row.schema.calling_applications.iter().filter(|calling| {
        row.schema.identity_text(calling.requirement)
            == application.abi.requirement_identity.as_ref()
    }) {
        if retained.abi != application.abi
            || retained.plan.report_fingerprint != application.report_fingerprint
            || retained.plan.commitment.as_bytes() != application.commitment
            || retained.plan.promise.as_bytes() != application.plan.contract_commitment_digest()
        {
            return Err("native schema changed its retained calling application".into());
        }
    }
    let telescope = calling_conventions::TerminalCallingTelescope::for_application(
        module,
        row.boundary,
        application,
    )?;
    let parameters = application
        .signature
        .native_parameters
        .span(application.signature.native_parameter_rows)
        .ok_or("calling application has stale parameter storage")?;
    if parameters != telescope.parameters.as_slice() {
        return Err("calling application differs from the canonical argument telescope".into());
    }
    validate_native_geometry(module, profile, boundary, application)?;
    if !telescope.binders.is_empty()
        && (!application.callback_context_closed
            || application.callback_context.binders.len() != telescope.binders.len()
            || application
                .callback_context
                .binders
                .iter()
                .zip(&telescope.binders)
                .any(|(actual, expected)| {
                    actual.binder != expected.binder || actual.requirement != expected.requirement
                })
            || application.plan.plan().call.callback_materializations.len()
                != telescope.binders.len())
    {
        return Err(
            "native Build callbacks need a closed calling context and exact binder materializations"
                .into(),
        );
    }
    let declaration = boundary
        .declaration
        .as_ref()
        .ok_or("native binding lost its checked requirement")?;
    target_vocabulary::NativeBindingExecution::from_commitments(
        row.binding.receipt().identity_digest(),
        declaration.source.contract,
        application.commitment,
    )
    .ok_or_else(|| "native binding has an incomplete admitted commitment".into())
}

fn validate_native_calling_plan(
    application: &calling_conventions::BoundaryCallingApplication,
) -> Result<(), String> {
    // Verify placements match declared value geometry; a plan can be internally
    // valid yet use the wrong width for this requirement.
    calling_conventions::BoundaryCallingApplicationCandidate {
        abi: application.abi.clone(),
        calling_owner_application: application.calling_owner_application.clone(),
        requirement_identity: application.requirement_identity.clone(),
        target: application.target,
        report_fingerprint: application.report_fingerprint,
        commitment: application.commitment,
        plan: application.plan.plan().clone(),
        dispatch_only_formal: application.dispatch_only_formal,
        signature: application.signature.clone(),
        opaque_applications: application.opaque_applications.clone(),
        callback_context: application.callback_context.clone(),
        callback_context_closed: application.callback_context_closed,
    }
    .validate()?;
    Ok(())
}

/// Verifies the evaluated mechanism alongside its contract and calling plan.
pub fn validate_native_binding_realization(
    row: &RetainedNativeBinding,
    retained: &RetainedNativeBindings,
    module: &terminal_psi::TerminalModule,
    profile: target::TargetProfile,
    application: &calling_conventions::BoundaryCallingApplication,
    binding: &target_vocabulary::NormalizedForeignCallBinding,
) -> Result<target_vocabulary::NativeBindingExecution, String> {
    let contract = CheckedNativeBinding::admit(row, retained, module, profile)?;
    let execution = contract.execution(application)?;
    if binding.boundary_entry_plan != *application.plan.plan()
        || !binding.has_valid_entry_mechanism()
    {
        return Err("native binding changed its exact physical calling plan".into());
    }
    let boundary = contract.boundary();
    let declared_identity = module.identities.text(boundary.identity);
    let mechanism_matches = match (&row.binding, &binding.mechanism) {
        (
            EvaluatedNativeBinding::Import(evaluated),
            target_vocabulary::NormalizedForeignCallMechanism::BuildImport {
                stack,
                locator,
                receipt,
                requirement_identity,
            },
        ) => {
            *stack == contract.caller_stack(execution)?
                && evaluated.locator() == locator
                && *receipt == execution.receipt()
                && declared_identity == Some(requirement_identity.as_ref())
        }
        (
            EvaluatedNativeBinding::FunctionField(field),
            target_vocabulary::NormalizedForeignCallMechanism::Table {
                target,
                byte_offset,
                table_operand,
                dispatch_only,
                source:
                    target_vocabulary::TableBindingSource::BuildBinding {
                        stack,
                        receipt,
                        requirement_identity,
                    },
            },
        ) => {
            let dispatch = function_field_dispatch(module, boundary, field, application)?;
            *stack == contract.caller_stack(execution)?
                && *target == profile
                && *receipt == execution.receipt()
                && declared_identity == Some(requirement_identity.as_ref())
                && *byte_offset == dispatch.byte_offset
                && *table_operand == dispatch.table_operand
                && *dispatch_only == dispatch.dispatch_only
        }
        (
            EvaluatedNativeBinding::Syscall(evaluated),
            target_vocabulary::NormalizedForeignCallMechanism::SystemCall(syscall),
        ) => {
            evaluated.target() == syscall.target
                && evaluated.number() == syscall.number
                && declared_identity == Some(syscall.requirement_identity.as_ref())
        }
        _ => false,
    };
    if !mechanism_matches
        || !binding.matches_execution(target_vocabulary::ExternalExecutionBinding::NativeBinding(
            execution,
        ))
    {
        return Err(
            "native binding changed its evaluated locator, syscall or execution receipt".into(),
        );
    }
    Ok(execution)
}

fn validate_native_geometry(
    module: &terminal_psi::TerminalModule,
    profile: target::TargetProfile,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    application: &calling_conventions::BoundaryCallingApplication,
) -> Result<(), String> {
    use calling_conventions::BoundaryValueClass;
    let scalar = |kind: semantic_vocabulary::ScalarType, root: u16| -> Result<(), String> {
        let expected = calling_conventions::terminal_layout::scalar_shape(kind)
            .map_err(|error| format!("native scalar layout is unavailable: {error:?}"))?;
        let actual = application
            .signature
            .shapes
            .get(usize::from(root))
            .ok_or("native scalar has no retained value shape")?;
        let class = match expected.class {
            calling_conventions::ValueClass::Integer => BoundaryValueClass::Integer,
            calling_conventions::ValueClass::Float => BoundaryValueClass::Float,
            calling_conventions::ValueClass::IntegerAggregate
            | calling_conventions::ValueClass::Vector128
            | calling_conventions::ValueClass::BorrowedReference
            | calling_conventions::ValueClass::BorrowedScalarReference
            | calling_conventions::ValueClass::HomogeneousFloatAggregate { .. }
            | calling_conventions::ValueClass::SystemVAggregate { .. } => {
                return Err("native scalar has no scalar calling class".into());
            }
        };
        if actual.class != class
            || u32::from(actual.byte_size) != expected.byte_size
            || actual.alignment != expected.alignment
        {
            return Err("native scalar calling shape differs from its canonical carrier".into());
        }
        Ok(())
    };
    let mut matched_opaques = Vec::<crate::layout::BoundaryOpaqueOccurrence>::new();
    let mut cached_geometry: Option<calling_conventions::terminal_layout::NativeGeometry<'_>> =
        None;
    enum OpaqueSelectionLookup {
        SortedDirect,
        SortedCopy(Vec<semantic_vocabulary::StructuralTypeId>),
    }

    // Build a sorted lookup lazily only when the module has more than 8 opaque
    // representations so small modules stay allocation-free.
    let mut opaque_selection_types: Option<OpaqueSelectionLookup> = None;
    let mut owned = |kind: semantic_vocabulary::StructuralTypeId,
                     root: u16|
     -> Result<(), String> {
        let shape = module
            .structural_type(kind)
            .ok_or("native owned value has no canonical type")?;
        let has_opaque_selection = if module.types.opaque_representations.len() > 8 {
            let lookup = opaque_selection_types.get_or_insert_with(|| {
                if module
                    .types
                    .opaque_representations
                    .is_sorted_by_key(|row| row.opaque)
                {
                    OpaqueSelectionLookup::SortedDirect
                } else {
                    let mut types = module
                        .types
                        .opaque_representations
                        .iter()
                        .map(|row| row.opaque)
                        .collect::<Vec<_>>();
                    types.sort_unstable();
                    types.dedup();
                    OpaqueSelectionLookup::SortedCopy(types)
                }
            });
            match lookup {
                OpaqueSelectionLookup::SortedDirect => module
                    .types
                    .opaque_representations
                    .binary_search_by_key(&kind, |row| row.opaque)
                    .is_ok(),
                OpaqueSelectionLookup::SortedCopy(sorted) => sorted.binary_search(&kind).is_ok(),
            }
        } else {
            module
                .types
                .opaque_representations
                .iter()
                .any(|row| row.opaque == kind)
        };
        if has_opaque_selection
            || matches!(
                shape.shape,
                terminal_psi::StructuralTypeShape::Record { .. }
                    | terminal_psi::StructuralTypeShape::FixedArray { .. }
                    | terminal_psi::StructuralTypeShape::Opaque
                    | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
            )
        {
            return validate_owned_aggregate(
                module,
                profile,
                application,
                kind,
                root,
                &mut matched_opaques,
            );
        }
        if let terminal_psi::StructuralTypeShape::PrimitiveScalar(kind) = shape.shape {
            return scalar(kind, root);
        }
        if !shape.shape.is_view_descriptor()
            && !matches!(
                shape.shape,
                terminal_psi::StructuralTypeShape::Reference { .. }
            )
        {
            return Err(
                "native owned aggregate needs complete canonical field calling correspondence"
                    .into(),
            );
        }
        let actual = application
            .signature
            .shapes
            .get(usize::from(root))
            .ok_or("native descriptor has no retained value shape")?;
        let referent = match shape.shape {
            terminal_psi::StructuralTypeShape::Reference { referent, .. } => module
                .structural_type(referent)
                .map(|referent| &referent.shape),
            terminal_psi::StructuralTypeShape::Opaque
            | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
            | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
            | terminal_psi::StructuralTypeShape::ByteSequence(_)
            | terminal_psi::StructuralTypeShape::ElementView { .. }
            | terminal_psi::StructuralTypeShape::Record { .. }
            | terminal_psi::StructuralTypeShape::FixedArray { .. }
            | terminal_psi::StructuralTypeShape::Sum { .. }
            | terminal_psi::StructuralTypeShape::Mixed { .. }
            | terminal_psi::StructuralTypeShape::TargetSum { .. }
            | terminal_psi::StructuralTypeShape::AtomicCell(_)
            | terminal_psi::StructuralTypeShape::TypeParameter => None,
        };
        let canonical = || {
            let geometry = match &cached_geometry {
                Some(geometry) => geometry,
                None => cached_geometry.insert(
                    calling_conventions::terminal_layout::NativeGeometry::new(
                        &module.types.structural_types,
                    )
                    .map_err(|error| format!("native type catalog: {error:?}"))?,
                ),
            };
            geometry
                .shape(kind)
                .map_err(|error| format!("native descriptor layout: {error:?}"))
        };
        if !foreign_reference_matches(actual, referent, canonical)? {
            return Err("native descriptor calling shape differs from its canonical type".into());
        }
        Ok(())
    };
    let mut scalars = boundary.scalar_parameters.iter();
    let mut structural = boundary.structural_parameters.iter();
    for (kind, root) in boundary
        .parameter_order
        .iter()
        .zip(&application.signature.parameters)
    {
        match kind {
            terminal_psi::BoundaryParameterKind::Scalar => scalar(
                *scalars
                    .next()
                    .ok_or("native scalar telescope is incomplete")?,
                *root,
            )?,
            terminal_psi::BoundaryParameterKind::Structural => {
                let formal = structural
                    .next()
                    .ok_or("native structural telescope is incomplete")?;
                if formal.access == terminal_psi::StructuralAccess::Owned {
                    owned(formal.structural_type, *root)?;
                }
                // `TerminalCallingTelescope` checks borrowed parameters against foreign descriptors.
            }
        }
    }
    match (&boundary.result, application.signature.result) {
        (terminal_psi::BoundaryMachineResult::Unit, None) => {}
        (terminal_psi::BoundaryMachineResult::Scalar(kind), Some(root)) => {
            scalar(kind.scalar_type, root)?;
        }
        (terminal_psi::BoundaryMachineResult::Structural(kind), Some(root)) => {
            owned(kind.structural_type, root)?;
        }
        (terminal_psi::BoundaryMachineResult::Structural(kind), None) => {
            result_erasure::validate_erased_structural_result(
                boundary,
                kind.structural_type,
                module,
            )?;
        }
        _ => return Err("native calling result differs from its canonical requirement".into()),
    }
    validate_opaque_applications(module, application, &matched_opaques)
}

/// Checks whether a foreign reference matches its required ABI shape. Scalar
/// references cross as a raw address (rebuilt into a 16-byte descriptor inside);
/// all other references keep their canonical shape.
fn foreign_reference_matches(
    actual: &calling_conventions::BoundaryValueShape,
    referent: Option<&terminal_psi::StructuralTypeShape>,
    canonical: impl FnOnce() -> Result<calling_conventions::ValueShape, String>,
) -> Result<bool, String> {
    let scalar_referent = matches!(
        referent,
        Some(terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar))
            if runtime_abi::ScalarStorageCodec::from_scalar(*scalar).is_some()
    );
    let (byte_size, alignment) = if scalar_referent {
        let descriptor = runtime_abi::ScalarReferenceLayout::NATIVE;
        (descriptor.address_byte_size, descriptor.alignment)
    } else {
        let expected = canonical()?;
        (expected.byte_size, expected.alignment)
    };
    Ok(
        actual.class == calling_conventions::BoundaryValueClass::Reference
            && u32::from(actual.byte_size) == byte_size
            && actual.alignment == alignment,
    )
}

fn validate_owned_aggregate(
    module: &terminal_psi::TerminalModule,
    profile: target::TargetProfile,
    application: &calling_conventions::BoundaryCallingApplication,
    kind: semantic_vocabulary::StructuralTypeId,
    root: u16,
    matched_opaques: &mut Vec<crate::layout::BoundaryOpaqueOccurrence>,
) -> Result<(), String> {
    // Use the same storage projection as the calling plan; ABI length cannot
    // stand in for an unresolved extent.
    let extents = |id| {
        Err(terminal_semantics::StorageGeometryError::UnresolvedExtent(
            id,
        ))
    };
    let mut recipes =
        crate::layout::TerminalBoundaryRecipes::new(module, profile.target_name(), &extents);
    let recipe = recipes.value(kind)?;
    let mut expected =
        crate::layout::BoundaryValueLayout::new(crate::layout::LayoutTarget::for_profile(profile)?);
    let (_, canonical) = expected.value_type(recipes.recipes(), recipe)?;
    let actual = calling_conventions::BoundaryValueGraph {
        shapes: &application.signature.shapes,
        fields: &application.signature.fields,
    };
    if !expected.matches_value_with_opaque_occurrences(canonical, &actual, root, matched_opaques) {
        return Err("native owned aggregate differs from its canonical field layout".into());
    }
    Ok(())
}

fn validate_opaque_applications(
    module: &terminal_psi::TerminalModule,
    application: &calling_conventions::BoundaryCallingApplication,
    matched_opaques: &[crate::layout::BoundaryOpaqueOccurrence],
) -> Result<(), String> {
    use application_identity::opaque_representations::OpaqueRepresentationCopyDisposition;
    if application.opaque_applications.len() != matched_opaques.len() {
        return Err(
            "native calling application opaque representation roster differs from its canonical boundary occurrences"
                .into(),
        );
    }
    if matched_opaques.is_empty() {
        return Ok(());
    }
    let mut expected = Vec::with_capacity(matched_opaques.len());
    for occurrence in matched_opaques {
        let selection = module
            .types
            .opaque_representations
            .get(occurrence.selection_ordinal)
            .ok_or("native owned opaque lost its exact canonical representation selection")?;
        expected.push(calling_conventions::BoundaryOpaqueApplication {
            shape_root: occurrence.shape_root,
            application_report_fingerprint: selection.application.application_report_fingerprint,
            selected_application_commitment: selection.application.selected_application_commitment,
            conformance_application_commitment: selection
                .application
                .conformance_application_commitment,
            representation_schema_version: selection.application.schema_version,
            checked_semantic_copy: matches!(
                selection.application.copy_disposition,
                OpaqueRepresentationCopyDisposition::CheckedSemanticCopy
            ),
        });
    }
    check_opaque_application_sets(&expected, &application.opaque_applications)
}

fn opaque_application_key(
    row: &calling_conventions::BoundaryOpaqueApplication,
) -> (u16, u64, [u8; 32], [u8; 32], u16, bool) {
    (
        row.shape_root,
        row.application_report_fingerprint,
        row.selected_application_commitment,
        row.conformance_application_commitment,
        row.representation_schema_version,
        row.checked_semantic_copy,
    )
}

fn has_duplicate_boundaries(inputs: &[NativeBindingInput<'_>]) -> bool {
    const LINEAR_LIMIT: usize = 16;
    if inputs.len() <= 1
        || inputs
            .windows(2)
            .all(|pair| pair[0].boundary < pair[1].boundary)
    {
        return false;
    }
    if inputs.len() <= LINEAR_LIMIT {
        for (index, left) in inputs.iter().enumerate() {
            for right in &inputs[index + 1..] {
                if left.boundary == right.boundary {
                    return true;
                }
            }
        }
        return false;
    }
    let mut boundaries: Vec<_> = inputs.iter().map(|input| input.boundary).collect();
    if !boundaries.is_sorted() {
        boundaries.sort_unstable();
    }
    boundaries.windows(2).any(|rows| rows[0] == rows[1])
}

// Fast path for <= 64 opaque rows avoids heap allocation while tracking
// whether each `actual` slot was matched by more than one `expected` row.
enum SeenOpaqueSlots {
    Inline(u64),
    Heap(Vec<bool>),
}

impl SeenOpaqueSlots {
    fn new(len: usize) -> Self {
        if len <= 64 {
            Self::Inline(0)
        } else {
            Self::Heap(vec![false; len])
        }
    }

    #[inline]
    fn mark(&mut self, index: usize) -> bool {
        match self {
            Self::Inline(mask) => {
                let bit = 1u64 << index;
                let was_seen = (*mask & bit) != 0;
                *mask |= bit;
                was_seen
            }
            Self::Heap(seen) => std::mem::replace(&mut seen[index], true),
        }
    }
}

// Checks exact set equality with no duplicates in either slice while preserving
// error precedence: a missing custody row must be reported before duplicate or
// unmatched rows, regardless of whether we take the small linear path or the
// > 8 binary-search path.
fn check_opaque_application_sets(
    expected: &[calling_conventions::BoundaryOpaqueApplication],
    actual: &[calling_conventions::BoundaryOpaqueApplication],
) -> Result<(), String> {
    if expected == actual
        && (actual.len() <= 1
            || actual
                .windows(2)
                .all(|pair| opaque_application_key(&pair[0]) < opaque_application_key(&pair[1])))
    {
        return Ok(());
    }
    if expected.len() > 8 {
        let mut seen = SeenOpaqueSlots::new(actual.len());
        let mut saw_expected_dup = false;
        if actual
            .windows(2)
            .all(|pair| opaque_application_key(&pair[0]) <= opaque_application_key(&pair[1]))
        {
            for row in expected {
                let key = opaque_application_key(row);
                let Ok(index) = actual.binary_search_by_key(&key, opaque_application_key) else {
                    return Err(
                        "native owned aggregate needs admitted opaque representation custody"
                            .into(),
                    );
                };
                if seen.mark(index) {
                    saw_expected_dup = true;
                }
            }
            if actual.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(
                    "native calling application has duplicate or unmatched opaque representation custody"
                        .into(),
                );
            }
        } else {
            let mut sorted_actual: Vec<&calling_conventions::BoundaryOpaqueApplication> =
                actual.iter().collect();
            sorted_actual.sort_unstable_by_key(|row| opaque_application_key(row));
            for row in expected {
                let key = opaque_application_key(row);
                let Ok(index) = sorted_actual
                    .binary_search_by_key(&key, |candidate| opaque_application_key(candidate))
                else {
                    return Err(
                        "native owned aggregate needs admitted opaque representation custody"
                            .into(),
                    );
                };
                if seen.mark(index) {
                    saw_expected_dup = true;
                }
            }
            if sorted_actual.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(
                    "native calling application has duplicate or unmatched opaque representation custody"
                        .into(),
                );
            }
        }
        if actual.len() != expected.len() || saw_expected_dup {
            return Err(
                "native calling application has duplicate or unmatched opaque representation custody"
                    .into(),
            );
        }
        return Ok(());
    }
    for row in expected {
        if !actual.contains(row) {
            return Err(
                "native owned aggregate needs admitted opaque representation custody".into(),
            );
        }
    }
    for (index, row) in actual.iter().enumerate() {
        if actual[index + 1..].contains(row) || !expected.contains(row) {
            return Err(
                "native calling application has duplicate or unmatched opaque representation custody"
                    .into(),
            );
        }
    }
    Ok(())
}

#[cfg(test)]
mod unit_tests;

#[cfg(test)]
mod set_tests {
    use super::check_opaque_application_sets;

    fn sample_opaque(root: u16) -> calling_conventions::BoundaryOpaqueApplication {
        calling_conventions::BoundaryOpaqueApplication {
            shape_root: root,
            application_report_fingerprint: u64::from(root) + 10,
            selected_application_commitment: [root as u8; 32],
            conformance_application_commitment: [(root as u8).wrapping_add(1); 32],
            representation_schema_version: 1,
            checked_semantic_copy: false,
        }
    }

    #[test]
    fn check_opaque_application_sets_handles_sorted_reversed_missing_and_dups() {
        let sorted: Vec<_> = (1u16..=48).map(sample_opaque).collect();
        assert!(check_opaque_application_sets(&sorted, &sorted).is_ok());

        let mut reversed = sorted.clone();
        reversed.reverse();
        assert!(check_opaque_application_sets(&sorted, &reversed).is_ok());
        assert!(check_opaque_application_sets(&reversed, &sorted).is_ok());

        // Missing custody takes precedence over duplicate check.
        let mut missing = reversed.clone();
        missing[10] = sample_opaque(99);
        assert!(
            check_opaque_application_sets(&sorted, &missing)
                .unwrap_err()
                .contains("needs admitted opaque representation custody")
        );

        // Duplicate in actual is refused.
        let mut dup_actual = sorted.clone();
        dup_actual[20] = dup_actual[5].clone();
        let mut subset_expected = sorted.clone();
        subset_expected[20] = subset_expected[5].clone();
        assert!(
            check_opaque_application_sets(&subset_expected, &dup_actual)
                .unwrap_err()
                .contains("duplicate or unmatched")
        );

        // Duplicate in expected against distinct actual of equal length is refused.
        let mut dup_expected = sorted.clone();
        dup_expected[30] = dup_expected[2].clone();
        assert!(
            check_opaque_application_sets(&dup_expected, &sorted)
                .unwrap_err()
                .contains("duplicate or unmatched")
        );
        assert!(
            check_opaque_application_sets(&dup_expected, &reversed)
                .unwrap_err()
                .contains("duplicate or unmatched")
        );
    }
}
