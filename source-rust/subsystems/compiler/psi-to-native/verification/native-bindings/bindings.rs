//! Build bindings supply one exact boundary without naming a provider.
//! Keep the evaluated receipt and full service schema together; a locator
//! alone establishes neither behavior nor execution permission.

#![forbid(unsafe_code)]

mod function_field;
pub use function_field::{FunctionFieldDispatch, function_field_dispatch, resolve_function_field};

use std::sync::Arc;

use build_providers::plans::{EvaluatedBindingReceipt, EvaluatedNativeBinding, ServiceSchema};
use semantic_vocabulary::BoundaryMachineId;
use terminal_psi::{TerminalIdentityTable, TerminalIdentityTableBuilder};

#[derive(Debug, Clone, Copy)]
pub struct NativeBindingInput<'input> {
    pub boundary: BoundaryMachineId,
    pub binding: &'input EvaluatedNativeBinding,
    pub identities: &'input TerminalIdentityTable,
    pub schema: &'input ServiceSchema,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetainedNativeBinding {
    pub boundary: BoundaryMachineId,
    pub binding: EvaluatedNativeBinding,
    pub schema: Arc<ServiceSchema>,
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
    pub identities: Arc<TerminalIdentityTable>,
    pub rows: Vec<RetainedNativeBinding>,
    pub entry_table_suppliers: Vec<EntryTableSupplier>,
}

impl RetainedNativeBindings {
    pub fn with_entry_table_suppliers(mut self, mut suppliers: Vec<EntryTableSupplier>) -> Self {
        suppliers.sort_unstable();
        suppliers.dedup();
        self.entry_table_suppliers = suppliers;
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
        for row in &self.rows {
            digest.u64(row.boundary.get());
            digest.raw(&row.binding.receipt().identity_digest());
            digest.raw(row.schema.identity_digest().as_bytes());
        }
        digest.u64(self.entry_table_suppliers.len() as u64);
        for supplier in &self.entry_table_suppliers {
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
        let mut identities = TerminalIdentityTableBuilder::default();
        let mut schemas = std::collections::BTreeMap::<
            build_providers::plans::ServiceSchemaDigest,
            Arc<ServiceSchema>,
        >::new();
        let mut rows = Vec::with_capacity(inputs.len());
        let mut boundaries = inputs
            .iter()
            .map(|input| input.boundary)
            .collect::<Vec<_>>();
        boundaries.sort_unstable();
        if boundaries.windows(2).any(|rows| rows[0] == rows[1]) {
            return Err("native Build bindings repeat one exact boundary".into());
        }
        for input in inputs {
            validate_receipt(input.binding, input.identities)?;
            let schema = Arc::clone(
                schemas
                    .entry(input.schema.identity_digest())
                    .or_insert_with(|| Arc::new(input.schema.clone())),
            );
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
            rows,
            entry_table_suppliers: Vec::new(),
        })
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
    caller_stack_bytes: u64,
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
        let mut methods = row.schema.declaration.methods.iter().filter(|method| {
            row.schema.identity_text(method.requirement_identity) == schema_callable
        });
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
        row.schema.identity_text(calling.requirement) == application.abi.requirement_identity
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
            let declared = module
                .boundary_machine(row.boundary)
                .and_then(|boundary| module.identities.text(boundary.identity));
            *stack == contract.caller_stack(execution)?
                && evaluated.locator() == locator
                && *receipt == execution.receipt()
                && declared == Some(requirement_identity.as_str())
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
            let boundary = module
                .boundary_machine(row.boundary)
                .ok_or("function field lost its exact declaration")?;
            let dispatch = function_field_dispatch(module, boundary, field, application)?;
            *stack == contract.caller_stack(execution)?
                && *target == profile
                && *receipt == execution.receipt()
                && module.identities.text(boundary.identity) == Some(requirement_identity.as_str())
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
                && module
                    .boundary_machine(row.boundary)
                    .and_then(|boundary| module.identities.text(boundary.identity))
                    == Some(syscall.requirement_identity.as_str())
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
            _ => return Err("native scalar has no scalar calling class".into()),
        };
        if actual.class != class
            || u32::from(actual.byte_size) != expected.byte_size
            || actual.alignment != expected.alignment
        {
            return Err("native scalar calling shape differs from its canonical carrier".into());
        }
        Ok(())
    };
    let mut matched_opaques = Vec::<layout::BoundaryOpaqueOccurrence>::new();
    let mut owned = |kind: semantic_vocabulary::StructuralTypeId,
                     root: u16|
     -> Result<(), String> {
        let shape = module
            .structural_type(kind)
            .ok_or("native owned value has no canonical type")?;
        let has_opaque_selection = module
            .types
            .opaque_representations
            .iter()
            .any(|row| row.opaque == kind);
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
        let geometry = calling_conventions::terminal_layout::NativeGeometry::new(
            &module.types.structural_types,
        )
        .map_err(|error| format!("native type catalog: {error:?}"))?;
        let referent = match shape.shape {
            terminal_psi::StructuralTypeShape::Reference { referent, .. } => module
                .structural_type(referent)
                .map(|referent| &referent.shape),
            _ => None,
        };
        let canonical = || {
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
            if !terminal_semantics::inhabitation::external_result_is_erased(
                boundary.completion,
                Some(kind.structural_type),
                &module.types.structural_types,
            )? {
                return Err(
                    "native calling result erased a type without external completion".into(),
                );
            }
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
    matched_opaques: &mut Vec<layout::BoundaryOpaqueOccurrence>,
) -> Result<(), String> {
    // Use the same storage projection as the calling plan; ABI length cannot
    // stand in for an unresolved extent.
    let extents = |id| {
        Err(terminal_semantics::StorageGeometryError::UnresolvedExtent(
            id,
        ))
    };
    let mut recipes = layout::TerminalBoundaryRecipes::new(module, profile.target_name(), &extents);
    let recipe = recipes.value(kind)?;
    let mut expected =
        layout::BoundaryValueLayout::new(layout::LayoutTarget::for_profile(profile)?);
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
    matched_opaques: &[layout::BoundaryOpaqueOccurrence],
) -> Result<(), String> {
    use application_identity::opaque_representations::OpaqueRepresentationCopyDisposition;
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
    if application.opaque_applications.len() != expected.len() {
        return Err(
            "native calling application opaque representation roster differs from its canonical boundary occurrences"
                .into(),
        );
    }
    for row in &expected {
        if !application.opaque_applications.contains(row) {
            return Err(
                "native owned aggregate needs admitted opaque representation custody".into(),
            );
        }
    }
    for (index, row) in application.opaque_applications.iter().enumerate() {
        if application.opaque_applications[index + 1..].contains(row) || !expected.contains(row) {
            return Err(
                "native calling application has duplicate or unmatched opaque representation custody"
                    .into(),
            );
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use build_providers::plans::*;

    #[test]
    fn native_declared_types_accept_i32_and_reject_a_different_type() {
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let i32_type = identities.intern("compiler-type(atom(i32))");
        let i64_type = identities.intern("compiler-type(atom(i64))");
        let mut surface_types = ProviderIdentityTable::default();
        let i32_surface = surface_types.intern("i32");
        let method = ServiceMethod {
            parameter_count: 1,
            parameter_type_identities: vec![i32_surface],
            has_result: true,
            result_type_identity: i32_surface,
            declared_type_signature: service_surface::declared_type_signature(
                ["compiler-type(atom(i32))"].into_iter(),
                "compiler-type(atom(i32))",
            )
            .unwrap(),
            ..Default::default()
        };
        let result = terminal_psi::BoundaryMachineResult::Scalar(
            semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 32)
                    .unwrap(),
            )
            .into(),
        );
        validate_native_declared_types(
            &method,
            &[i32_type],
            i32_type,
            &result,
            identities.as_table(),
        )
        .unwrap();
        for (parameters, result_type) in [(vec![i64_type], i32_type), (vec![i32_type], i64_type)] {
            assert!(
                validate_native_declared_types(
                    &method,
                    &parameters,
                    result_type,
                    &result,
                    identities.as_table()
                )
                .unwrap_err()
                .contains("declared types differ")
            );
        }
    }

    #[test]
    fn native_declared_types_reject_changed_input_lifetime_relations() {
        let left = "ref-mut(compiler-type(atom(i64)),region(owner(schema),ordinal(0)))";
        let right = "ref-mut(compiler-type(atom(i64)),region(owner(schema),ordinal(1)))";
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let first = identities.intern(left);
        let second = identities.intern(right);
        let unit = identities.intern("unit");
        let mut surface_types = ProviderIdentityTable::default();
        let left_surface = surface_types.intern(left);
        let right_surface = surface_types.intern(right);
        let method = ServiceMethod {
            parameter_count: 2,
            parameter_type_identities: vec![left_surface, right_surface],
            declared_type_signature: service_surface::declared_type_signature(
                [left, right].into_iter(),
                "unit",
            )
            .unwrap(),
            ..Default::default()
        };
        let result = terminal_psi::BoundaryMachineResult::Unit;
        validate_native_declared_types(
            &method,
            &[first, second],
            unit,
            &result,
            identities.as_table(),
        )
        .unwrap();
        for changed in [[first, first], [second, first]] {
            let error = validate_native_declared_types(
                &method,
                &changed,
                unit,
                &result,
                identities.as_table(),
            )
            .unwrap_err();
            assert!(error.contains("declared types differ"), "{error}");
        }
    }

    #[test]
    fn native_omitted_unit_result_retains_its_declared_type() {
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let unit = identities.intern("unit");
        let scalar = identities.intern("compiler-type(atom(i32))");
        let method = ServiceMethod {
            declared_type_signature: service_surface::declared_type_signature(
                std::iter::empty::<&str>(),
                "unit",
            )
            .unwrap(),
            ..Default::default()
        };
        validate_native_declared_types(
            &method,
            &[],
            unit,
            &terminal_psi::BoundaryMachineResult::Unit,
            identities.as_table(),
        )
        .unwrap();
        assert!(
            validate_native_declared_types(
                &method,
                &[],
                scalar,
                &terminal_psi::BoundaryMachineResult::Unit,
                identities.as_table()
            )
            .unwrap_err()
            .contains("declared types differ")
        );
        let structural = terminal_psi::BoundaryMachineResult::Structural(
            terminal_psi::BoundaryStructuralResultDeclaration {
                structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
            },
        );
        assert!(
            validate_native_declared_types(&method, &[], unit, &structural, identities.as_table())
                .unwrap_err()
                .contains("omitted result must retain exact Unit")
        );
    }

    #[test]
    fn a_foreign_scalar_reference_crosses_as_its_address_alone() {
        use calling_conventions::{BoundaryValueClass, BoundaryValueShape, ValueShape};
        let reference = |byte_size| BoundaryValueShape {
            class: BoundaryValueClass::Reference,
            byte_size,
            alignment: 8,
        };
        let i32_cell = terminal_psi::StructuralTypeShape::PrimitiveScalar(
            semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 32)
                    .unwrap(),
            ),
        );
        let descriptor = || Ok(ValueShape::integer(16, 8));
        assert!(foreign_reference_matches(&reference(8), Some(&i32_cell), descriptor).unwrap());
        // The in-program descriptor itself is not what the foreign side passes.
        assert!(!foreign_reference_matches(&reference(16), Some(&i32_cell), descriptor).unwrap());
        // Any other referent keeps its canonical shape.
        let pointer = || Ok(ValueShape::integer(8, 8));
        assert!(foreign_reference_matches(&reference(8), None, pointer).unwrap());
        assert!(!foreign_reference_matches(&reference(8), None, descriptor).unwrap());
    }

    #[test]
    fn native_calling_placements_must_match_the_declared_value_width() {
        use calling_conventions::{
            BoundaryCallingApplication, BoundarySignatureGeometry, BoundaryValueClass,
            BoundaryValueShape, CallSignature, CallingPolicy, ValueClass, ValueShape,
        };
        let plan_for = |bytes: u16| {
            calling_conventions::evaluate_ordinary_boundary_entry_plan(
                CallingPolicy::MicrosoftX64,
                &CallSignature {
                    parameters: Vec::new(),
                    result: Some(ValueShape {
                        class: ValueClass::Integer,
                        byte_size: u32::from(bytes),
                        alignment: bytes,
                    }),
                },
            )
            .unwrap()
        };
        let mut application = BoundaryCallingApplication {
            abi: semantic_vocabulary::CallingAbiIdentity {
                requirement_identity: "package::Raw::number".into(),
                declaring_application: "package::Raw".into(),
                operands: Vec::new(),
            },
            calling_owner_application: None,
            requirement_identity: "package::Raw::number".into(),
            target: target::NativeTarget::windows_x64(),
            report_fingerprint: 1,
            commitment: [0; 32],
            plan: plan_for(4),
            dispatch_only_formal: None,
            signature: BoundarySignatureGeometry {
                shapes: vec![BoundaryValueShape {
                    class: BoundaryValueClass::Integer,
                    byte_size: 4,
                    alignment: 4,
                }],
                fields: Vec::new(),
                parameters: Vec::new(),
                result: Some(0),
                native_parameters: Default::default(),
                native_parameter_rows: Default::default(),
                callback_layouts: Default::default(),
                callback_layout_rows: Default::default(),
                callback_bindings: Default::default(),
                callback_binding_rows: Default::default(),
            },
            opaque_applications: Vec::new(),
            callback_context: Default::default(),
            callback_context_closed: false,
        };
        application.commitment = application.recomputed_commitment().unwrap();
        validate_native_calling_plan(&application).unwrap();

        // This is a valid 64-bit plan, with an honestly recomputed commitment,
        // but the requirement still returns a 32-bit value.
        application.plan = plan_for(8);
        application.commitment = application.recomputed_commitment().unwrap();
        let error = validate_native_calling_plan(&application).unwrap_err();
        assert!(error.contains("boundary calling plan"), "{error}");
    }

    fn evaluated(with_origin: bool) -> (EvaluatedNativeBinding, TerminalIdentityTable) {
        let mut identities = TerminalIdentityTableBuilder::default();
        let requirement = identities.intern("Raw::number()->u64");
        let receipt = EvaluatedBindingReceipt::from_evaluation(
            semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]),
            "Build::build",
            &mut identities,
            EvaluatedBindingProducerClosureDigest::from_bytes([2; 32]).unwrap(),
            1,
            EvaluatedBindingUsage::from_evaluator(1, 1, 1, 100, 0, 0, 1, 0, 1, 0).unwrap(),
            EvaluatedBindingEvaluationDigest::from_bytes([3; 32]).unwrap(),
            1,
            EvaluatedBindingMaterializationDigest::from_bytes([4; 32]).unwrap(),
            evaluated_syscall_identity_digest(target::TargetProfile::LinuxX64, 39),
        )
        .unwrap();
        let receipt = if with_origin {
            receipt
                .with_build_origin(
                    BuildNativeBindingOrigin {
                        requirement_identity: requirement,
                        source_occurrence_digest: [5; 32],
                        terminal_code: terminal_psi::TerminalPsiIdentity {
                            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes(
                                [6; 32],
                            ),
                        },
                        work_schedule: 1,
                        storage_schedule: 1,
                        observation_digest: [7; 32],
                    },
                    identities.as_table(),
                )
                .unwrap()
        } else {
            receipt
        };
        (
            EvaluatedNativeBinding::Syscall(
                EvaluatedForeignSyscall::from_retained_evidence(
                    target::TargetProfile::LinuxX64,
                    39,
                    receipt,
                )
                .unwrap(),
            ),
            identities.build(),
        )
    }

    #[test]
    fn retained_native_receipts_require_the_original_build_occurrence() {
        let (binding, identities) = evaluated(true);
        validate_receipt(&binding, &identities).unwrap();
        let (unowned, identities) = evaluated(false);
        assert!(
            validate_receipt(&unowned, &identities)
                .unwrap_err()
                .contains("completed Build occurrence")
        );
    }

    #[test]
    fn native_roster_keeps_one_shared_identity_table_and_rejects_competing_rows() {
        let (binding, identities) = evaluated(true);
        let schema = ServiceSchema::default();
        let input = NativeBindingInput {
            boundary: BoundaryMachineId::new(1).unwrap(),
            binding: &binding,
            identities: &identities,
            schema: &schema,
        };
        let retained = RetainedNativeBindings::retain(&[input]).unwrap();
        validate_receipt(&retained.rows[0].binding, &retained.identities).unwrap();
        assert_eq!(
            retained.rows[0].binding.receipt().identity_digest(),
            binding.receipt().identity_digest()
        );
        assert!(
            RetainedNativeBindings::retain(&[input, input])
                .unwrap_err()
                .contains("repeat")
        );
    }

    #[test]
    fn native_schema_cannot_change_declared_reach_or_claims() {
        let mut declaration = ServiceSurface::default();
        declaration.trait_name = declaration.identities.intern("Raw");
        declaration.methods.push(ServiceMethod {
            name: "number".into(),
            requirement_owner: "Raw".into(),
            requirement_identity: declaration.identities.intern("Raw::number()->u64"),
            ..Default::default()
        });
        let original = ServiceSchema::from_declaration(Arc::new(declaration));
        let checked = original.declaration.declaration_commitment();
        validate_schema_declaration(&original, checked).unwrap();
        for change in [0, 1, 2, 3] {
            let mut changed = original.clone();
            let method = &mut Arc::make_mut(&mut changed.declaration).methods[0];
            match change {
                0 => method.service_reach.push("ProcessExit".into()),
                1 => method.synchronous_invocations.push(
                    service_surface::ServiceSynchronousInvocation::Service("Raw::callback".into()),
                ),
                2 => method.result_claims.push(ServiceResultClaim {
                    domain: "Granted".into(),
                    effective_carry: Default::default(),
                }),
                _ => method.declared_type_signature[0] ^= 1,
            }
            assert!(validate_schema_declaration(&changed, checked).is_err());
        }
    }

    #[test]
    fn specialized_native_declared_types_check_template_roster_and_signature() {
        let mut surface = ServiceSurface::default();
        let u64_template = surface.identities.intern("u64");
        let array_template = surface.identities.intern("@[u8; $T0]");
        let mut method = ServiceMethod {
            parameter_count: 2,
            parameter_type_identities: vec![u64_template, array_template],
            has_result: true,
            result_type_identity: u64_template,
            declared_type_signature: service_surface::declared_type_signature(
                ["u64", "@[u8; $T0]"].into_iter(),
                "u64",
            )
            .unwrap(),
            ..Default::default()
        };
        let schema = ServiceSchema::from_declaration(Arc::new(surface));
        let mut identities = TerminalIdentityTableBuilder::default();
        let u64_applied = identities.intern("u64");
        let array_applied = identities.intern("@[u8; 16]");
        let result = terminal_psi::BoundaryMachineResult::Scalar(
            semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    64,
                )
                .unwrap(),
            )
            .into(),
        );
        validate_specialized_native_declared_types(
            &schema,
            &method,
            &[u64_applied, array_applied],
            u64_applied,
            &result,
            identities.as_table(),
        )
        .unwrap();
        // Zero signature must be rejected.
        method.declared_type_signature = [0; 32];
        assert!(
            validate_specialized_native_declared_types(
                &schema,
                &method,
                &[u64_applied, array_applied],
                u64_applied,
                &result,
                identities.as_table(),
            )
            .unwrap_err()
            .contains("authenticated service signature")
        );
        // Parameter count mismatch must be rejected.
        method.declared_type_signature = [1; 32];
        assert!(
            validate_specialized_native_declared_types(
                &schema,
                &method,
                &[u64_applied],
                u64_applied,
                &result,
                identities.as_table(),
            )
            .unwrap_err()
            .contains("parameter roster")
        );
    }

    #[test]
    fn native_geometry_admits_selected_opaque_by_value_and_rejects_drift() {
        use application_identity::opaque_representations::{
            OpaqueRepresentationApplicationOrigin, OpaqueRepresentationCopyDisposition,
            OpaqueRepresentationLifecycleDisposition, SelectedOpaqueApplication,
        };
        use calling_conventions::{
            BoundaryCallingApplication, BoundaryOpaqueApplication, BoundarySignatureGeometry,
            CallSignature, CallingPolicy, ValueShape,
        };
        use semantic_vocabulary::{
            BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind, IntegerSign,
            IntegerType, PlaceId, ScalarType, StructuralFieldId, StructuralTypeId,
        };
        use terminal_psi::{
            BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
            BoundaryParameterKind, BoundaryStructuralResultDeclaration, NominalDeclarationIdentity,
            StructuralAccess, StructuralFieldDeclaration, StructuralFieldType,
            StructuralMultiplicity, StructuralParameterDeclaration, StructuralRecordStorage,
            StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
            TerminalIdentityTableBuilder, TerminalModule, TerminalOpaqueRepresentation,
        };

        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let word_id = StructuralTypeId::new(1).unwrap();
        let opaque_id = StructuralTypeId::new(2).unwrap();
        let box_id = StructuralTypeId::new(3).unwrap();
        let field_id = StructuralFieldId::new(1).unwrap();

        let mut identities = TerminalIdentityTableBuilder::default();
        let word_name = identities.intern("pkg::AddressWord");
        let opaque_name = identities.intern("pkg::InternetAddress");
        let box_name = identities.intern("pkg::AddressBox");
        let field_name = identities.intern("address");
        let box_field_name = identities.intern("value");
        let boundary_name = identities.intern("pkg::AddressParts::round_trip");

        let selected_app = SelectedOpaqueApplication {
            opaque_identity: "pkg::InternetAddress".into(),
            carrier_identity: "pkg::AddressWord".into(),
            conformance_identity: "pkg::AddressRepresentation".into(),
            application_report_fingerprint: 0x1234_5678,
            conformance_application_commitment: [0x11; 32],
            identity_encoding: vec![1, 2, 3],
            schema_version: 1,
            origin: OpaqueRepresentationApplicationOrigin::NamedConformance,
            lifecycle: OpaqueRepresentationLifecycleDisposition::Inert,
            copy_disposition: OpaqueRepresentationCopyDisposition::PlacementOnly,
            selected_application_commitment: [0x22; 32],
        };

        let make_field = |identity, field_type| StructuralFieldDeclaration {
            declaration_identity: TerminalIdentityIndex::default(),
            inline_carrier: None,
            id: field_id,
            identity,
            relevance: Default::default(),
            field_type,
            storage: None,
        };
        let make_type = |id, identity, multiplicity, shape| StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::default(),
            quotient_carrier: None,
            id,
            identity,
            owns_linear_claim: false,
            multiplicity,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        };

        let mut module = TerminalModule::declarations();
        module.identities = identities.build();
        module.types.structural_types = vec![
            make_type(
                word_id,
                word_name,
                StructuralMultiplicity::Unrestricted,
                StructuralTypeShape::Record {
                    fields: vec![make_field(
                        field_name,
                        StructuralFieldType::Scalar(u32_scalar),
                    )],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            make_type(
                opaque_id,
                opaque_name,
                StructuralMultiplicity::Affine,
                StructuralTypeShape::Opaque,
            ),
            make_type(
                box_id,
                box_name,
                StructuralMultiplicity::Affine,
                StructuralTypeShape::Record {
                    fields: vec![make_field(
                        box_field_name,
                        StructuralFieldType::Structural(opaque_id),
                    )],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
        ];
        module.types.opaque_representations = vec![TerminalOpaqueRepresentation {
            opaque: opaque_id,
            carrier: word_id,
            opaque_storage_identity: opaque_name,
            carrier_storage_identity: word_name,
            application: selected_app.clone(),
        }];

        let profile = target::TargetProfile::WindowsX64;
        let extents = |id| {
            Err(terminal_semantics::StorageGeometryError::UnresolvedExtent(
                id,
            ))
        };
        let mut recipes =
            layout::TerminalBoundaryRecipes::new(&module, profile.target_name(), &extents);
        let param_recipe = recipes.value(box_id).unwrap();
        let result_recipe = recipes.value(opaque_id).unwrap();
        let mut values =
            layout::BoundaryValueLayout::new(layout::LayoutTarget::for_profile(profile).unwrap());
        let (_, param_root) = values.value_type(recipes.recipes(), param_recipe).unwrap();
        let (_, result_root) = values.value_type(recipes.recipes(), result_recipe).unwrap();
        let (shapes, fields, occurrences) = values.into_parts();
        assert_eq!(occurrences.len(), 2);

        let plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
            CallingPolicy::MicrosoftX64,
            &CallSignature {
                parameters: vec![ValueShape::integer(4, 4)],
                result: Some(ValueShape::integer(4, 4)),
            },
        )
        .unwrap();
        let opaque_applications = occurrences
            .iter()
            .map(|occ| BoundaryOpaqueApplication {
                shape_root: occ.shape_root,
                application_report_fingerprint: selected_app.application_report_fingerprint,
                selected_application_commitment: selected_app.selected_application_commitment,
                conformance_application_commitment: selected_app.conformance_application_commitment,
                representation_schema_version: selected_app.schema_version,
                checked_semantic_copy: false,
            })
            .collect::<Vec<_>>();

        let application = BoundaryCallingApplication {
            abi: semantic_vocabulary::CallingAbiIdentity {
                requirement_identity: "pkg::AddressParts::round_trip".into(),
                declaring_application: "pkg::AddressParts".into(),
                operands: Vec::new(),
            },
            calling_owner_application: None,
            requirement_identity: "pkg::AddressParts::round_trip".into(),
            target: profile.native_target(),
            report_fingerprint: 1,
            commitment: [0; 32],
            plan,
            dispatch_only_formal: None,
            signature: BoundarySignatureGeometry {
                shapes,
                fields,
                parameters: vec![param_root],
                result: Some(result_root),
                native_parameters: Default::default(),
                native_parameter_rows: Default::default(),
                callback_layouts: Default::default(),
                callback_layout_rows: Default::default(),
                callback_bindings: Default::default(),
                callback_binding_rows: Default::default(),
            },
            opaque_applications,
            callback_context: Default::default(),
            callback_context_closed: false,
        };

        let boundary = BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(1).unwrap(),
            declaration: None,
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Trait,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            identity: boundary_name,
            owner: NominalDeclarationIdentity::new(boundary_name),
            attachment: None,
            parameter_order: vec![BoundaryParameterKind::Structural],
            scalar_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: vec![StructuralParameterDeclaration {
                place: PlaceId::new(1).unwrap(),
                position: 0,
                structural_type: box_id,
                multiplicity: StructuralMultiplicity::Affine,
                access: StructuralAccess::Owned,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            }],
            result: BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
                structural_type: opaque_id,
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
            }),
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        };

        // Positive: nested opaque parameter (AddressBox) and direct opaque result pass.
        validate_native_geometry(&module, profile, &boundary, &application).unwrap();

        // Negative twin 1: missing opaque application row rejects.
        let mut missing = application.clone();
        missing.opaque_applications.pop();
        assert!(validate_native_geometry(&module, profile, &boundary, &missing).is_err());

        // Negative twin 2: drifted selected_application_commitment rejects.
        let mut drifted = application.clone();
        drifted.opaque_applications[0].selected_application_commitment[0] ^= 1;
        assert!(validate_native_geometry(&module, profile, &boundary, &drifted).is_err());

        // Negative twin 3: drifted copy disposition rejects.
        let mut copy_drift = application.clone();
        copy_drift.opaque_applications[1].checked_semantic_copy = true;
        assert!(validate_native_geometry(&module, profile, &boundary, &copy_drift).is_err());

        // Negative twin 4: duplicate opaque row masking the second occurrence rejects.
        let mut duplicate = application.clone();
        duplicate.opaque_applications[1] = duplicate.opaque_applications[0].clone();
        assert!(validate_native_geometry(&module, profile, &boundary, &duplicate).is_err());

        // Negative twin 5: unclosed opaque (missing representation selection) rejects.
        let mut unclosed = module.clone();
        unclosed.types.opaque_representations.clear();
        let error =
            validate_native_geometry(&unclosed, profile, &boundary, &application).unwrap_err();
        assert!(error.contains("selected representation"), "{error}");
    }

    #[test]
    fn entry_table_provenance_admits_external_entries_and_rejects_unadmitted_routes() {
        use semantic_vocabulary::{
            BlockId, BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind,
            DomainSemanticId, FieldInfoDescription, FunctionFieldBinding, IntegerType, MachineId,
            ParameterDescription, PlaceId, ScalarType, StructuralDomainId, StructuralFieldId,
            StructuralTypeId,
        };
        use terminal_psi::{
            BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
            BoundaryParameterKind, CheckedBoundaryCallable, CheckedBoundaryExecution,
            CheckedMachineDeclaration, MachineContract, NominalDeclarationIdentity,
            ProviderCandidateConformance, ProviderExportMember, ProviderRefinement,
            ProviderSignature, StructuralAccess, StructuralDomainAccessPlan,
            StructuralDomainDeclaration, StructuralEstablishmentRoute, StructuralFieldDeclaration,
            StructuralFieldType, StructuralMultiplicity, StructuralParameterDeclaration,
            StructuralPathQualification, StructuralPathSegment, StructuralRecordStorage,
            StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
            TerminalIdentityTableBuilder, TerminalMachine, TerminalMachineResult, TerminalModule,
            TerminalProgramEntryContract, TerminalProviderExport, TerminalServiceSchema,
        };

        let profile = target::TargetProfile::LinuxX64;
        let table_id = StructuralTypeId::new(1).unwrap();
        let wrapper_id = StructuralTypeId::new(2).unwrap();
        let field_id = StructuralFieldId::new(1).unwrap();
        let wrapper_field_id = StructuralFieldId::new(2).unwrap();
        let domain_id = StructuralDomainId::new(1).unwrap();
        let semantic_domain = DomainSemanticId::new(1).unwrap();
        let op_boundary_id = BoundaryMachineId::new(1).unwrap();
        let export_boundary_id = BoundaryMachineId::new(2).unwrap();
        let adapter_boundary_id = BoundaryMachineId::new(3).unwrap();
        let handoff_boundary_id = BoundaryMachineId::new(4).unwrap();
        let entry_machine_id = MachineId::new(1).unwrap();
        let export_machine_id = MachineId::new(2).unwrap();
        let adapter_machine_id = MachineId::new(3).unwrap();
        let helper_machine_id = MachineId::new(4).unwrap();

        let mut identities = TerminalIdentityTableBuilder::default();
        let table_decl = identities.intern("pkg::Protocol");
        let table_name = identities.intern("pkg::Protocol");
        let wrapper_name = identities.intern("pkg::Gate");
        let apply_field = identities.intern("pkg::Protocol::apply");
        let low_field = identities.intern("low");
        let domain_name = identities.intern("pkg::Protocol::Initialized");
        let op_name = identities.intern("pkg::Operation::apply");
        let export_trait = identities.intern("pkg::PluginEntry");
        let export_req = identities.intern("pkg::PluginEntry::run");
        let export_provider = identities.intern("pkg::PluginProvider");
        let export_machine_name = identities.intern("pkg::PluginProvider::run");
        let adapter_req = identities.intern("pkg::PhysicalEntry::enter");
        let adapter_machine_name = identities.intern("pkg::BootAdapter::enter");
        let handoff_req = identities.intern("pkg::HandoffEntry::enter");
        let entry_machine_name = identities.intern("pkg::main");
        let helper_machine_name = identities.intern("pkg::internal_helper");
        let unit_type = identities.intern("()");

        let make_checked_decl = |name: TerminalIdentityIndex| CheckedMachineDeclaration {
            machine: NominalDeclarationIdentity::new(name),
            state: NominalDeclarationIdentity::new(name),
            semantic_declaration: name,
            parameter_types: Vec::new(),
            callable: name,
            result_type: unit_type,
            contract: [1; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        };
        let make_machine =
            |id: MachineId,
             name: TerminalIdentityIndex,
             structural_parameters: Vec<StructuralParameterDeclaration>| {
                TerminalMachine {
                    call_formations: Vec::new(),
                    assembly_target_requirement: Default::default(),
                    id,
                    attachment: None,
                    ranked_scc: None,
                    structural_places: Vec::new(),
                    block_entry_claims: Vec::new(),
                    loan_completions: Vec::new(),
                    content_identity_reshuffles: Vec::new(),
                    content_partition_compositions: Vec::new(),
                    entry: BlockId::new(1).unwrap(),
                    blocks: Vec::new(),
                    contract: MachineContract {
                        id: semantic_vocabulary::ContractId::new(id.get()).unwrap(),
                        declaration: Some(make_checked_decl(name)),
                        selected_application: None,
                        parameters: Vec::new(),
                        parameter_order: vec![
                            BoundaryParameterKind::Structural;
                            structural_parameters.len()
                        ],
                        structural_parameters,
                        result: TerminalMachineResult::Unit,
                        result_lifetimes: None,
                        entry_claims: Vec::new(),
                        declared_service_reach: None,
                        declared_synchronous_entries: None,
                        declared_crash_routes: None,
                        declared_suspension: None,
                        declared_blocking: None,
                        declared_must_suspend: false,
                        declared_must_block: false,
                        declared_must_crash: false,
                        published_may_suspend: false,
                        published_may_block: false,
                        closed_reach_application: None,
                        published_service_ceiling: Vec::new(),
                        published_synchronous_entries: Vec::new(),
                        published_writes: Default::default(),
                        termination: semantic_vocabulary::Termination::Terminates,
                        content_entry_claims: Vec::new(),
                        crash_routes: Vec::new(),
                        erased_scalar_formals: Vec::new(),
                        erased_proof_formals: Vec::new(),
                        membership_requires: Vec::new(),
                        membership_ensures: Vec::new(),
                        termination_premises: Vec::new(),
                        requires: Vec::new(),
                        source_checked_requires: Vec::new(),
                        ensures: Vec::new(),
                        outcome_specific_ensures: Vec::new(),
                    },
                }
            };
        let make_boundary =
            |id: BoundaryMachineId,
             name: TerminalIdentityIndex,
             structural_parameters: Vec<StructuralParameterDeclaration>| {
                BoundaryMachineDeclaration {
                    id,
                    declaration: Some(CheckedBoundaryCallable {
                        source: make_checked_decl(name),
                        service_declaration: [2; 32],
                        execution: CheckedBoundaryExecution::Provider,
                        method_arguments: Vec::new(),
                    }),
                    numeric_intrinsic: None,
                    role: BoundaryDeclarationRole::Callable,
                    kind: BoundaryRequirementKind::Trait,
                    completion: BoundaryCompletion::NormalReturn,
                    unconditional_termination: true,
                    identity: name,
                    owner: NominalDeclarationIdentity::new(name),
                    attachment: None,
                    parameter_order: vec![
                        BoundaryParameterKind::Structural;
                        structural_parameters.len()
                    ],
                    scalar_parameters: Vec::new(),
                    crash_routes: Vec::new(),
                    structural_parameters,
                    result: BoundaryMachineResult::Unit,
                    result_reference_regions: Vec::new(),
                    result_lifetimes: None,
                    requires: Vec::new(),
                    normal_qualifications: Vec::new(),
                    scalar_domain_requirements: Vec::new(),
                    membership_requires: Vec::new(),
                    membership_ensures: Vec::new(),
                    scalar_requires: Vec::new(),
                    scalar_ensures: Vec::new(),
                    reference_outputs: Vec::new(),
                    program_local_root_introductions: Vec::new(),
                    content_guarantees: Vec::new(),
                    fixed_service_reach: Vec::new(),
                    service_reach_is_installation_bound: false,
                    owning_service: None,
                    published_service_ceiling: Vec::new(),
                    published_synchronous_entries: Vec::new(),
                }
            };
        let make_candidate = |boundary: BoundaryMachineId,
                              req: TerminalIdentityIndex,
                              candidate: MachineId,
                              candidate_name: TerminalIdentityIndex| {
            ProviderCandidateConformance {
                boundary,
                requirement_identity: req,
                source_requirement_identity: req,
                declaration_application: TerminalIdentityIndex::default(),
                receiving_application: TerminalIdentityIndex::default(),
                receiving_region_arguments: Vec::new(),
                provider_declaration: NominalDeclarationIdentity::new(export_provider),
                provider_identity: export_provider,
                candidate,
                candidate_identity: candidate_name,
                source_candidate_identity: candidate_name,
                source_candidate_package_identity: None,
                signature: ProviderSignature {
                    parameters: Vec::new(),
                },
                refinement: ProviderRefinement {
                    positional_parameters: Vec::new(),
                    required_domains: Vec::new(),
                    realized_service_ceiling: Vec::new(),
                },
            }
        };

        let table_param = StructuralParameterDeclaration {
            place: PlaceId::new(1).unwrap(),
            position: 0,
            structural_type: table_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: vec![domain_id],
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        };
        let projected_gate_param = StructuralParameterDeclaration {
            place: PlaceId::new(1).unwrap(),
            position: 0,
            structural_type: wrapper_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: Vec::new(),
            projected_qualifications: vec![StructuralPathQualification {
                path: vec![StructuralPathSegment::Field(low_field)],
                domain: domain_id,
            }],
            additional_input_qualifications: Vec::new(),
        };

        let selector = FunctionFieldBinding {
            table: ParameterDescription {
                requirement_identity: b"pkg::Operation::apply".to_vec(),
                requirement_application: b"pkg::Operation::apply".to_vec(),
                parameter_identity: b"table".to_vec(),
                qualified_type: b"@Protocol".to_vec(),
                declaration_position: 0,
                source_revision: b"rev".to_vec(),
            },
            field: FieldInfoDescription {
                owner_identity: b"pkg::Protocol".to_vec(),
                owner_application: b"pkg::Protocol".to_vec(),
                member_identity: b"pkg::Protocol::apply".to_vec(),
                case_identity: Vec::new(),
                name: b"apply".to_vec(),
                qualified_type: b"address".to_vec(),
                declaration_position: 0,
                has_stable_number: false,
                is_erased: false,
                stable_number: 0,
                source_revision: b"rev".to_vec(),
            },
        };
        let mut receipt_ids = TerminalIdentityTableBuilder::default();
        let req_id = receipt_ids.intern("pkg::Operation::apply");
        let receipt = EvaluatedBindingReceipt::from_evaluation(
            semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]),
            "Build::build",
            &mut receipt_ids,
            EvaluatedBindingProducerClosureDigest::from_bytes([2; 32]).unwrap(),
            1,
            EvaluatedBindingUsage::from_evaluator(1, 1, 1, 100, 0, 0, 1, 0, 1, 0).unwrap(),
            EvaluatedBindingEvaluationDigest::from_bytes([3; 32]).unwrap(),
            1,
            EvaluatedBindingMaterializationDigest::from_bytes([4; 32]).unwrap(),
            EvaluatedFunctionField::identity_for(profile, &selector),
        )
        .unwrap()
        .with_build_origin(
            BuildNativeBindingOrigin {
                requirement_identity: req_id,
                source_occurrence_digest: [5; 32],
                terminal_code: terminal_psi::TerminalPsiIdentity {
                    vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                    program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([6; 32]),
                },
                work_schedule: 1,
                storage_schedule: 1,
                observation_digest: [7; 32],
            },
            receipt_ids.as_table(),
        )
        .unwrap();
        let evaluated =
            EvaluatedFunctionField::from_retained_evidence(profile, Box::new(selector), receipt)
                .unwrap();

        let root_node = schema_reflection::SchemaNodeHandle::from_index(1);
        let schema = schema_reflection::SemanticSchemaGraph::from_nodes(
            vec![
                schema_reflection::SchemaNode::Invalid,
                schema_reflection::SchemaNode::Declaration(
                    schema_reflection::DeclarationDescription {
                        owner_identity: "pkg::Protocol".into(),
                        identity_is_hermetic: true,
                        name: "Protocol".into(),
                        shape: schema_reflection::SchemaShape::Empty,
                        supply: "Ordinary".into(),
                        multiplicity: "Unrestricted".into(),
                        type_parameters: Vec::new(),
                        lifetime_parameters: Vec::new(),
                        parameter_references: Vec::new(),
                        application_identity: Some("pkg::Protocol".into()),
                        members: Vec::new(),
                        retired_identities: Vec::new(),
                    },
                ),
            ],
            root_node,
            schema_reflection::SchemaQueryAuthority::OwningScope {
                requester_identity: "pkg::Protocol".into(),
            },
            Vec::new(),
        )
        .unwrap();
        let closed_plan = StructuralDomainAccessPlan {
            schema,
            issuance: Some(Vec::new()),
            readers: Vec::new(),
            writers: Vec::new(),
            observations: Vec::new(),
            reach: Default::default(),
        };

        let mut base = TerminalModule::declarations();
        base.identities = identities.build();
        base.types.structural_types = vec![
            StructuralTypeDeclaration {
                declaration_identity: table_decl,
                quotient_carrier: None,
                id: table_id,
                identity: table_name,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: apply_field,
                        inline_carrier: None,
                        id: field_id,
                        identity: apply_field,
                        relevance: Default::default(),
                        field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                            IntegerType::address(64).unwrap(),
                        )),
                        storage: None,
                    }],
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: wrapper_name,
                quotient_carrier: None,
                id: wrapper_id,
                identity: wrapper_name,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: low_field,
                        inline_carrier: None,
                        id: wrapper_field_id,
                        identity: low_field,
                        relevance: Default::default(),
                        field_type: StructuralFieldType::Structural(table_id),
                        storage: None,
                    }],
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];
        base.types.structural_domains = vec![StructuralDomainDeclaration {
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: domain_id,
            semantic_domain,
            identity: domain_name,
            carrier: table_id,
            subject_identity: table_name,
            content_projection: None,
            byte_predicate: None,
            establishment_routes: Some(Vec::new()),
            access_policy: Some(closed_plan),
        }];
        let op_boundary = make_boundary(op_boundary_id, op_name, vec![table_param.clone()]);
        base.interfaces.boundary_machines = vec![op_boundary.clone()];
        base.machines = vec![make_machine(
            helper_machine_id,
            helper_machine_name,
            vec![table_param.clone()],
        )];

        let empty_retained = RetainedNativeBindings::default();

        // Negative 1: an internal helper alone never establishes entry origin.
        assert!(
            function_field::check_table_issuers(
                &base,
                &op_boundary,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );

        let make_surface = |trait_name: &str, requirement: Option<&str>| {
            let mut surface = ServiceSurface::default();
            let trait_id = surface.identities.intern(trait_name);
            surface.trait_name = trait_id;
            let mut req_ids = Vec::new();
            if let Some(req) = requirement {
                let req_id = surface.identities.intern(req);
                req_ids.push(req_id);
                surface.methods.push(ServiceMethod {
                    name: "run".into(),
                    requirement_owner: trait_name.into(),
                    requirement_identity: req_id,
                    ..Default::default()
                });
            }
            surface
                .receiver_applications
                .push(service_surface::ServiceReceiverApplication {
                    application: trait_id,
                    trait_name: trait_id,
                    trait_package_identity: None,
                    argument_identities: Vec::new(),
                    lifetime_argument_identities: Vec::new(),
                    requirement_identities: req_ids,
                });
            Arc::new(surface)
        };

        // Positive 1: physical entry contract recorded directly in `TerminalModule`.
        let mut physical = base.clone();
        physical.machines.push(make_machine(
            entry_machine_id,
            entry_machine_name,
            vec![table_param.clone()],
        ));
        physical
            .interfaces
            .service_schemas
            .push(TerminalServiceSchema {
                declaration: export_trait,
                application: export_trait,
                surface: make_surface("pkg::PluginEntry", None),
            });
        physical
            .interfaces
            .program_entry_contracts
            .push(TerminalProgramEntryContract {
                target: profile.target_name().to_owned(),
                entry: entry_machine_id,
                schema_declaration: export_trait,
                schema_application: export_trait,
                physical_source_digest: [9; 32],
            });
        function_field::check_table_issuers(
            &physical,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .unwrap();

        // Negative 2: missing access policy fails.
        let mut unrun = physical.clone();
        unrun.types.structural_domains[0].access_policy = None;
        assert!(
            function_field::check_table_issuers(
                &unrun,
                &op_boundary,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );

        // Negative 3: unrestricted predicate domain (`establishment_routes: None`) rejects.
        let mut unrestricted = physical.clone();
        unrestricted.types.structural_domains[0].establishment_routes = None;
        assert!(
            function_field::check_table_issuers(
                &unrestricted,
                &op_boundary,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );

        // Negative 4: ExactMachine route rejects even when an entry also carries the domain.
        let mut exact_route = physical.clone();
        exact_route.types.structural_domains[0].establishment_routes =
            Some(vec![StructuralEstablishmentRoute::ExactMachine {
                declaration: NominalDeclarationIdentity::new(entry_machine_name),
                machine_identity: entry_machine_name,
            }]);
        assert!(
            function_field::check_table_issuers(
                &exact_route,
                &op_boundary,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );

        // Positive 2: provider export supplying the table via a projected field
        // (`Gate { low: Protocol in Initialized }`) passes.
        let mut exported_component = base.clone();
        exported_component
            .interfaces
            .service_schemas
            .push(TerminalServiceSchema {
                declaration: export_trait,
                application: export_trait,
                surface: make_surface("pkg::PluginEntry", Some("pkg::PluginEntry::run")),
            });
        exported_component
            .interfaces
            .boundary_machines
            .push(make_boundary(
                export_boundary_id,
                export_req,
                vec![projected_gate_param.clone()],
            ));
        exported_component.machines.push(make_machine(
            export_machine_id,
            export_machine_name,
            vec![projected_gate_param.clone()],
        ));
        exported_component
            .interfaces
            .provider_candidates
            .push(make_candidate(
                export_boundary_id,
                export_req,
                export_machine_id,
                export_machine_name,
            ));
        exported_component
            .interfaces
            .provider_exports
            .push(TerminalProviderExport {
                schema_declaration: export_trait,
                schema_application: export_trait,
                provider_declaration: export_provider,
                provider_identity: export_provider,
                members: vec![ProviderExportMember {
                    boundary: export_boundary_id,
                    machine: export_machine_id,
                }],
            });
        function_field::check_table_issuers(
            &exported_component,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .unwrap();

        // Positive 3: physical entry adapter (`EntryTableSupplier::PhysicalEntry { boundary: Some }`).
        let mut physical_adapter = base.clone();
        physical_adapter
            .interfaces
            .service_schemas
            .push(TerminalServiceSchema {
                declaration: export_trait,
                application: export_trait,
                surface: make_surface("pkg::PluginEntry", None),
            });
        physical_adapter.machines.push(make_machine(
            entry_machine_id,
            entry_machine_name,
            Vec::new(),
        ));
        physical_adapter
            .interfaces
            .program_entry_contracts
            .push(TerminalProgramEntryContract {
                target: profile.target_name().to_owned(),
                entry: entry_machine_id,
                schema_declaration: export_trait,
                schema_application: export_trait,
                physical_source_digest: [9; 32],
            });
        physical_adapter
            .interfaces
            .boundary_machines
            .push(make_boundary(
                adapter_boundary_id,
                adapter_req,
                vec![table_param.clone()],
            ));
        physical_adapter.machines.push(make_machine(
            adapter_machine_id,
            adapter_machine_name,
            vec![table_param.clone()],
        ));
        physical_adapter
            .interfaces
            .provider_candidates
            .push(make_candidate(
                adapter_boundary_id,
                adapter_req,
                adapter_machine_id,
                adapter_machine_name,
            ));
        let adapter_retained = RetainedNativeBindings::default().with_entry_table_suppliers(vec![
            EntryTableSupplier::PhysicalEntry {
                machine: adapter_machine_id,
                boundary: Some(adapter_boundary_id),
            },
        ]);
        assert_ne!(
            empty_retained.identity_digest(),
            adapter_retained.identity_digest()
        );
        function_field::check_table_issuers(
            &physical_adapter,
            &op_boundary,
            &evaluated,
            &adapter_retained,
            profile,
        )
        .unwrap();

        // Negative 5: PhysicalEntry adapter without a checked provider candidate fails.
        let mut unbacked_adapter = physical_adapter.clone();
        unbacked_adapter.interfaces.provider_candidates.clear();
        assert!(
            function_field::check_table_issuers(
                &unbacked_adapter,
                &op_boundary,
                &evaluated,
                &adapter_retained,
                profile,
            )
            .is_err()
        );

        // Positive 4: bodyless handoff BoundaryRequirement route with an entry passes.
        let mut handoff = physical.clone();
        handoff.interfaces.boundary_machines.push(make_boundary(
            handoff_boundary_id,
            handoff_req,
            vec![table_param.clone()],
        ));
        handoff.types.structural_domains[0].establishment_routes =
            Some(vec![StructuralEstablishmentRoute::BoundaryRequirement {
                declaration: NominalDeclarationIdentity::new(handoff_req),
                requirement_identity: handoff_req,
            }]);
        function_field::check_table_issuers(
            &handoff,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .unwrap();

        // Negative 6: handoff route implemented by an Omega body fails because that
        // body could mint lookalikes via `as +Domain`.
        let mut forgeable_handoff = handoff.clone();
        forgeable_handoff
            .interfaces
            .provider_candidates
            .push(make_candidate(
                handoff_boundary_id,
                handoff_req,
                helper_machine_id,
                helper_machine_name,
            ));
        assert!(
            function_field::check_table_issuers(
                &forgeable_handoff,
                &op_boundary,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );

        // Positive 5: Build-exported foreign shared-library entry (`ForeignExport`).
        let foreign_retained = RetainedNativeBindings::default().with_entry_table_suppliers(vec![
            EntryTableSupplier::ForeignExport {
                machine: helper_machine_id,
            },
        ]);
        function_field::check_table_issuers(
            &base,
            &op_boundary,
            &evaluated,
            &foreign_retained,
            profile,
        )
        .unwrap();
    }

    #[test]
    fn view_extent_table_provenance_admits_granted_suppliers_and_rejects_unrelated_extents() {
        use build_providers::plans::{
            BuildNativeBindingOrigin, EvaluatedBindingEvaluationDigest,
            EvaluatedBindingMaterializationDigest, EvaluatedBindingProducerClosureDigest,
            EvaluatedBindingReceipt, EvaluatedBindingUsage, EvaluatedFunctionField,
        };
        use semantic_vocabulary::{
            AuthoredRecordStorage, BlockId, BoundaryMachineId, BoundaryRequirementKind,
            DomainSemanticId, FieldInfoDescription, FunctionFieldBinding, IntegerType, MachineId,
            OperationId, ParameterDescription, PlaceId, ScalarType, StructuralDomainId,
            StructuralFieldId, StructuralTypeId,
        };
        use service_surface::ServiceSurface;
        use std::sync::Arc;
        use target::TargetProfile;
        use terminal_psi::{
            Block, BoundaryCompletion, BoundaryDeclarationRole, BoundaryMachineDeclaration,
            BoundaryMachineResult, BoundaryParameterKind, CheckedBoundaryCallable,
            CheckedBoundaryExecution, CheckedMachineDeclaration, MachineContract,
            NominalDeclarationIdentity, Operation, OperationKind, OperationResult,
            StructuralAccess, StructuralArgument, StructuralDomainAccessPlan,
            StructuralDomainDeclaration, StructuralEstablishmentRoute, StructuralFieldDeclaration,
            StructuralFieldType, StructuralMultiplicity, StructuralOperationResult,
            StructuralParameterDeclaration, StructuralRecordStorage, StructuralTypeDeclaration,
            StructuralTypeShape, TerminalAccessLifecycleExecution,
            TerminalAccessLifecycleOperation, TerminalAccessLifecyclePlan, TerminalAccessOwner,
            TerminalAccessStorage, TerminalIdentityIndex, TerminalIdentityTableBuilder,
            TerminalMachine, TerminalMachineResult, TerminalModule, TerminalProgramEntryContract,
            TerminalServiceSchema, Terminator,
        };

        let profile = TargetProfile::from_canonical_target_name("linux_x86_64").unwrap();
        let mut identities = TerminalIdentityTableBuilder::default();
        let sys_table_name = identities.intern("pkg::EfiSystemTable");
        let sys_domain_name = identities.intern("pkg::EfiSystemTable::Firmware");
        let boot_table_name = identities.intern("pkg::EfiBootServicesTable");
        let boot_domain_name = identities.intern("pkg::EfiBootServicesTable::Live");
        let apply_field = identities.intern("pkg::EfiBootServicesTable::allocate");
        let extent_name = identities.intern("core::Extent");
        let extent_base_name = identities.intern("core::Extent::base");
        let extent_len_name = identities.intern("core::Extent::length");
        let granted_name = identities.intern("core::Extent::Granted");
        let boot_extent_domain_name = identities.intern("pkg::BootServicesExtent");
        let op_name = identities.intern("pkg::UefiBootServices::allocate");
        let view_req_name = identities.intern("core::access::view_from_profile");
        let policy_name = identities.intern("pkg::BootServicesPolicy");
        let policy_plan_name = identities.intern("pkg::BootServicesPolicy::plan");
        let project_machine_name = identities.intern("pkg::boot_services_extent");
        let forge_machine_name = identities.intern("pkg::forge_unrelated_extent");
        let entry_machine_name = identities.intern("pkg::efi_main");
        let entry_trait = identities.intern("pkg::UefiPhysicalEntry");
        let plain_record_name = identities.intern("pkg::PlainRecord");
        let ref_boot_name = identities.intern("@pkg::EfiBootServicesTable");
        let handoff_extent_req = identities.intern("core::extent::ProgramStorageEntry::enter");
        let unit_type = identities.intern("()");

        let sys_table_id = StructuralTypeId::new(1).unwrap();
        let boot_table_id = StructuralTypeId::new(2).unwrap();
        let extent_id = StructuralTypeId::new(3).unwrap();
        let plain_record_id = StructuralTypeId::new(4).unwrap();
        let ref_boot_id = StructuralTypeId::new(5).unwrap();

        let boot_field_id = StructuralFieldId::new(1).unwrap();
        let extent_base_field = StructuralFieldId::new(2).unwrap();
        let extent_len_field = StructuralFieldId::new(3).unwrap();

        let sys_domain_id = StructuralDomainId::new(1).unwrap();
        let boot_domain_id = StructuralDomainId::new(2).unwrap();
        let granted_domain_id = StructuralDomainId::new(3).unwrap();
        let boot_extent_domain_id = StructuralDomainId::new(4).unwrap();

        let op_boundary_id = BoundaryMachineId::new(1).unwrap();
        let view_boundary_id = BoundaryMachineId::new(2).unwrap();
        let handoff_extent_boundary_id = BoundaryMachineId::new(3).unwrap();

        let entry_machine_id = MachineId::new(1).unwrap();
        let project_machine_id = MachineId::new(2).unwrap();
        let forge_machine_id = MachineId::new(3).unwrap();

        let selector = FunctionFieldBinding {
            table: ParameterDescription {
                requirement_identity: b"pkg::UefiBootServices::allocate".to_vec(),
                requirement_application: b"pkg::UefiBootServices::allocate".to_vec(),
                parameter_identity: b"table".to_vec(),
                qualified_type: b"@EfiBootServicesTable".to_vec(),
                declaration_position: 0,
                source_revision: b"rev".to_vec(),
            },
            field: FieldInfoDescription {
                owner_identity: b"pkg::EfiBootServicesTable".to_vec(),
                owner_application: b"pkg::EfiBootServicesTable".to_vec(),
                member_identity: b"pkg::EfiBootServicesTable::allocate".to_vec(),
                case_identity: Vec::new(),
                name: b"allocate".to_vec(),
                qualified_type: b"address".to_vec(),
                declaration_position: 0,
                has_stable_number: false,
                is_erased: false,
                stable_number: 0,
                source_revision: b"rev".to_vec(),
            },
        };
        let mut receipt_ids = TerminalIdentityTableBuilder::default();
        let req_id = receipt_ids.intern("pkg::UefiBootServices::allocate");
        let receipt = EvaluatedBindingReceipt::from_evaluation(
            semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]),
            "Build::build",
            &mut receipt_ids,
            EvaluatedBindingProducerClosureDigest::from_bytes([2; 32]).unwrap(),
            1,
            EvaluatedBindingUsage::from_evaluator(1, 1, 1, 100, 0, 0, 1, 0, 1, 0).unwrap(),
            EvaluatedBindingEvaluationDigest::from_bytes([3; 32]).unwrap(),
            1,
            EvaluatedBindingMaterializationDigest::from_bytes([4; 32]).unwrap(),
            EvaluatedFunctionField::identity_for(profile, &selector),
        )
        .unwrap()
        .with_build_origin(
            BuildNativeBindingOrigin {
                requirement_identity: req_id,
                source_occurrence_digest: [5; 32],
                terminal_code: terminal_psi::TerminalPsiIdentity {
                    vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                    program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([6; 32]),
                },
                work_schedule: 1,
                storage_schedule: 1,
                observation_digest: [7; 32],
            },
            receipt_ids.as_table(),
        )
        .unwrap();
        let evaluated =
            EvaluatedFunctionField::from_retained_evidence(profile, Box::new(selector), receipt)
                .unwrap();

        let make_param = |structural_type, qualifications: Vec<StructuralDomainId>| {
            StructuralParameterDeclaration {
                place: PlaceId::new(1).unwrap(),
                position: 0,
                structural_type,
                access: StructuralAccess::SharedBorrow,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications,
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            }
        };
        let make_checked_decl = |name: TerminalIdentityIndex| CheckedMachineDeclaration {
            machine: NominalDeclarationIdentity::new(name),
            state: NominalDeclarationIdentity::new(name),
            semantic_declaration: name,
            parameter_types: Vec::new(),
            callable: name,
            result_type: unit_type,
            contract: [1; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        };
        let make_boundary =
            |id: BoundaryMachineId,
             name: TerminalIdentityIndex,
             structural_parameters: Vec<StructuralParameterDeclaration>| {
                BoundaryMachineDeclaration {
                    id,
                    declaration: Some(CheckedBoundaryCallable {
                        source: make_checked_decl(name),
                        service_declaration: [2; 32],
                        execution: CheckedBoundaryExecution::Provider,
                        method_arguments: Vec::new(),
                    }),
                    numeric_intrinsic: None,
                    role: BoundaryDeclarationRole::Callable,
                    kind: BoundaryRequirementKind::Trait,
                    completion: BoundaryCompletion::NormalReturn,
                    unconditional_termination: true,
                    identity: name,
                    owner: NominalDeclarationIdentity::new(name),
                    attachment: None,
                    parameter_order: vec![
                        BoundaryParameterKind::Structural;
                        structural_parameters.len()
                    ],
                    scalar_parameters: Vec::new(),
                    crash_routes: Vec::new(),
                    structural_parameters,
                    result: BoundaryMachineResult::Unit,
                    result_reference_regions: Vec::new(),
                    result_lifetimes: None,
                    requires: Vec::new(),
                    normal_qualifications: Vec::new(),
                    scalar_domain_requirements: Vec::new(),
                    membership_requires: Vec::new(),
                    membership_ensures: Vec::new(),
                    scalar_requires: Vec::new(),
                    scalar_ensures: Vec::new(),
                    reference_outputs: Vec::new(),
                    program_local_root_introductions: Vec::new(),
                    content_guarantees: Vec::new(),
                    fixed_service_reach: Vec::new(),
                    service_reach_is_installation_bound: false,
                    owning_service: None,
                    published_service_ceiling: Vec::new(),
                    published_synchronous_entries: Vec::new(),
                }
            };
        let make_machine =
            |id: MachineId,
             name: TerminalIdentityIndex,
             structural_parameters: Vec<StructuralParameterDeclaration>| {
                TerminalMachine {
                    call_formations: Vec::new(),
                    assembly_target_requirement: Default::default(),
                    id,
                    attachment: None,
                    ranked_scc: None,
                    structural_places: Vec::new(),
                    block_entry_claims: Vec::new(),
                    loan_completions: Vec::new(),
                    content_identity_reshuffles: Vec::new(),
                    content_partition_compositions: Vec::new(),
                    entry: BlockId::new(1).unwrap(),
                    blocks: Vec::new(),
                    contract: MachineContract {
                        id: semantic_vocabulary::ContractId::new(id.get()).unwrap(),
                        declaration: Some(make_checked_decl(name)),
                        selected_application: None,
                        parameters: Vec::new(),
                        parameter_order: vec![
                            BoundaryParameterKind::Structural;
                            structural_parameters.len()
                        ],
                        structural_parameters,
                        result: TerminalMachineResult::Unit,
                        result_lifetimes: None,
                        entry_claims: Vec::new(),
                        declared_service_reach: None,
                        declared_synchronous_entries: None,
                        declared_crash_routes: None,
                        declared_suspension: None,
                        declared_blocking: None,
                        declared_must_suspend: false,
                        declared_must_block: false,
                        declared_must_crash: false,
                        published_may_suspend: false,
                        published_may_block: false,
                        closed_reach_application: None,
                        published_service_ceiling: Vec::new(),
                        published_synchronous_entries: Vec::new(),
                        published_writes: Default::default(),
                        termination: semantic_vocabulary::Termination::Terminates,
                        content_entry_claims: Vec::new(),
                        crash_routes: Vec::new(),
                        erased_scalar_formals: Vec::new(),
                        erased_proof_formals: Vec::new(),
                        membership_requires: Vec::new(),
                        membership_ensures: Vec::new(),
                        termination_premises: Vec::new(),
                        requires: Vec::new(),
                        source_checked_requires: Vec::new(),
                        ensures: Vec::new(),
                        outcome_specific_ensures: Vec::new(),
                    },
                }
            };
        let closed_plan = |identity: &str| {
            let root_node = schema_reflection::SchemaNodeHandle::from_index(1);
            let schema = schema_reflection::SemanticSchemaGraph::from_nodes(
                vec![
                    schema_reflection::SchemaNode::Invalid,
                    schema_reflection::SchemaNode::Declaration(
                        schema_reflection::DeclarationDescription {
                            owner_identity: identity.into(),
                            identity_is_hermetic: true,
                            name: "Table".into(),
                            shape: schema_reflection::SchemaShape::Empty,
                            supply: "Ordinary".into(),
                            multiplicity: "Unrestricted".into(),
                            type_parameters: Vec::new(),
                            lifetime_parameters: Vec::new(),
                            parameter_references: Vec::new(),
                            application_identity: Some(identity.into()),
                            members: Vec::new(),
                            retired_identities: Vec::new(),
                        },
                    ),
                ],
                root_node,
                schema_reflection::SchemaQueryAuthority::OwningScope {
                    requester_identity: identity.into(),
                },
                Vec::new(),
            )
            .unwrap();
            StructuralDomainAccessPlan {
                schema,
                issuance: Some(Vec::new()),
                readers: Vec::new(),
                writers: Vec::new(),
                observations: Vec::new(),
                reach: Default::default(),
            }
        };
        let make_surface = |trait_name: &str| {
            let mut surface = ServiceSurface::default();
            let trait_id = surface.identities.intern(trait_name);
            surface.trait_name = trait_id;
            surface
                .receiver_applications
                .push(service_surface::ServiceReceiverApplication {
                    application: trait_id,
                    trait_name: trait_id,
                    trait_package_identity: None,
                    argument_identities: Vec::new(),
                    lifetime_argument_identities: Vec::new(),
                    requirement_identities: Vec::new(),
                });
            Arc::new(surface)
        };
        let make_view_plan = |boundary, operation, execution| TerminalAccessLifecyclePlan {
            boundary,
            target: Some(terminal_psi::TargetLayoutInput {
                target: profile.target_name().to_owned(),
                pointer_size: 8,
                pointer_alignment: 8,
                case_tag_size: 4,
                case_tag_alignment: 4,
                little_endian: true,
            }),
            operation,
            execution,
            storage: TerminalAccessStorage {
                carrier: extent_id,
                owner: TerminalAccessOwner::Extent,
                base: extent_base_field,
                length: extent_len_field,
                granted: granted_domain_id,
                vacant: None,
                resident: None,
            },
            schema: boot_table_id,
            image_fields: Vec::new(),
            policy_identity: policy_name,
            policy_plan_machine_identity: policy_plan_name,
            schema_identity: boot_table_name,
            placement: access_admission::test_support::uart_access_plan(),
        };

        let mut base = TerminalModule::declarations();
        base.identities = identities.build();
        base.types.structural_types = vec![
            StructuralTypeDeclaration {
                declaration_identity: sys_table_name,
                quotient_carrier: None,
                id: sys_table_id,
                identity: sys_table_name,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: boot_table_name,
                quotient_carrier: None,
                id: boot_table_id,
                identity: boot_table_name,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: apply_field,
                        inline_carrier: None,
                        id: boot_field_id,
                        identity: apply_field,
                        relevance: Default::default(),
                        field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                            IntegerType::address(64).unwrap(),
                        )),
                        storage: None,
                    }],
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: extent_name,
                quotient_carrier: None,
                id: extent_id,
                identity: extent_name,
                owns_linear_claim: true,
                multiplicity: StructuralMultiplicity::Linear,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![
                        StructuralFieldDeclaration {
                            declaration_identity: extent_base_name,
                            inline_carrier: None,
                            id: extent_base_field,
                            identity: extent_base_name,
                            relevance: Default::default(),
                            field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                                IntegerType::address(64).unwrap(),
                            )),
                            storage: None,
                        },
                        StructuralFieldDeclaration {
                            declaration_identity: extent_len_name,
                            inline_carrier: None,
                            id: extent_len_field,
                            identity: extent_len_name,
                            relevance: Default::default(),
                            field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                                IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                                    .unwrap(),
                            )),
                            storage: None,
                        },
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: plain_record_name,
                quotient_carrier: None,
                id: plain_record_id,
                identity: plain_record_name,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: ref_boot_name,
                quotient_carrier: None,
                id: ref_boot_id,
                identity: ref_boot_name,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Reference {
                    referent: boot_table_id,
                    access: StructuralAccess::SharedBorrow,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];
        base.types.structural_domains = vec![
            StructuralDomainDeclaration {
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: true,
                predicate: None,
                id: sys_domain_id,
                semantic_domain: DomainSemanticId::new(1).unwrap(),
                identity: sys_domain_name,
                carrier: sys_table_id,
                subject_identity: sys_table_name,
                content_projection: None,
                byte_predicate: None,
                establishment_routes: Some(Vec::new()),
                access_policy: Some(closed_plan("pkg::EfiSystemTable")),
            },
            StructuralDomainDeclaration {
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: true,
                predicate: None,
                id: boot_domain_id,
                semantic_domain: DomainSemanticId::new(2).unwrap(),
                identity: boot_domain_name,
                carrier: boot_table_id,
                subject_identity: boot_table_name,
                content_projection: None,
                byte_predicate: None,
                establishment_routes: Some(vec![
                    StructuralEstablishmentRoute::BoundaryRequirement {
                        declaration: NominalDeclarationIdentity::new(view_req_name),
                        requirement_identity: view_req_name,
                    },
                ]),
                access_policy: None,
            },
            StructuralDomainDeclaration {
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: true,
                predicate: None,
                id: granted_domain_id,
                semantic_domain: DomainSemanticId::new(3).unwrap(),
                identity: granted_name,
                carrier: extent_id,
                subject_identity: extent_name,
                content_projection: None,
                byte_predicate: None,
                establishment_routes: Some(vec![StructuralEstablishmentRoute::ExactMachine {
                    declaration: NominalDeclarationIdentity::new(forge_machine_name),
                    machine_identity: forge_machine_name,
                }]),
                access_policy: None,
            },
            StructuralDomainDeclaration {
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: true,
                predicate: None,
                id: boot_extent_domain_id,
                semantic_domain: DomainSemanticId::new(4).unwrap(),
                identity: boot_extent_domain_name,
                carrier: extent_id,
                subject_identity: extent_name,
                content_projection: None,
                byte_predicate: None,
                establishment_routes: Some(vec![StructuralEstablishmentRoute::ExactMachine {
                    declaration: NominalDeclarationIdentity::new(project_machine_name),
                    machine_identity: project_machine_name,
                }]),
                access_policy: None,
            },
        ];

        let op_boundary = make_boundary(
            op_boundary_id,
            op_name,
            vec![make_param(boot_table_id, vec![boot_domain_id])],
        );
        let view_boundary = make_boundary(
            view_boundary_id,
            view_req_name,
            vec![make_param(
                extent_id,
                vec![granted_domain_id, boot_extent_domain_id],
            )],
        );
        base.interfaces.boundary_machines = vec![op_boundary.clone(), view_boundary];
        base.interfaces.service_schemas.push(TerminalServiceSchema {
            declaration: entry_trait,
            application: entry_trait,
            surface: make_surface("pkg::UefiPhysicalEntry"),
        });
        base.interfaces
            .program_entry_contracts
            .push(TerminalProgramEntryContract {
                target: profile.target_name().to_owned(),
                entry: entry_machine_id,
                schema_declaration: entry_trait,
                schema_application: entry_trait,
                physical_source_digest: [7; 32],
            });
        base.machines = vec![
            make_machine(
                entry_machine_id,
                entry_machine_name,
                vec![make_param(sys_table_id, vec![sys_domain_id])],
            ),
            make_machine(
                project_machine_id,
                project_machine_name,
                vec![make_param(sys_table_id, vec![sys_domain_id])],
            ),
            make_machine(
                forge_machine_id,
                forge_machine_name,
                vec![make_param(plain_record_id, Vec::new())],
            ),
        ];
        base.access.access_lifecycle_plans.push(make_view_plan(
            view_boundary_id,
            TerminalAccessLifecycleOperation::View,
            TerminalAccessLifecycleExecution::CompilerPrimitive {
                profile_type: None,
                profile_requirements: Vec::new(),
            },
        ));
        let empty_retained = RetainedNativeBindings::default();

        // Positive 1: view_extent over Extent in Granted & BootServicesExtent
        // issued from the entry-supplied EfiSystemTable::Firmware passes.
        function_field::check_table_issuers(
            &base,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .unwrap();

        // Negative 1: unrelated extent (dropping BootServicesExtent leaves only
        // Extent::Granted, whose route is forge_unrelated_extent over PlainRecord).
        let mut unrelated_extent = base.clone();
        unrelated_extent.interfaces.boundary_machines[1].structural_parameters[0].qualifications =
            vec![granted_domain_id];
        assert!(
            function_field::check_table_issuers(
                &unrelated_extent,
                &op_boundary,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );

        // Negative 2: extent issuer taking an unsealed PlainRecord rejects.
        let mut unsealed_parent = base.clone();
        unsealed_parent.machines[1].contract.structural_parameters =
            vec![make_param(plain_record_id, Vec::new())];
        assert!(
            function_field::check_table_issuers(
                &unsealed_parent,
                &op_boundary,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );

        // Negative 3: arbitrary ordinary record formal without a sealed domain
        // rejects even when a valid view_extent lifecycle plan exists for it.
        let unqualified_op = make_boundary(
            op_boundary_id,
            op_name,
            vec![make_param(boot_table_id, Vec::new())],
        );
        assert!(
            function_field::check_table_issuers(
                &base,
                &unqualified_op,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );

        // Negative 4: cyclic provenance (BootServicesExtent issued from
        // BootServicesTable::Live, which is issued by view_from_profile) rejects.
        let mut cyclic = base.clone();
        cyclic.machines[1].contract.structural_parameters =
            vec![make_param(boot_table_id, vec![boot_domain_id])];
        assert!(
            function_field::check_table_issuers(
                &cyclic,
                &op_boundary,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );

        // Negative 5: non-View lifecycle (Initialize) or SelectedProvider rejects.
        let mut wrong_op = base.clone();
        wrong_op.access.access_lifecycle_plans[0].operation =
            TerminalAccessLifecycleOperation::Initialize;
        assert!(
            function_field::check_table_issuers(
                &wrong_op,
                &op_boundary,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );
        let mut selected_provider = base.clone();
        selected_provider.access.access_lifecycle_plans[0].execution =
            TerminalAccessLifecycleExecution::SelectedProvider;
        assert!(
            function_field::check_table_issuers(
                &selected_provider,
                &op_boundary,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );

        // Positive 2: AccessView table carrier produced solely by view_extent
        // over a handoff-supplied Extent::Granted passes without a separate
        // table domain, and rejects if any machine locally establishes it.
        let mut access_view = base.clone();
        if let StructuralTypeShape::Record { storage, .. } =
            &mut access_view.types.structural_types[1].shape
        {
            *storage = StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                byte_size: 8,
                byte_alignment: 8,
            });
        }
        access_view.interfaces.boundary_machines[1].structural_parameters[0].qualifications =
            vec![granted_domain_id];
        access_view.types.structural_domains[2].establishment_routes =
            Some(vec![StructuralEstablishmentRoute::BoundaryRequirement {
                declaration: NominalDeclarationIdentity::new(handoff_extent_req),
                requirement_identity: handoff_extent_req,
            }]);
        access_view.interfaces.boundary_machines.push(make_boundary(
            handoff_extent_boundary_id,
            handoff_extent_req,
            vec![make_param(extent_id, vec![granted_domain_id])],
        ));
        access_view.machines[0].contract.structural_parameters =
            vec![make_param(extent_id, vec![granted_domain_id])];
        function_field::check_table_issuers(
            &access_view,
            &unqualified_op,
            &evaluated,
            &empty_retained,
            profile,
        )
        .unwrap();

        let mut local_access_view = access_view.clone();
        let mut block = Block::plain(
            BlockId::new(1).unwrap(),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );
        block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Structural(StructuralOperationResult {
                place: PlaceId::new(2).unwrap(),
                structural_type: ref_boot_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
                qualification_establishments: Vec::new(),
                claims: Vec::new(),
            }),
            OperationKind::EstablishAccessReference {
                source: StructuralArgument::whole(
                    PlaceId::new(1).unwrap(),
                    StructuralAccess::SharedBorrow,
                ),
                resident: None,
            },
        ));
        local_access_view.machines[2].blocks.push(block);
        assert!(
            function_field::check_table_issuers(
                &local_access_view,
                &unqualified_op,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );
    }

    #[test]
    fn access_view_wrapper_machine_provenance_and_field_resolution_checks() {
        use build_providers::plans::{
            BuildNativeBindingOrigin, EvaluatedBindingEvaluationDigest,
            EvaluatedBindingMaterializationDigest, EvaluatedBindingProducerClosureDigest,
            EvaluatedBindingReceipt, EvaluatedBindingUsage, EvaluatedFunctionField,
        };
        use semantic_vocabulary::{
            AuthoredRecordStorage, BlockId, BoundaryCompletion, BoundaryMachineId,
            BoundaryRequirementKind, ContentPlaceVersion, DomainSemanticId, FieldInfoDescription,
            FunctionFieldBinding, IntegerType, MachineId, OperationId, ParameterDescription,
            PlaceId, ScalarType, StructuralDomainId, StructuralFieldId, StructuralTypeId,
        };
        use service_surface::ServiceSurface;
        use terminal_psi::{
            Block, BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
            BoundaryParameterKind, CheckedBoundaryCallable, CheckedBoundaryExecution,
            CheckedMachineDeclaration, MachineContract, NominalDeclarationIdentity, Operation,
            OperationKind, OperationResult, RuntimeDomainMembership, StructuralAccess,
            StructuralArgument, StructuralDomainAccessPlan, StructuralDomainDeclaration,
            StructuralEstablishmentRoute, StructuralFieldDeclaration, StructuralFieldType,
            StructuralMultiplicity, StructuralOperationResult, StructuralParameterDeclaration,
            StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
            TerminalAccessFieldPlan, TerminalAccessLifecycleExecution,
            TerminalAccessLifecycleOperation, TerminalAccessLifecyclePlan, TerminalAccessOwner,
            TerminalAccessStorage, TerminalAccessViewPlan, TerminalAccessor, TerminalAccessorKind,
            TerminalIdentityIndex, TerminalMachine, TerminalMachineResult, TerminalModule,
            TerminalProgramEntryContract, TerminalServiceSchema, Terminator,
        };

        let profile = target::TargetProfile::UefiX64;
        let mut identities = TerminalIdentityTableBuilder::default();
        let unit_type = identities.intern("Unit");
        let sys_table_name = identities.intern("pkg::EfiSystemTable");
        let sys_domain_name = identities.intern("pkg::EfiSystemTable::FirmwareArrival");
        let schema_name = identities.intern("pkg::EfiBootServicesFields");
        let view_name = identities.intern("pkg::EfiBootServicesView");
        let prov_domain_name = identities.intern("pkg::EfiBootServicesTableProvenance");
        let extent_name = identities.intern("core::Extent");
        let extent_base_name = identities.intern("base");
        let extent_len_name = identities.intern("length");
        let granted_name = identities.intern("core::Extent::Granted");
        let bs_extent_name = identities.intern("pkg::Extent::EfiBootServicesTableExtent");
        let entry_trait = identities.intern("pkg::UefiDirectPhysicalEntry");
        let entry_machine_name = identities.intern("pkg::efi_main");
        let wrapper_machine_name = identities.intern("pkg::view_boot_services_table");
        let extent_req_name = identities.intern("pkg::EfiSystemTableExtents::boot_services_extent");
        let view_req_name = identities.intern("core::access::view_from_profile");
        let op_name = identities.intern("pkg::UefiBootServices::allocate_pages");
        let field_status_name = identities.intern("status");
        let field_transmit_name = identities.intern("transmit");
        let policy_name = identities.intern("pkg::EfiBootServicesFirmwareTable");
        let policy_plan_name = identities.intern("pkg::EfiBootServicesTableAccess::plan");

        let sys_table_id = StructuralTypeId::new(1).unwrap();
        let schema_id = StructuralTypeId::new(2).unwrap();
        let view_id = StructuralTypeId::new(3).unwrap();
        let extent_id = StructuralTypeId::new(4).unwrap();
        let ref_view_id = StructuralTypeId::new(5).unwrap();
        let sys_domain_id = StructuralDomainId::new(1).unwrap();
        let prov_domain_id = StructuralDomainId::new(2).unwrap();
        let granted_domain_id = StructuralDomainId::new(3).unwrap();
        let bs_extent_domain_id = StructuralDomainId::new(4).unwrap();

        let status_field_id = StructuralFieldId::new(1).unwrap();
        let transmit_field_id = StructuralFieldId::new(2).unwrap();
        let extent_base_field = StructuralFieldId::new(3).unwrap();
        let extent_len_field = StructuralFieldId::new(4).unwrap();

        let op_boundary_id = BoundaryMachineId::new(1).unwrap();
        let view_boundary_id = BoundaryMachineId::new(2).unwrap();
        let extent_boundary_id = BoundaryMachineId::new(3).unwrap();
        let forge_extent_boundary_id = BoundaryMachineId::new(4).unwrap();
        let entry_machine_id = MachineId::new(1).unwrap();
        let wrapper_machine_id = MachineId::new(2).unwrap();

        let selector = FunctionFieldBinding {
            table: ParameterDescription {
                requirement_identity: b"pkg::UefiBootServices::allocate_pages".to_vec(),
                requirement_application: b"pkg::UefiBootServices::allocate_pages".to_vec(),
                parameter_identity: b"this".to_vec(),
                qualified_type: b"@EfiBootServicesFields".to_vec(),
                declaration_position: 0,
                source_revision: b"rev".to_vec(),
            },
            field: FieldInfoDescription {
                owner_identity: b"pkg::EfiBootServicesFields".to_vec(),
                owner_application: b"pkg::EfiBootServicesFields".to_vec(),
                member_identity: b"status".to_vec(),
                case_identity: Vec::new(),
                name: b"status".to_vec(),
                qualified_type: b"address".to_vec(),
                declaration_position: 0,
                has_stable_number: false,
                is_erased: false,
                stable_number: 0,
                source_revision: b"rev".to_vec(),
            },
        };
        let mut receipt_ids = TerminalIdentityTableBuilder::default();
        let req_id = receipt_ids.intern("pkg::UefiBootServices::allocate_pages");
        let receipt = EvaluatedBindingReceipt::from_evaluation(
            semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]),
            "Build::build",
            &mut receipt_ids,
            EvaluatedBindingProducerClosureDigest::from_bytes([2; 32]).unwrap(),
            1,
            EvaluatedBindingUsage::from_evaluator(1, 1, 1, 100, 0, 0, 1, 0, 1, 0).unwrap(),
            EvaluatedBindingEvaluationDigest::from_bytes([3; 32]).unwrap(),
            1,
            EvaluatedBindingMaterializationDigest::from_bytes([4; 32]).unwrap(),
            EvaluatedFunctionField::identity_for(profile, &selector),
        )
        .unwrap()
        .with_build_origin(
            BuildNativeBindingOrigin {
                requirement_identity: req_id,
                source_occurrence_digest: [5; 32],
                terminal_code: terminal_psi::TerminalPsiIdentity {
                    vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                    program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([6; 32]),
                },
                work_schedule: 1,
                storage_schedule: 1,
                observation_digest: [7; 32],
            },
            receipt_ids.as_table(),
        )
        .unwrap();
        let evaluated =
            EvaluatedFunctionField::from_retained_evidence(profile, Box::new(selector), receipt)
                .unwrap();

        let make_param = |position: u32,
                          structural_type: StructuralTypeId,
                          access: StructuralAccess,
                          qualifications: Vec<StructuralDomainId>| {
            StructuralParameterDeclaration {
                place: PlaceId::new(u64::from(position) + 1).unwrap(),
                position,
                structural_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                qualifications,
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            }
        };
        let make_checked_decl = |name: TerminalIdentityIndex| CheckedMachineDeclaration {
            machine: NominalDeclarationIdentity::new(name),
            state: NominalDeclarationIdentity::new(name),
            semantic_declaration: name,
            parameter_types: Vec::new(),
            callable: name,
            result_type: unit_type,
            contract: [1; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        };
        let make_boundary =
            |id: BoundaryMachineId,
             name: TerminalIdentityIndex,
             structural_parameters: Vec<StructuralParameterDeclaration>,
             result: BoundaryMachineResult,
             membership_ensures: Vec<RuntimeDomainMembership>| {
                BoundaryMachineDeclaration {
                    id,
                    declaration: Some(CheckedBoundaryCallable {
                        source: make_checked_decl(name),
                        service_declaration: [2; 32],
                        execution: CheckedBoundaryExecution::Provider,
                        method_arguments: Vec::new(),
                    }),
                    numeric_intrinsic: None,
                    role: BoundaryDeclarationRole::Callable,
                    kind: BoundaryRequirementKind::Trait,
                    completion: BoundaryCompletion::NormalReturn,
                    unconditional_termination: true,
                    identity: name,
                    owner: NominalDeclarationIdentity::new(name),
                    attachment: None,
                    parameter_order: vec![
                        BoundaryParameterKind::Structural;
                        structural_parameters.len()
                    ],
                    scalar_parameters: Vec::new(),
                    crash_routes: Vec::new(),
                    structural_parameters,
                    result,
                    result_reference_regions: Vec::new(),
                    result_lifetimes: None,
                    requires: Vec::new(),
                    normal_qualifications: Vec::new(),
                    scalar_domain_requirements: Vec::new(),
                    membership_requires: Vec::new(),
                    membership_ensures,
                    scalar_requires: Vec::new(),
                    scalar_ensures: Vec::new(),
                    reference_outputs: Vec::new(),
                    program_local_root_introductions: Vec::new(),
                    content_guarantees: Vec::new(),
                    fixed_service_reach: Vec::new(),
                    service_reach_is_installation_bound: false,
                    owning_service: None,
                    published_service_ceiling: Vec::new(),
                    published_synchronous_entries: Vec::new(),
                }
            };
        let make_machine = |id: MachineId,
                            name: TerminalIdentityIndex,
                            structural_parameters: Vec<StructuralParameterDeclaration>,
                            blocks: Vec<Block>| TerminalMachine {
            call_formations: Vec::new(),
            assembly_target_requirement: Default::default(),
            id,
            attachment: None,
            ranked_scc: None,
            structural_places: Vec::new(),
            block_entry_claims: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: BlockId::new(1).unwrap(),
            blocks,
            contract: MachineContract {
                id: semantic_vocabulary::ContractId::new(id.get()).unwrap(),
                declaration: Some(make_checked_decl(name)),
                selected_application: None,
                parameters: Vec::new(),
                parameter_order: vec![
                    BoundaryParameterKind::Structural;
                    structural_parameters.len()
                ],
                structural_parameters,
                result: TerminalMachineResult::Unit,
                result_lifetimes: None,
                entry_claims: Vec::new(),
                declared_service_reach: None,
                declared_synchronous_entries: None,
                declared_crash_routes: None,
                declared_suspension: None,
                declared_blocking: None,
                declared_must_suspend: false,
                declared_must_block: false,
                declared_must_crash: false,
                published_may_suspend: false,
                published_may_block: false,
                closed_reach_application: None,
                published_service_ceiling: Vec::new(),
                published_synchronous_entries: Vec::new(),
                published_writes: Default::default(),
                termination: semantic_vocabulary::Termination::Terminates,
                content_entry_claims: Vec::new(),
                crash_routes: Vec::new(),
                erased_scalar_formals: Vec::new(),
                erased_proof_formals: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                termination_premises: Vec::new(),
                requires: Vec::new(),
                source_checked_requires: Vec::new(),
                ensures: Vec::new(),
                outcome_specific_ensures: Vec::new(),
            },
        };
        let policy_with_issuance = |identity: &str, routes: Vec<StructuralEstablishmentRoute>| {
            let root_node = schema_reflection::SchemaNodeHandle::from_index(1);
            let schema = schema_reflection::SemanticSchemaGraph::from_nodes(
                vec![
                    schema_reflection::SchemaNode::Invalid,
                    schema_reflection::SchemaNode::Declaration(
                        schema_reflection::DeclarationDescription {
                            owner_identity: identity.into(),
                            identity_is_hermetic: true,
                            name: "Table".into(),
                            shape: schema_reflection::SchemaShape::Empty,
                            supply: "Ordinary".into(),
                            multiplicity: "Unrestricted".into(),
                            type_parameters: Vec::new(),
                            lifetime_parameters: Vec::new(),
                            parameter_references: Vec::new(),
                            application_identity: Some(identity.into()),
                            members: Vec::new(),
                            retired_identities: Vec::new(),
                        },
                    ),
                ],
                root_node,
                schema_reflection::SchemaQueryAuthority::OwningScope {
                    requester_identity: identity.into(),
                },
                Vec::new(),
            )
            .unwrap();
            let issuance = routes
                .into_iter()
                .map(|route| {
                    (
                        (
                            true,
                            [
                                identity.as_bytes().to_vec(),
                                identity.as_bytes().to_vec(),
                                b"rev".to_vec(),
                            ],
                        ),
                        route,
                    )
                })
                .collect();
            StructuralDomainAccessPlan {
                schema,
                issuance: Some(issuance),
                readers: Vec::new(),
                writers: Vec::new(),
                observations: Vec::new(),
                reach: Default::default(),
            }
        };

        let mut wrapper_block = Block::plain(
            BlockId::new(1).unwrap(),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );
        wrapper_block.operations.push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Structural(StructuralOperationResult {
                place: PlaceId::new(10).unwrap(),
                structural_type: ref_view_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
                qualification_establishments: Vec::new(),
                claims: Vec::new(),
            }),
            OperationKind::BoundaryCall {
                boundary: view_boundary_id,
                arguments: Vec::new(),
                structural_arguments: vec![StructuralArgument::whole(
                    PlaceId::new(1).unwrap(),
                    StructuralAccess::SharedBorrow,
                )],
                completion_receipts: Vec::new(),
                requirement_obligations: Vec::new(),
            },
        ));

        let mut module = TerminalModule::declarations();
        module.identities = identities.build();
        module.types.structural_types = vec![
            StructuralTypeDeclaration {
                declaration_identity: sys_table_name,
                quotient_carrier: None,
                id: sys_table_id,
                identity: sys_table_name,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: schema_name,
                quotient_carrier: None,
                id: schema_id,
                identity: schema_name,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![
                        StructuralFieldDeclaration {
                            declaration_identity: field_status_name,
                            inline_carrier: None,
                            id: status_field_id,
                            identity: field_status_name,
                            relevance: Default::default(),
                            field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                                IntegerType::address(64).unwrap(),
                            )),
                            storage: None,
                        },
                        StructuralFieldDeclaration {
                            declaration_identity: field_transmit_name,
                            inline_carrier: None,
                            id: transmit_field_id,
                            identity: field_transmit_name,
                            relevance: Default::default(),
                            field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                                IntegerType::address(64).unwrap(),
                            )),
                            storage: None,
                        },
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: TerminalIdentityIndex::ABSENT,
                quotient_carrier: None,
                id: view_id,
                identity: view_name,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                        byte_size: 12,
                        byte_alignment: 4,
                    }),
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: extent_name,
                quotient_carrier: None,
                id: extent_id,
                identity: extent_name,
                owns_linear_claim: true,
                multiplicity: StructuralMultiplicity::Linear,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![
                        StructuralFieldDeclaration {
                            declaration_identity: extent_base_name,
                            inline_carrier: None,
                            id: extent_base_field,
                            identity: extent_base_name,
                            relevance: Default::default(),
                            field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                                IntegerType::address(64).unwrap(),
                            )),
                            storage: None,
                        },
                        StructuralFieldDeclaration {
                            declaration_identity: extent_len_name,
                            inline_carrier: None,
                            id: extent_len_field,
                            identity: extent_len_name,
                            relevance: Default::default(),
                            field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                                IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                                    .unwrap(),
                            )),
                            storage: None,
                        },
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: TerminalIdentityIndex::ABSENT,
                quotient_carrier: None,
                id: ref_view_id,
                identity: view_name,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Reference {
                    referent: view_id,
                    access: StructuralAccess::SharedBorrow,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];

        // Mirror Stage 05 `DomainIssuance::Planned`: `establishment_routes = Some([])`
        // with the real routes inside `access_policy.issuance`.
        module.types.structural_domains = vec![
            StructuralDomainDeclaration {
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: true,
                predicate: None,
                id: sys_domain_id,
                semantic_domain: DomainSemanticId::new(1).unwrap(),
                identity: sys_domain_name,
                carrier: sys_table_id,
                subject_identity: sys_table_name,
                content_projection: None,
                byte_predicate: None,
                establishment_routes: Some(Vec::new()),
                access_policy: Some(policy_with_issuance("pkg::EfiSystemTable", Vec::new())),
            },
            StructuralDomainDeclaration {
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: true,
                predicate: None,
                id: prov_domain_id,
                semantic_domain: DomainSemanticId::new(2).unwrap(),
                identity: prov_domain_name,
                carrier: view_id,
                subject_identity: schema_name,
                content_projection: None,
                byte_predicate: None,
                establishment_routes: Some(Vec::new()),
                access_policy: Some(policy_with_issuance(
                    "pkg::EfiBootServicesFields",
                    vec![StructuralEstablishmentRoute::ExactMachine {
                        declaration: NominalDeclarationIdentity::new(wrapper_machine_name),
                        machine_identity: wrapper_machine_name,
                    }],
                )),
            },
            StructuralDomainDeclaration {
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: true,
                predicate: None,
                id: granted_domain_id,
                semantic_domain: DomainSemanticId::new(3).unwrap(),
                identity: granted_name,
                carrier: extent_id,
                subject_identity: extent_name,
                content_projection: None,
                byte_predicate: None,
                establishment_routes: None,
                access_policy: None,
            },
            StructuralDomainDeclaration {
                required_memberships: Some(Vec::new()),
                complete_predicate_theory: true,
                predicate: None,
                id: bs_extent_domain_id,
                semantic_domain: DomainSemanticId::new(4).unwrap(),
                identity: bs_extent_name,
                carrier: extent_id,
                subject_identity: extent_name,
                content_projection: None,
                byte_predicate: None,
                establishment_routes: Some(Vec::new()),
                access_policy: Some(policy_with_issuance(
                    "core::Extent",
                    vec![StructuralEstablishmentRoute::BoundaryRequirement {
                        declaration: NominalDeclarationIdentity::new(extent_req_name),
                        requirement_identity: extent_req_name,
                    }],
                )),
            },
        ];

        let op_boundary = make_boundary(
            op_boundary_id,
            op_name,
            vec![make_param(
                0,
                view_id,
                StructuralAccess::SharedBorrow,
                vec![prov_domain_id],
            )],
            BoundaryMachineResult::Unit,
            Vec::new(),
        );
        let view_boundary = make_boundary(
            view_boundary_id,
            view_req_name,
            vec![make_param(
                0,
                extent_id,
                StructuralAccess::SharedBorrow,
                vec![granted_domain_id],
            )],
            BoundaryMachineResult::Structural(terminal_psi::BoundaryStructuralResultDeclaration {
                structural_type: ref_view_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
            }),
            Vec::new(),
        );
        // `EfiSystemTableExtents::boot_services_extent` publishes its sealed domain
        // via `membership_ensures` (as Stage 05 `declare/boundaries.rs` does).
        let extent_boundary = make_boundary(
            extent_boundary_id,
            extent_req_name,
            vec![make_param(
                0,
                sys_table_id,
                StructuralAccess::SharedBorrow,
                vec![sys_domain_id],
            )],
            BoundaryMachineResult::Structural(terminal_psi::BoundaryStructuralResultDeclaration {
                structural_type: extent_id,
                multiplicity: StructuralMultiplicity::Linear,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
            }),
            vec![RuntimeDomainMembership::Structural {
                root: PlaceId::new(1).unwrap(),
                path: Vec::new(),
                version: ContentPlaceVersion::Current,
                domain: bs_extent_domain_id,
            }],
        );
        let forge_extent_boundary = make_boundary(
            forge_extent_boundary_id,
            extent_req_name,
            Vec::new(),
            BoundaryMachineResult::Structural(terminal_psi::BoundaryStructuralResultDeclaration {
                structural_type: extent_id,
                multiplicity: StructuralMultiplicity::Linear,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
            }),
            Vec::new(),
        );
        module.interfaces.boundary_machines = vec![
            op_boundary.clone(),
            view_boundary,
            extent_boundary,
            forge_extent_boundary,
        ];
        let mut surface = ServiceSurface::default();
        let trait_id = surface.identities.intern("pkg::UefiDirectPhysicalEntry");
        surface.trait_name = trait_id;
        surface
            .receiver_applications
            .push(service_surface::ServiceReceiverApplication {
                application: trait_id,
                trait_name: trait_id,
                trait_package_identity: None,
                argument_identities: Vec::new(),
                lifetime_argument_identities: Vec::new(),
                requirement_identities: Vec::new(),
            });
        module
            .interfaces
            .service_schemas
            .push(TerminalServiceSchema {
                declaration: entry_trait,
                application: entry_trait,
                surface: Arc::new(surface),
            });
        module
            .interfaces
            .program_entry_contracts
            .push(TerminalProgramEntryContract {
                target: profile.target_name().to_owned(),
                entry: entry_machine_id,
                schema_declaration: entry_trait,
                schema_application: entry_trait,
                physical_source_digest: [9; 32],
            });
        module.machines = vec![
            make_machine(
                entry_machine_id,
                entry_machine_name,
                vec![make_param(
                    0,
                    sys_table_id,
                    StructuralAccess::SharedBorrow,
                    vec![sys_domain_id],
                )],
                Vec::new(),
            ),
            make_machine(
                wrapper_machine_id,
                wrapper_machine_name,
                vec![make_param(
                    0,
                    extent_id,
                    StructuralAccess::SharedBorrow,
                    vec![granted_domain_id, bs_extent_domain_id],
                )],
                vec![wrapper_block],
            ),
        ];
        let placement = access_admission::test_support::uart_access_plan();
        module
            .access
            .access_view_plans
            .push(TerminalAccessViewPlan {
                carrier: view_id,
                schema: schema_id,
                view_identity: view_name,
                policy_identity: policy_name,
                policy_plan_machine_identity: policy_plan_name,
                schema_identity: schema_name,
                placement: placement.clone(),
                fields: vec![
                    TerminalAccessFieldPlan {
                        access_slot: 0,
                        schema_field: field_status_name,
                        view_field: field_status_name,
                        accessor: view_id,
                        operations: vec![TerminalAccessor {
                            kind: TerminalAccessorKind::Read,
                            boundary: view_boundary_id,
                        }],
                    },
                    TerminalAccessFieldPlan {
                        access_slot: 1,
                        schema_field: field_transmit_name,
                        view_field: field_transmit_name,
                        accessor: view_id,
                        operations: vec![TerminalAccessor {
                            kind: TerminalAccessorKind::Write,
                            boundary: view_boundary_id,
                        }],
                    },
                ],
            });
        module
            .access
            .access_lifecycle_plans
            .push(TerminalAccessLifecyclePlan {
                boundary: view_boundary_id,
                target: None,
                operation: TerminalAccessLifecycleOperation::View,
                execution: TerminalAccessLifecycleExecution::CompilerPrimitive {
                    profile_type: None,
                    profile_requirements: Vec::new(),
                },
                storage: TerminalAccessStorage {
                    carrier: extent_id,
                    owner: TerminalAccessOwner::Extent,
                    base: extent_base_field,
                    length: extent_len_field,
                    granted: granted_domain_id,
                    vacant: None,
                    resident: None,
                },
                schema: schema_id,
                image_fields: Vec::new(),
                policy_identity: policy_name,
                policy_plan_machine_identity: policy_plan_name,
                schema_identity: schema_name,
                placement,
            });
        let empty_retained = RetainedNativeBindings::default();

        // Positive: `ExactMachine` wrapper `view_boot_services_table` traces
        // through `access_policy.issuance` -> `EfiBootServicesTableExtent`
        // (`membership_ensures`) -> `FirmwareArrival` -> `PhysicalEntry`.
        function_field::check_table_issuers(
            &module,
            &op_boundary,
            &evaluated,
            &empty_retained,
            profile,
        )
        .unwrap();

        // Negative 1: wrapper taking an unsealed `AccessView` parameter (view laundering) rejects.
        let mut laundering = module.clone();
        laundering.machines[1]
            .contract
            .structural_parameters
            .push(make_param(
                1,
                view_id,
                StructuralAccess::SharedBorrow,
                Vec::new(),
            ));
        assert!(
            function_field::check_table_issuers(
                &laundering,
                &op_boundary,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );

        // Negative 2: wrapper taking an unrelated `Extent` (missing admitted domain) rejects.
        let mut unrelated_extent = module.clone();
        unrelated_extent.machines[1].contract.structural_parameters[0].qualifications =
            vec![granted_domain_id];
        assert!(
            function_field::check_table_issuers(
                &unrelated_extent,
                &op_boundary,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );

        // Negative 3: wrapper calling a boundary that introduces a fresh `Extent` rejects.
        let mut fresh_extent = module.clone();
        fresh_extent.machines[1].blocks[0]
            .operations
            .push(Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Structural(StructuralOperationResult {
                    place: PlaceId::new(11).unwrap(),
                    structural_type: extent_id,
                    multiplicity: StructuralMultiplicity::Linear,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                }),
                OperationKind::BoundaryCall {
                    boundary: forge_extent_boundary_id,
                    arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    completion_receipts: Vec::new(),
                    requirement_obligations: Vec::new(),
                },
            ));
        assert!(
            function_field::check_table_issuers(
                &fresh_extent,
                &op_boundary,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );

        // Negative 4: wrapper that never calls a validated `View` boundary rejects.
        let mut no_view_call = module.clone();
        no_view_call.machines[1].blocks[0].operations.clear();
        assert!(
            function_field::check_table_issuers(
                &no_view_call,
                &op_boundary,
                &evaluated,
                &empty_retained,
                profile,
            )
            .is_err()
        );

        // Negative 5: `resolve_function_field` on `AccessView` rejects width mismatch
        // (32-bit UART slot vs 64-bit pointer), missing `TerminalAccessViewPlan`,
        // and non-readable (write-only) fields.
        let width_err = resolve_function_field(&module, &op_boundary, &evaluated).unwrap_err();
        assert!(
            width_err.contains("no single native address representation"),
            "unexpected AccessView width error: {width_err}"
        );
        let mut missing_plan = module.clone();
        missing_plan.access.access_view_plans.clear();
        let plan_err = resolve_function_field(&missing_plan, &op_boundary, &evaluated).unwrap_err();
        assert!(
            plan_err.contains("lost its validated access plan"),
            "unexpected missing AccessView plan error: {plan_err}"
        );
        let mut write_only = module.clone();
        write_only.access.access_view_plans[0].fields[0].operations[0].kind =
            TerminalAccessorKind::Write;
        let ro_err = resolve_function_field(&write_only, &op_boundary, &evaluated).unwrap_err();
        assert!(
            ro_err.contains("not readable through the borrowed access view"),
            "unexpected non-readable AccessView field error: {ro_err}"
        );
    }
}
