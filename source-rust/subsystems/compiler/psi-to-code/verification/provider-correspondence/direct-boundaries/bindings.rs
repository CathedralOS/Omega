// Verify a selected direct native boundary leaf against its published Terminal
// Psi callable, service contract, calling ABI, and target realization.
//
// `DirectBoundaryLeaf::bind_to_terminal` binds a projected callable to its
// exact receiving `BoundaryMachineDeclaration`; `validate_calling_custody` and
// `bound_calling_declaration` verify that the single-row plan, calling ABI
// operand coverage, numeric/hosted primitive schema, and foreign calling
// commitments all agree with the accepted module. For plain foreign
// requirements, `validate_plain_execution` ties the leaf to its unique
// completed Build locator receipt.

// Scope boundary: `DirectBindingSource::from_execution` refuses any
// compiler-owned operation that lacks a direct catalog entry; a supplier can
// never take over a compiler-lowered operation by reproducing its calling
// signature, and sharing a template or physical signature never substitutes
// for exact declaration and ABI custody.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
mod schemas;
mod scoped_selection;
pub use scoped_selection::VerifiedDirectProviderSelection;

pub use schemas::{compiler_primitive_schemas, hosted_requirement_schema};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirectBoundaryLeaf {
    pub declaration_identity: String,
    pub callable_identity: String,
    pub satisfied_schema: build_providers::plans::ServiceSchema,
    pub plan: build_providers::plans::ProviderPlan,
    pub satisfied_requirement_identity: String,
    pub target_realization: Option<target::CanonicalFloatRealization>,
    pub execution: DirectBoundaryExecution, // Preserves exact refusal until executable demand activates this row.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DirectBoundaryExecution {
    Foreign(Result<calling_conventions::ExternalBindingRow, Vec<diagnostics::Diagnostic>>),
    Intrinsic(Option<native_intrinsics::CompilerIntrinsicExecutionIdentity>),
    CheckedMachine {
        provider_declaration: String,
        provider_identity: String,
        machine_identity: String,
    },
}

/// Where a direct native binding must get its meaning. A compiler operation
/// without a direct catalog entry is lowered by the compiler, not selected
/// by a supplier, even if the supplier can reproduce its calling signature.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DirectBindingSource {
    Provider,
    CompilerCatalog,
}

impl DirectBindingSource {
    pub const fn from_execution(
        execution: terminal_psi::CheckedBoundaryExecution,
    ) -> Result<Self, &'static str> {
        use terminal_psi::CheckedBoundaryExecution;
        match execution {
            CheckedBoundaryExecution::Provider => Ok(Self::Provider),
            CheckedBoundaryExecution::HostedPrimitive { .. }
            | CheckedBoundaryExecution::NumericPrimitive => Ok(Self::CompilerCatalog),
            CheckedBoundaryExecution::LayoutTargetFacts
            | CheckedBoundaryExecution::OwnedActivation(_)
            | CheckedBoundaryExecution::AccessInitialize
            | CheckedBoundaryExecution::AccessMoveOut
            | CheckedBoundaryExecution::AccessRelocate
            | CheckedBoundaryExecution::AccessView
            | CheckedBoundaryExecution::EmptyRunRelease
            | CheckedBoundaryExecution::RunPartition(_)
            | CheckedBoundaryExecution::RunSlice(_)
            | CheckedBoundaryExecution::ByteRun(_)
            | CheckedBoundaryExecution::ZeroedRun { .. }
            | CheckedBoundaryExecution::CoreResident(_)
            | CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
            | CheckedBoundaryExecution::CoreEach(_)
            | CheckedBoundaryExecution::StaticInterruptInstall
            | CheckedBoundaryExecution::StaticInterruptContext
            | CheckedBoundaryExecution::StaticInterruptBeginCompletion
            | CheckedBoundaryExecution::StaticInterruptFinishCompletion
            | CheckedBoundaryExecution::StaticInterruptArrivalFrame
            | CheckedBoundaryExecution::AlphaConsoleReadByte
            | CheckedBoundaryExecution::AlphaConsoleWriteByte => {
                Err("a direct native binding cannot supply this compiler-owned operation")
            }
        }
    }
}

impl TryFrom<terminal_psi::CheckedBoundaryExecution> for DirectBindingSource {
    type Error = &'static str;

    fn try_from(execution: terminal_psi::CheckedBoundaryExecution) -> Result<Self, Self::Error> {
        Self::from_execution(execution)
    }
}

impl DirectBoundaryLeaf {
    pub fn matches_any_requirement(&self, requirements: &[&str]) -> bool {
        let sorted = requirements.len() > 8 && requirements.is_sorted();
        self.matches_any_requirement_with_sorted(requirements, sorted)
    }

    pub(crate) fn matches_any_sorted_requirement(&self, sorted_requirements: &[&str]) -> bool {
        self.matches_any_requirement_with_sorted(sorted_requirements, sorted_requirements.len() > 8)
    }

    fn matches_any_requirement_with_sorted(&self, requirements: &[&str], sorted: bool) -> bool {
        self.plan.rows.iter().any(|row| {
            let requirement = self.plan.identities.text(row.requirement_identity);
            if sorted {
                requirements.binary_search(&requirement).is_ok()
            } else {
                requirements.contains(&requirement)
            }
        })
    }

    /// Keep the closed callable tied to its original method and complete ABI
    /// instance. Sharing a template or physical signature is insufficient.
    pub fn declared_calling_abi(
        module: &terminal_psi::TerminalModule,
        id: semantic_vocabulary::BoundaryMachineId,
    ) -> Result<&terminal_psi::CallingAbiDeclaration, String> {
        let declaration = module
            .boundary_machine(id)
            .and_then(|boundary| boundary.declaration.as_ref())
            .ok_or("direct binding lost its checked callable declaration")?;
        let abi = module.boundary_calling_abi(id)?;
        let abi_identity = abi.identity(&module.identities)?;
        if !declaration.matches_calling_abi(&module.identities, &abi_identity)? {
            return Err("direct binding has another declaration's calling ABI".into());
        }
        // Only declared native callback binders may be omitted from `abi.operands`.
        let method_arg_count = declaration.method_arguments.len();
        if !all_static_operands_covered(
            method_arg_count,
            abi.operands
                .iter()
                .filter_map(|operand| usize::try_from(operand.ordinal).ok()),
            abi.formals.iter().filter_map(|formal| {
                formal
                    .callback
                    .is_some()
                    .then(|| usize::try_from(formal.ordinal).ok())
                    .flatten()
            }),
        ) {
            return Err(
                "direct binding omitted a non-callback static operand from its calling ABI".into(),
            );
        }
        Ok(abi)
    }

    /// The complete source-issued application owning a directly bound raw
    /// requirement. A native machine realization uses its conformance instead.
    pub fn declared_schema(
        module: &terminal_psi::TerminalModule,
        id: semantic_vocabulary::BoundaryMachineId,
    ) -> Result<&terminal_psi::TerminalServiceSchema, String> {
        Self::declared_schema_with_abi(module, id, None)
    }

    fn declared_schema_with_abi<'module>(
        module: &'module terminal_psi::TerminalModule,
        id: semantic_vocabulary::BoundaryMachineId,
        cached_abi: Option<&'module terminal_psi::CallingAbiDeclaration>,
    ) -> Result<&'module terminal_psi::TerminalServiceSchema, String> {
        let boundary = module
            .boundary_machine(id)
            .ok_or("direct binding names an absent boundary")?;
        if boundary.kind != semantic_vocabulary::BoundaryRequirementKind::Trait
            || boundary.role != terminal_psi::BoundaryDeclarationRole::Callable
            || boundary.numeric_intrinsic.is_some()
            || boundary.declaration.as_ref().is_none_or(|declaration| {
                declaration.execution != terminal_psi::CheckedBoundaryExecution::Provider
            })
        {
            return Err(
                "direct foreign binding needs an ordinary checked trait requirement".into(),
            );
        }
        let service = boundary
            .owning_service
            .ok_or("direct foreign requirement has no owning service application")?;
        let mut services = module
            .interfaces
            .services
            .iter()
            .filter(|row| row.id == service);
        let (Some(service), None) = (services.next(), services.next()) else {
            return Err("direct foreign requirement has no unique service application".into());
        };
        let schema = module.service_schema(boundary.owner.identity(), service.identity)?;
        let abi = match cached_abi {
            Some(abi) => abi,
            None => Self::declared_calling_abi(module, id)?,
        };
        let requirement = module
            .identities
            .text(abi.requirement_identity)
            .filter(|identity| !identity.is_empty())
            .ok_or("direct foreign requirement lost its canonical identity")?;
        let declared_requirement = base_requirement_identity(requirement);
        let mut methods = schema.surface.methods.iter().filter(|method| {
            schema.surface.identity_text(method.requirement_identity) == declared_requirement
        });
        let (Some(method), None) = (methods.next(), methods.next()) else {
            return Err("direct foreign requirement has no unique complete declared method".into());
        };
        terminal_semantics::validate_boundary_memberships(module, boundary, method)?;
        Ok(schema)
    }

    /// Plain requirements owe their own full checked contract and a completed
    /// Build locator. No external conformance substitutes for this association.
    pub fn validate_plain_execution<'binding>(
        &'binding self,
        module: &terminal_psi::TerminalModule,
        evaluated: &'binding [build_providers::plans::EvaluatedNativeBinding],
        identities: &'binding terminal_psi::TerminalIdentityTable,
    ) -> Result<native_binding_admission::NativeBindingInput<'binding>, String> {
        let boundary = self.bound_calling_declaration(module)?;
        let DirectBoundaryExecution::Foreign(Ok(binding)) = &self.execution else {
            return Err("plain requirement has no completed foreign execution".into());
        };
        if binding.target_name != self.plan.target
            || self.plan.provider_declaration.is_some()
            || !self.plan.provider_type.is_empty()
            || !binding.provider_type.is_empty()
        {
            return Err("plain binding changes its target or invents a named provider".into());
        }
        let requirement_text = self
            .plan
            .identities
            .text(self.plan.rows[0].requirement_identity);
        let mut receipts = evaluated.iter().filter(|row| {
            row.target().target_name() == self.plan.target
                && row.receipt().producer_package().is_some()
                && row.receipt().build_origin().is_some_and(|origin| {
                    identities.text(origin.requirement_identity) == Some(requirement_text)
                })
        });
        let (Some(receipt), None) = (receipts.next(), receipts.next()) else {
            return Err("plain requirement has no unique completed Build locator receipt".into());
        };
        receipt.reintern_producer(
            identities,
            &mut terminal_psi::TerminalIdentityTableBuilder::default(),
        )?;
        if self.plan.rows[0].binding != receipt.provider_binding() {
            return Err("plain binding changes its evaluated locator or receipt".into());
        }
        match (receipt, &binding.binding) {
            (
                build_providers::plans::EvaluatedNativeBinding::Import(import),
                calling_conventions::ExternalBindingKind::Import { locator },
            ) if import.locator() == locator => {}
            (
                build_providers::plans::EvaluatedNativeBinding::Syscall(syscall),
                calling_conventions::ExternalBindingKind::Syscall { number },
            ) if syscall.number() == *number => {}
            (
                build_providers::plans::EvaluatedNativeBinding::FunctionField(field),
                calling_conventions::ExternalBindingKind::FunctionField(candidate),
            ) if *candidate
                == native_binding_admission::resolve_function_field(module, boundary, field)? => {}
            _ => return Err("plain binding changes its normalized execution mechanism".into()),
        }
        Ok(native_binding_admission::NativeBindingInput {
            boundary: boundary.id,
            binding: receipt,
            identities,
            schema: &self.satisfied_schema,
        })
    }

    pub fn receiving_declaration<'module>(
        &self,
        module: &'module terminal_psi::TerminalModule,
    ) -> Result<Option<&'module terminal_psi::BoundaryMachineDeclaration>, String> {
        let mut declarations = module
            .interfaces
            .boundary_machines
            .iter()
            .filter(|boundary| {
                boundary.declaration.as_ref().is_some_and(|declaration| {
                    module.identities.text(
                        if boundary.kind == semantic_vocabulary::BoundaryRequirementKind::Trait
                            || declaration.execution
                                != terminal_psi::CheckedBoundaryExecution::Provider
                        {
                            declaration.source.semantic_declaration
                        } else {
                            declaration.source.machine.identity()
                        },
                    ) == Some(self.declaration_identity.as_str())
                        && module.identities.text(declaration.source.callable)
                            == Some(self.callable_identity.as_str())
                })
            });
        let boundary = declarations.next();
        if declarations.next().is_some() {
            return Err("direct boundary leaf has multiple exact Terminal declarations".into());
        }
        Ok(boundary)
    }

    /// Bind the projected callable to its exact receiving declaration before
    /// deriving any schema-keyed permission or executable realization.
    /// A retained but unused source declaration may be absent from this module.
    pub fn bind_to_terminal(
        &mut self,
        module: &terminal_psi::TerminalModule,
    ) -> Result<bool, String> {
        let Some(boundary) = self.receiving_declaration(module)? else {
            return Ok(false);
        };
        self.validate_calling_custody()?;
        let identity = module
            .identities
            .text(boundary.identity)
            .filter(|text| !text.is_empty())
            .ok_or("direct boundary leaf has no Terminal boundary identity")?;
        let declaration = std::sync::Arc::make_mut(&mut self.plan.schema.declaration);
        let terminal_requirement = declaration.identities.intern(identity);
        declaration.trait_name = terminal_requirement;
        self.plan.rows[0].requirement_identity = self.plan.identities.intern(identity);
        if self.plan.rows[0].calling_signature.is_none() {
            self.plan.rows[0].declared_requirement_identity =
                self.plan.rows[0].requirement_identity;
            declaration.methods[0].requirement_identity = terminal_requirement;
        }
        if let DirectBoundaryExecution::Foreign(Ok(binding)) = &mut self.execution {
            binding.trait_name = identity.to_owned();
            binding.requirement_identity = identity.to_owned();
        }
        self.validate_bound_calling_custody(module)?;
        Ok(true)
    }

    pub fn validate_calling_custody(&self) -> Result<(), String> {
        self.satisfied_schema
            .declaration
            .validate_receiver_applications()?;
        self.satisfied_schema.validate_calling_applications()?;
        let [row] = self.plan.rows.as_slice() else {
            return Err("direct boundary does not retain one callable row".into());
        };
        let [method] = self.plan.schema.declaration.methods.as_slice() else {
            return Err("direct boundary does not retain one callable contract".into());
        };
        let route = self.plan.identities.text(row.requirement_identity);
        if route.is_empty() {
            return Err("direct callable route has no requirement identity".into());
        }
        let declared = self.plan.identities.text(row.declared_requirement_identity);
        if self.plan.schema.identity_text(method.requirement_identity) != declared {
            return Err("direct method coordinate differs from its declared requirement".into());
        }
        if let Some(signature) = row.calling_signature {
            let DirectBoundaryExecution::Foreign(Ok(binding)) = &self.execution else {
                return Err(
                    "direct ABI instance has no completed foreign Calling application".into(),
                );
            };
            let [application] = binding.calling_applications.as_slice() else {
                return Err("direct ABI instance has no unique foreign Calling application".into());
            };
            if signature != application.abi.id()
                || declared != base_requirement_identity(&application.abi.requirement_identity)
                || declared != base_requirement_identity(&self.satisfied_requirement_identity)
            {
                return Err("direct ABI instance changes its original declared method".into());
            }
        } else if declared != route {
            return Err("direct callable projection changes its declared route".into());
        }
        if self
            .plan
            .schema
            .identity_text(self.plan.schema.declaration.trait_name)
            != route
        {
            return Err("direct schema coordinate differs from its callable route".into());
        }
        if !self
            .plan
            .schema
            .declaration
            .receiver_applications
            .is_empty()
        {
            return Err("synthetic direct route retained a public receiver roster".into());
        }
        if !self.plan.schema.calling_applications.is_empty() {
            return Err("synthetic direct route relabelled public calling attachments".into());
        }
        let source = &self.satisfied_schema;
        let mut sources = source.declaration.methods.iter().filter(|method| {
            source.identity_text(method.requirement_identity) == self.satisfied_requirement_identity
        });
        let original = sources
            .next()
            .ok_or("direct boundary lost its original requirement")?;
        if sources.next().is_some() {
            return Err("direct boundary has competing original requirements".into());
        }
        let original_coordinate = self
            .plan
            .schema
            .declaration
            .identities
            .id_at(&self.satisfied_requirement_identity)
            .ok_or("direct callable table lost its original declaration coordinate")?;
        let mut projected = method.clone();
        projected.requirement_identity = original_coordinate;
        if !projected.eq_in(
            &self.plan.schema.declaration.identities,
            original,
            &source.declaration.identities,
        ) {
            return Err("direct callable changed its original semantic contract".into());
        }
        let DirectBoundaryExecution::Foreign(Ok(binding)) = &self.execution else {
            return Ok(());
        };
        if binding.requirement_identity != route {
            return Err("direct foreign execution changed its callable coordinate".into());
        }
        let expected = source.calling_for_requirement(original.requirement_identity);
        if !expected.is_empty() && expected.len() != binding.calling_applications.len() {
            return Err(
                "direct foreign execution changed its complete selected calling roster".into(),
            );
        }
        for (position, application) in binding.calling_applications.iter().enumerate() {
            if binding.calling_applications[..position]
                .iter()
                .any(|previous| previous.abi == application.abi)
            {
                return Err(
                    "direct foreign execution repeats a declaration ABI application".into(),
                );
            }
            if base_requirement_identity(&application.requirement_identity)
                != base_requirement_identity(&self.satisfied_requirement_identity)
                || base_requirement_identity(&application.abi.requirement_identity)
                    != base_requirement_identity(&self.satisfied_requirement_identity)
                || application.recomputed_commitment()? != application.commitment
            {
                return Err("direct foreign execution changed its public declaration ABI".into());
            }
            if !expected.is_empty() {
                let selected = source
                    .calling_application(&application.abi)
                    .ok_or("direct foreign execution has no such selected declaration ABI")?;
                if selected.report_fingerprint != application.report_fingerprint
                    || selected.commitment.as_bytes() != application.commitment
                {
                    return Err(
                        "direct foreign execution substituted its selected calling policy".into(),
                    );
                }
            }
        }
        Ok(())
    }

    pub fn validate_bound_calling_custody(
        &self,
        module: &terminal_psi::TerminalModule,
    ) -> Result<(), String> {
        self.bound_calling_declaration(module).map(|_| ())
    }

    /// Return the checked declaration from the same validation used by
    /// calling and native receipt consumers.
    pub fn bound_calling_declaration<'module>(
        &self,
        module: &'module terminal_psi::TerminalModule,
    ) -> Result<&'module terminal_psi::BoundaryMachineDeclaration, String> {
        self.validate_calling_custody()?;
        let route = self
            .plan
            .identities
            .text(self.plan.rows[0].requirement_identity);
        let mut matching = module
            .interfaces
            .boundary_machines
            .iter()
            .filter(|boundary| {
                module.identities.text(boundary.identity) == Some(route)
                    && boundary.declaration.as_ref().is_some_and(|declaration| {
                        module.identities.text(
                            if boundary.kind == semantic_vocabulary::BoundaryRequirementKind::Trait
                                || declaration.execution
                                    != terminal_psi::CheckedBoundaryExecution::Provider
                            {
                                declaration.source.semantic_declaration
                            } else {
                                declaration.source.machine.identity()
                            },
                        ) == Some(self.declaration_identity.as_str())
                            && module.identities.text(declaration.source.callable)
                                == Some(self.callable_identity.as_str())
                    })
            });
        let boundary = matching
            .next()
            .ok_or("direct callable route has no exact receiving declaration")?;
        if matching.next().is_some() {
            return Err(
                "direct callable route rejoins multiple exact Source/Terminal declarations".into(),
            );
        }
        let execution = boundary
            .declaration
            .as_ref()
            .ok_or("direct callable route lost its checked declaration")?
            .execution;
        DirectBindingSource::try_from(execution)?;
        let numeric = execution == terminal_psi::CheckedBoundaryExecution::NumericPrimitive;
        if numeric {
            let expected_schema = schemas::numeric_requirement_schema(module, boundary)?;
            if self.satisfied_schema != expected_schema {
                return Err("numeric leaf changes its canonical declared schema".into());
            }
            let meaning = boundary
                .numeric_intrinsic
                .ok_or("numeric leaf lost its closed meaning")?;
            let profile = target::TargetProfile::from_canonical_target_name(&self.plan.target)
                .map_err(|_| "numeric leaf has an unknown target")?;
            let declaration = terminal_semantics::numeric_primitives::float_declaration(meaning)?;
            let expected = profile.float_realization(declaration);
            if self.target_realization != Some(expected) {
                return Err(
                    "numeric leaf differs from its target realization and admissions".into(),
                );
            }
            match expected {
                target::CanonicalFloatRealization::CatalogIntrinsic { .. } => {
                    if self.execution != DirectBoundaryExecution::Intrinsic(Some(meaning.into())) {
                        return Err("numeric leaf changes its declared operation".into());
                    }
                }
                target::CanonicalFloatRealization::CheckedMachine { machine, .. } => {
                    let (_, candidate) =
                        terminal_semantics::numeric_primitives::checked_float_machine_candidate(
                            module,
                            boundary.id,
                            machine,
                        )?;
                    let expected_declaration = module
                        .identities
                        .text(candidate.provider_declaration.identity())
                        .ok_or("checked float candidate lost its declaration identity")?;
                    let expected_provider = module
                        .identities
                        .text(candidate.provider_identity)
                        .ok_or("checked float candidate lost its provider identity")?;
                    let expected_machine = module
                        .identities
                        .text(candidate.candidate_identity)
                        .ok_or("checked float candidate lost its machine identity")?;
                    let DirectBoundaryExecution::CheckedMachine {
                        provider_declaration,
                        provider_identity,
                        machine_identity,
                    } = &self.execution
                    else {
                        return Err("checked float leaf lost its checked-machine execution".into());
                    };
                    if provider_declaration != expected_declaration
                        || provider_identity != expected_provider
                        || machine_identity != expected_machine
                        || self.plan.provider_declaration.as_deref() != Some(expected_declaration)
                        || self.plan.provider_type != expected_provider
                        || self.plan.origin_package_identity
                            != candidate.source_candidate_package_identity
                    {
                        return Err(
                            "checked float leaf disagrees with its authenticated candidate".into(),
                        );
                    }
                    let build_providers::plans::ProviderBinding::CheckedAdapter {
                        machine_identity: row_machine,
                        machine_package_identity,
                    } = &self.plan.rows[0].binding
                    else {
                        return Err(
                            "checked float leaf lost its checked-adapter row binding".into()
                        );
                    };
                    if self.plan.identity_text(*row_machine) != expected_machine
                        || *machine_package_identity != candidate.source_candidate_package_identity
                    {
                        return Err(
                            "checked float leaf row binding differs from its authenticated machine"
                                .into(),
                        );
                    }
                }
                target::CanonicalFloatRealization::Unsupported { .. } => {
                    return Err(
                        "numeric leaf claims an unsupported canonical float realization".into(),
                    );
                }
            }
        } else if self.target_realization.is_some() {
            return Err("a nonnumeric leaf carries a numeric target realization".into());
        }
        if numeric {
            return Ok(boundary);
        }
        if let terminal_psi::CheckedBoundaryExecution::HostedPrimitive {
            operation,
            requirement,
        } = execution
        {
            let expected = schemas::hosted_requirement_schema(module, operation, requirement)?;
            let execution = match operation {
                language_core::sealed_intrinsics::HostedOperation::ProcessExit => {
                    native_intrinsics::CompilerIntrinsicExecutionIdentity::HostedExitProcessI32
                }
                language_core::sealed_intrinsics::HostedOperation::ConsoleWriteByte
                | language_core::sealed_intrinsics::HostedOperation::ConsoleReadByte => {
                    return Err("hosted primitive has no exact native execution".into());
                }
            };
            if self.satisfied_schema != expected
                || self.execution != DirectBoundaryExecution::Intrinsic(Some(execution))
            {
                return Err("hosted primitive changes its canonical contract or execution".into());
            }
            return Ok(boundary);
        }
        let mut cached_declaration = None;
        if let Some(signature) = self.plan.rows[0].calling_signature {
            let declaration = Self::declared_calling_abi(module, boundary.id)?;
            if signature != declaration.id
                || module
                    .identities
                    .text(declaration.requirement_identity)
                    .map(base_requirement_identity)
                    != Some(base_requirement_identity(
                        &self.satisfied_requirement_identity,
                    ))
            {
                return Err("direct selected ABI changes its bound original declaration".into());
            }
            cached_declaration = Some(declaration);
        }
        if boundary.kind == semantic_vocabulary::BoundaryRequirementKind::Trait {
            let declaration = match cached_declaration {
                Some(declaration) => declaration,
                None => Self::declared_calling_abi(module, boundary.id)?,
            };
            let schema = Self::declared_schema_with_abi(module, boundary.id, Some(declaration))?;
            let requirement = module
                .identities
                .text(declaration.requirement_identity)
                .ok_or("direct foreign binding lost its declared template")?;
            if self.satisfied_schema.declaration.as_ref() != schema.surface.as_ref()
                || base_requirement_identity(&self.satisfied_requirement_identity)
                    != base_requirement_identity(requirement)
                || self.plan.rows[0].calling_signature != Some(declaration.id)
            {
                return Err(
                    "direct foreign binding changes its complete declared service contract".into(),
                );
            }
            let DirectBoundaryExecution::Foreign(Ok(binding)) = &self.execution else {
                return Err("plain foreign requirement has no evaluated foreign execution".into());
            };
            if binding.calling_applications.len() != 1 {
                return Err("direct foreign binding has no exact declared Calling instance".into());
            }
            let abi = declaration.identity(&module.identities)?;
            let application = binding
                .calling_application(&abi)
                .ok_or("direct foreign binding changes its exact declaration ABI")?;
            if application.recomputed_commitment()? != application.commitment {
                return Err("direct foreign binding changes its Calling commitment".into());
            }
        }
        Ok(boundary)
    }
}

// Uses a `u64` bitmask for <= 64 arguments to stay off the heap, falling back
// to a heap bitmap only for unusually wide signatures.
fn all_static_operands_covered(
    method_arg_count: usize,
    operand_ordinals: impl IntoIterator<Item = usize>,
    callback_ordinals: impl IntoIterator<Item = usize>,
) -> bool {
    if method_arg_count == 0 {
        return true;
    }
    if method_arg_count <= 64 {
        let mut covered = 0u64;
        for ordinal in operand_ordinals {
            if ordinal < method_arg_count {
                covered |= 1u64 << ordinal;
            }
        }
        for ordinal in callback_ordinals {
            if ordinal < method_arg_count {
                covered |= 1u64 << ordinal;
            }
        }
        let expected = if method_arg_count == 64 {
            u64::MAX
        } else {
            (1u64 << method_arg_count) - 1
        };
        return covered == expected;
    }
    let mut covered = vec![false; method_arg_count];
    for ordinal in operand_ordinals {
        if ordinal < method_arg_count {
            covered[ordinal] = true;
        }
    }
    for ordinal in callback_ordinals {
        if ordinal < method_arg_count {
            covered[ordinal] = true;
        }
    }
    covered.into_iter().all(|seen| seen)
}

// Strips a trailing `#<digits>` overload disambiguator so ABI and schema checks
// compare against the base declared requirement identity.
fn base_requirement_identity(name: &str) -> &str {
    name.rsplit_once('#')
        .filter(|(_, suffix)| {
            !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
        })
        .map_or(name, |(base, _)| base)
}

#[cfg(test)]
mod tests {
    use super::{DirectBindingSource, all_static_operands_covered};
    use terminal_psi::CheckedBoundaryExecution;

    #[test]
    fn a_provider_cannot_take_over_a_compiler_operation() {
        assert_eq!(
            DirectBindingSource::try_from(CheckedBoundaryExecution::Provider),
            Ok(DirectBindingSource::Provider)
        );
        assert_eq!(
            DirectBindingSource::try_from(CheckedBoundaryExecution::NumericPrimitive),
            Ok(DirectBindingSource::CompilerCatalog)
        );
        assert_eq!(
            DirectBindingSource::try_from(CheckedBoundaryExecution::AccessMoveOut),
            Err("a direct native binding cannot supply this compiler-owned operation")
        );
    }

    #[test]
    fn static_operand_coverage_handles_inline_64_and_overflow() {
        assert!(all_static_operands_covered(0, [], []));
        assert!(all_static_operands_covered(
            64,
            (0..64).step_by(2),
            (1..64).step_by(2)
        ));
        assert!(!all_static_operands_covered(
            64,
            (0..64).filter(|&i| i != 41 && i % 2 == 0),
            (1..64).filter(|&i| i != 41 && i % 2 == 1),
        ));
        assert!(all_static_operands_covered(72, 0..36, 36..72));
        assert!(!all_static_operands_covered(72, 0..35, 36..72));
    }
}
