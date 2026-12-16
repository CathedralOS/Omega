use crate::source_state::TypedTrees;
use crate::source_state::invocations::InvocationTarget;
use crate::source_state::provider_declarations::ProviderPlanningContext;
use crate::source_state::types::TypeReferenceHandle;
use application_identity::callback_declarations::BOUNDARY_NATIVE_PARAMETER_CAPACITY;
use application_identity::callback_declarations::BoundaryCallbackBinderDeclaration;
use application_identity::callback_declarations::BoundaryDirectCallbackDeclaration;
use application_identity::callback_declarations::BoundaryRuntimeFormal;
use application_identity::callback_declarations::BoundaryTelescope;
use arena::Arena;
use semantic_vocabulary::{
    PackageKeyIdentity, callback_requirement_id, nominal_callback_binder_id,
    nominal_callback_native_parameter_id,
};
use symbols::SymbolHandle;

fn symbol_sort_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

pub(crate) mod abi_signatures {
    use super::{BoundarySignatureDeclaration, PreparedBoundarySignatures, symbol_sort_key};
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_state::types::TypeReferenceHandle;
    use application_identity::callback_declarations::BoundaryTelescope;
    pub use semantic_vocabulary::CallingStaticOperand;
    use semantic_vocabulary::{CallingGenericFormal, CallingOperandKind, CallingSignatureId};
    use symbols::SymbolHandle;

    #[derive(Clone, PartialEq, Eq)]
    pub struct PreparedAbiStorage {
        pub parameters: Vec<TypeReferenceHandle>,
        pub result: TypeReferenceHandle,
        pub substitutions: Vec<(SymbolHandle, TypeReferenceHandle)>,
    }

    #[derive(PartialEq, Eq)]
    pub struct PreparedAbiSource {
        pub source: SymbolHandle,
        pub formals: Vec<CallingGenericFormal>,
        pub default_eligible: bool,
        pub physical_owner: Result<semantic_vocabulary::CallingDeclarationOwner, String>,
        pub telescope: Result<BoundaryTelescope, String>,
        pub storage: Result<PreparedAbiStorage, String>,
    }

    pub struct PreparedBoundaryAbiSignature {
        pub id: CallingSignatureId,
        pub requirement_identity: String,
        pub declaring_application: String,
        pub operands: Vec<CallingStaticOperand>,
        pub projections: Vec<PreparedAbiSource>,
    }

    impl PreparedBoundaryAbiSignature {
        /// Build and Product are separate checked programs even when their
        /// copies of a declaration have the same portable ABI key.
        pub fn projections_in_context<'a>(
            &'a self,
            typed: &'a TypedTrees,
            context: source_provenance::DependencyScope,
        ) -> impl Iterator<Item = &'a PreparedAbiSource> {
            self.projections.iter().filter(move |projection| {
                projection.source.is_valid()
                    && typed
                        .symbols
                        .symbol_is_in_dependency_scope(projection.source, context)
            })
        }
    }

    pub(crate) fn prepare(
        catalog: &mut PreparedBoundarySignatures,
        typed: &TypedTrees,
        applied_roots: &[crate::source_state::trait_definition::AppliedTraitScope<'_>],
    ) {
        prepare_scoped(catalog, typed, applied_roots, true, None);
    }

    pub(crate) fn prepare_scoped(
        catalog: &mut PreparedBoundarySignatures,
        typed: &TypedTrees,
        applied_roots: &[crate::source_state::trait_definition::AppliedTraitScope<'_>],
        include_captured: bool,
        inherited_machines: Option<&[SymbolHandle]>,
    ) {
        let mut rows = Vec::with_capacity(catalog.declarations.len());
        let mut row_index: Vec<(CallingSignatureId, usize)> =
            Vec::with_capacity(catalog.declarations.len());
        let mut boundaries = Vec::with_capacity(catalog.declarations.len());
        let mut declaration_index = Vec::with_capacity(catalog.declarations.len());
        for (handle, declaration) in catalog.declarations.iter() {
            declaration_index.push((symbol_sort_key(declaration.symbol), handle));
            let (outer, open) = default_scope(typed, declaration);
            let projection = if open {
                Err("declaration ABI requires its complete declaring and non-callback local application".into())
            } else {
                declaration
                    .projection
                    .as_ref()
                    .map_err(Clone::clone)
                    .map(|prepared| PreparedAbiStorage {
                        parameters: prepared.parameter_types.clone(),
                        result: prepared.return_type,
                        substitutions: Vec::new(),
                    })
            };
            let id = insert(
                typed,
                &mut rows,
                &mut row_index,
                declaration,
                outer,
                Vec::new(),
                projection,
            );
            boundaries.push((declaration.symbol, Ok(id)));
        }
        if declaration_index.len() > 1 {
            declaration_index.sort_unstable_by_key(|(key, _)| *key);
        }
        let find_declaration = |symbol: SymbolHandle| -> Option<&BoundarySignatureDeclaration> {
            let key = symbol_sort_key(symbol);
            let index = declaration_index.partition_point(|(entry, _)| *entry < key);
            declaration_index
                .get(index)
                .filter(|(entry, _)| *entry == key)
                .map(|(_, handle)| catalog.declarations.get(*handle))
        };

        for closed in typed.closed_requirement_applications() {
            let Some(declaration) = find_declaration(closed.template) else {
                continue;
            };
            let prepared = (|| {
                let outer = typed
                    .type_identity_text(closed.portable_trait_application_identity)
                    .filter(|identity| !identity.is_empty())
                    .ok_or("declaration ABI lost its portable declaring application")?
                    .to_owned();
                let (_, signature) = typed
                    .trait_machine_signature(closed.template)
                    .ok_or("declaration ABI lost its exact template")?;
                let parameters = typed.state_signature_type_parameters(signature);
                let bindings = typed.static_machine_application_bindings(closed.application);
                if parameters.len() != bindings.len()
                    || parameters.len() != closed.portable_local_arguments.len()
                    || parameters
                        .iter()
                        .zip(bindings)
                        .any(|(parameter, binding)| parameter.symbol != binding.parameter)
                {
                    return Err(
                        "declaration ABI static operands differ from the complete declared telescope"
                            .to_owned(),
                    );
                }
                let mut operands = Vec::new();
                for (ordinal, ((parameter, identity), argument)) in parameters
                    .iter()
                    .zip(closed.portable_local_arguments)
                    .zip(closed.local_arguments)
                    .enumerate()
                {
                    if callback_binder(declaration, parameter).is_some() {
                        continue;
                    }
                    operands.push(CallingStaticOperand {
                        ordinal: u32::try_from(ordinal)
                            .map_err(|_| "declaration ABI has too many static operands")?,
                        kind: operand_kind(&parameter.kind),
                        identity: typed
                            .requirement_argument_identity_text(*argument, *identity)
                            .filter(|identity| !identity.is_empty())
                            .ok_or("declaration ABI lost a portable static operand")?
                            .to_owned(),
                    });
                }
                // Storage must use the same closed header as the checked call.
                // Reapplying root substitutions leaves nested array extents open.
                Ok(insert(
                    typed,
                    &mut rows,
                    &mut row_index,
                    declaration,
                    outer,
                    operands,
                    Ok(PreparedAbiStorage {
                        parameters: typed
                            .state_signature_parameters(closed.signature)
                            .iter()
                            .map(|parameter| parameter.type_reference)
                            .collect(),
                        result: closed.signature.return_type,
                        substitutions: Vec::new(),
                    }),
                ))
            })();
            boundaries.push((closed.signature.symbol, prepared));
        }

        if !applied_roots.is_empty() || include_captured {
            let mut visit_root =
                |root: &crate::source_state::trait_definition::AppliedTraitScope<'_>| {
                    root.visit(typed, &mut |scope| {
                        if !scope.declaration.is_boundary {
                            return;
                        }
                        for declared in typed.trait_machine_signatures(scope.declaration) {
                            let Some(declaration) = find_declaration(declared.symbol) else {
                                continue;
                            };
                            if typed
                                .state_signature_type_parameters(declared)
                                .iter()
                                .any(|parameter| callback_binder(declaration, parameter).is_none())
                            {
                                continue;
                            }
                            let Some(outer) = scope
                                .portable_application_identity(typed)
                                .and_then(|identity| typed.type_identity_text(identity))
                                .filter(|identity| !identity.is_empty())
                            else {
                                continue;
                            };
                            let signature = typed
                                .applied_callable_signature(scope, declaration.symbol)
                                .or_else(|| {
                                    (scope.substitutions.is_empty()
                                        && scope.declaration.lifetime_parameters.is_empty())
                                    .then_some(declared)
                                });
                            let projection = signature
                                .map(|signature| PreparedAbiStorage {
                                    parameters: typed
                                        .state_signature_parameters(signature)
                                        .iter()
                                        .map(|parameter| parameter.type_reference)
                                        .collect(),
                                    result: signature.return_type,
                                    substitutions: Vec::new(),
                                })
                                .ok_or_else(|| {
                                    "declaration ABI lost its applied logical signature".to_owned()
                                });
                            insert(
                                typed,
                                &mut rows,
                                &mut row_index,
                                declaration,
                                outer.to_owned(),
                                Vec::new(),
                                projection,
                            );
                        }
                    });
                };
            for root in applied_roots {
                visit_root(root);
            }
            if include_captured {
                for (_, application) in typed.captured_machine_applications.iter() {
                    if let Some(root) = application.conformance_application.trait_scope.scope(typed)
                    {
                        visit_root(&root);
                    }
                }
            }
        }

        if boundaries.len() > 1 {
            boundaries.sort_unstable_by_key(|(symbol, _)| symbol_sort_key(*symbol));
        }
        let find_boundary = |target: SymbolHandle| {
            let key = symbol_sort_key(target);
            let index = boundaries.partition_point(|(symbol, _)| symbol_sort_key(*symbol) < key);
            boundaries
                .get(index)
                .filter(|(symbol, _)| *symbol == target)
                .map(|(_, application)| application)
        };
        let governing_application = |machine: &crate::source_state::machine::Machine| {
            let mut applications = typed
                .machine_trait_conformances(machine)
                .iter()
                .filter_map(|conformance| {
                    crate::source_state::machine::resolve_satisfied_declaration(
                        typed,
                        machine,
                        conformance,
                    )
                })
                .filter_map(|declaration| find_boundary(declaration.symbol()).cloned());
            match (applications.next(), applications.next()) {
                (Some(application), None) => Some(application),
                _ => None,
            }
        };
        let mut inherited = Vec::new();
        let mut record_inherited = |machine: &crate::source_state::machine::Machine| {
            if machine.body_is_present || find_boundary(machine.symbol).is_some() {
                return;
            }
            let application = if matches!(
                machine.supply_mode,
                source_declarations::MachineSupplyMode::ExternalRealization { .. }
                    | source_declarations::MachineSupplyMode::Boundary
            ) {
                governing_application(machine)
            } else {
                None
            };
            if let Some(application) = application {
                inherited.push((machine.symbol, application));
            }
        };
        if let Some(symbols) = inherited_machines {
            for &symbol in symbols {
                if let Some(machine) = typed.machine_by_symbol(symbol) {
                    record_inherited(machine);
                }
            }
        } else {
            for machine in typed.machines() {
                record_inherited(machine);
            }
        }
        if !inherited.is_empty() {
            boundaries.extend(inherited);
            if boundaries.len() > 1 {
                boundaries.sort_unstable_by_key(|(symbol, _)| symbol_sort_key(*symbol));
            }
        }

        let mut applications = Vec::new();
        for (handle, application) in catalog.calling.applications() {
            let prepared = (|| {
                let declaration = catalog
                    .applied_declaration(application)
                    .ok_or("calling census lost its exact signature declaration")?;
                let scope = application
                    .declaring_scope
                    .as_ref()
                    .and_then(|scope| scope.scope(typed))
                    .ok_or("calling census lost its exact declaring scope")?;
                let outer = scope
                    .portable_application_identity(typed)
                    .and_then(|identity| typed.type_identity_text(identity))
                    .filter(|identity| !identity.is_empty())
                    .ok_or("calling census lost its portable declaring application")?
                    .to_owned();
                let (_, declared) = typed
                    .trait_machine_signature(declaration.symbol)
                    .ok_or("calling census lost its exact template")?;
                let locals = typed.state_signature_type_parameters(declared);
                if locals
                    .iter()
                    .all(|parameter| callback_binder(declaration, parameter).is_some())
                {
                    let signature = typed
                        .applied_callable_signature(&scope, declaration.symbol)
                        .or_else(|| {
                            (scope.substitutions.is_empty()
                                && scope.declaration.lifetime_parameters.is_empty())
                            .then_some(declared)
                        });
                    let projection = signature
                        .map(|signature| PreparedAbiStorage {
                            parameters: typed
                                .state_signature_parameters(signature)
                                .iter()
                                .map(|parameter| parameter.type_reference)
                                .collect(),
                            result: signature.return_type,
                            substitutions: Vec::new(),
                        })
                        .ok_or_else(|| {
                            "declaration ABI lost its applied logical signature".to_owned()
                        });
                    let id = insert(
                        typed,
                        &mut rows,
                        &mut row_index,
                        declaration,
                        outer,
                        Vec::new(),
                        projection,
                    );
                    return Ok(vec![id]);
                }
                Ok(rows
                    .iter()
                    .filter(|row| {
                        row.requirement_identity == declaration.requirement_identity
                            && row.declaring_application == outer
                            && !row.operands.is_empty()
                    })
                    .map(|row| row.id)
                    .collect())
            })();
            applications.push((handle, prepared));
        }
        for (application, ids) in applications {
            catalog.calling.set_abi_signatures(application, ids);
        }
        catalog.abi_signatures = rows;
        catalog.boundary_abis = boundaries;
    }

    fn default_scope(
        typed: &TypedTrees,
        declaration: &BoundarySignatureDeclaration,
    ) -> (String, bool) {
        let Some((owner, signature)) = typed.trait_machine_signature(declaration.symbol) else {
            return (declaration.requirement_identity.clone(), false);
        };
        let scope = crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(owner);
        let outer = scope
            .portable_application_identity(typed)
            .and_then(|identity| typed.type_identity_text(identity))
            .unwrap_or_default()
            .to_owned();
        let open = !typed.trait_type_parameters(owner).is_empty()
            || !owner.lifetime_parameters.is_empty()
            || typed
                .state_signature_type_parameters(signature)
                .iter()
                .any(|parameter| callback_binder(declaration, parameter).is_none());
        (outer, open)
    }

    fn callback_binder(
        declaration: &BoundarySignatureDeclaration,
        parameter: &TypeParameter,
    ) -> Option<semantic_vocabulary::StaticMachineBinderId> {
        let prepared = declaration.projection.as_ref().ok()?;
        prepared
            .callback_sources
            .iter()
            .zip(&prepared.telescope.binders)
            .find(|(source, _)| source.parameter_symbol == parameter.symbol)
            .map(|(_, binder)| binder.binder)
    }

    fn operand_kind(kind: &TypeParameterKind) -> CallingOperandKind {
        match kind {
            TypeParameterKind::Type => CallingOperandKind::Type,
            TypeParameterKind::Const { .. } => CallingOperandKind::Const,
            TypeParameterKind::Value { .. } => CallingOperandKind::Value,
            TypeParameterKind::Proof { .. } => CallingOperandKind::Proof,
            TypeParameterKind::Machine { .. } => CallingOperandKind::Machine,
            TypeParameterKind::Implementation => CallingOperandKind::Implementation,
            TypeParameterKind::Proposition { .. } => CallingOperandKind::Proposition,
        }
    }

    fn insert(
        typed: &TypedTrees,
        rows: &mut Vec<PreparedBoundaryAbiSignature>,
        row_index: &mut Vec<(CallingSignatureId, usize)>,
        declaration: &BoundarySignatureDeclaration,
        declaring_application: String,
        operands: Vec<CallingStaticOperand>,
        projection: Result<PreparedAbiStorage, String>,
    ) -> CallingSignatureId {
        let id = CallingSignatureId::for_application(
            &declaration.requirement_identity,
            &declaring_application,
            operands
                .iter()
                .map(|operand| (operand.ordinal, operand.kind, operand.identity.as_str())),
        );
        let formals = typed
            .trait_machine_signature(declaration.symbol)
            .map(|(_, signature)| {
                typed
                    .state_signature_type_parameters(signature)
                    .iter()
                    .enumerate()
                    .map(|(ordinal, parameter)| CallingGenericFormal {
                        ordinal: ordinal as u32,
                        kind: operand_kind(&parameter.kind),
                        callback: callback_binder(declaration, parameter),
                    })
                    .collect()
            })
            .unwrap_or_default();
        let projection = PreparedAbiSource {
            source: declaration.symbol,
            formals,
            default_eligible: declaration.default_eligible,
            physical_owner: physical_owner(typed, declaration),
            telescope: declaration
                .projection
                .as_ref()
                .map(|prepared| prepared.telescope.clone())
                .map_err(Clone::clone),
            storage: projection,
        };
        let start = row_index.partition_point(|(entry_id, _)| *entry_id < id);
        let existing_row = row_index[start..]
            .iter()
            .take_while(|(entry_id, _)| *entry_id == id)
            .find_map(|(_, row_pos)| {
                let row = &rows[*row_pos];
                (row.requirement_identity == declaration.requirement_identity
                    && row.declaring_application == declaring_application
                    && row.operands == operands)
                    .then_some(*row_pos)
            });
        if let Some(row_pos) = existing_row {
            let row = &mut rows[row_pos];
            // Independent application walks can reach the same declaration
            // and storage operands. Distinct sources or projections must
            // still agree when the ABI is materialized in a module.
            if !row.projections.contains(&projection) {
                row.projections.push(projection);
            }
            return id;
        }
        let row_pos = rows.len();
        rows.push(PreparedBoundaryAbiSignature {
            id,
            requirement_identity: declaration.requirement_identity.clone(),
            declaring_application,
            operands,
            projections: vec![projection],
        });
        row_index.insert(start, (id, row_pos));
        id
    }

    fn physical_owner(
        typed: &TypedTrees,
        declaration: &BoundarySignatureDeclaration,
    ) -> Result<semantic_vocabulary::CallingDeclarationOwner, String> {
        use semantic_vocabulary::CallingDeclarationOwner;
        if let Some((owner, _)) = typed.trait_machine_signature(declaration.symbol) {
            return if owner.is_boundary {
                Ok(CallingDeclarationOwner::BoundaryTrait)
            } else {
                Err(format!(
                    "selected boundary entry requirement owner `{}` is not an exact boundary trait",
                    typed.trait_declaration_path(owner)
                ))
            };
        }
        if typed
            .machine_by_symbol(declaration.symbol)
            .is_some_and(|machine| {
                machine.supply_mode == source_declarations::MachineSupplyMode::TopLevelRequirement
            })
        {
            return Ok(CallingDeclarationOwner::TopLevelRequirement);
        }
        Err("declaration ABI has no exact physical calling owner".into())
    }
}
pub mod calling_applications {
    use super::BoundarySignatureDeclaration;
    use crate::source_state::TypedTrees;
    use crate::source_state::boundary_values::BoundaryTypeBinding;
    use crate::source_state::trait_definition::{
        AppliedTraitScope, TraitApplicationArguments, TraitApplicationEnvironment,
    };
    use crate::source_state::types::TypeReferenceHandle;
    use arena::{Arena, Handle, HandleSpan};
    use diagnostics::{Diagnostic, TypingRefusalKind};
    use symbols::SymbolHandle;

    pub struct PreparedCallingRequest {
        pub boundary: SymbolHandle,
        /// The exact ordinary parent relationship this owner consumes.
        pub relationship: SymbolHandle,
        pub name: String,
        pub span: source_text::SourceSpan,
        instances: Result<HandleSpan<PreparedCallingInstance>, Vec<Diagnostic>>,
    }

    impl Default for PreparedCallingRequest {
        fn default() -> Self {
            Self {
                boundary: SymbolHandle::invalid(),
                relationship: SymbolHandle::invalid(),
                name: String::new(),
                span: source_text::SourceSpan::default(),
                instances: Ok(HandleSpan::default()),
            }
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct PreparedCallingPolicy {
        pub supply: crate::source_state::trait_definition::Supply,
        pub capture: Option<arena::Handle<crate::source_state::CapturedMachineApplication>>,
    }

    impl PreparedCallingPolicy {
        pub fn realization<'a>(
            &self,
            typed: &'a TypedTrees,
        ) -> Result<&'a crate::source_state::machine::Machine, &'static str> {
            let Some(capture) = self.capture else {
                return self.supply.realization(typed, self.supply.slot);
            };
            let group = typed.captured_machine_applications.get(capture);
            let scope = group
                .conformance_application
                .trait_scope
                .scope(typed)
                .ok_or("calling policy capture has no complete trait scope")?;
            let (_, row, _) = typed
                .named_conformance_member_at(self.supply.provider, self.supply.slot, Some(scope))?
                .ok_or("calling policy capture does not supply the plan requirement")?;
            let Some(instance) = group
                .declaration(row.realization_machine)
                .map_err(|_| "calling policy capture has competing member bodies")?
            else {
                return Err("calling policy capture is missing its prepared plan body");
            };
            typed
                .machine_by_symbol(instance.instance)
                .ok_or("calling policy capture lost its prepared plan machine")
        }
    }

    pub struct PreparedCallingInstance {
        pub argument_owner: SymbolHandle,
        pub policy: Result<PreparedCallingPolicy, String>,
        arguments: HandleSpan<TypeReferenceHandle>,
        signatures: HandleSpan<PreparedAppliedBoundarySignature>,
    }

    impl Default for PreparedCallingInstance {
        fn default() -> Self {
            Self {
                argument_owner: SymbolHandle::invalid(),
                policy: Err("calling application is absent".into()),
                arguments: HandleSpan::default(),
                signatures: HandleSpan::default(),
            }
        }
    }

    #[derive(Default)]
    pub struct PreparedAppliedBoundarySignature {
        declaration: Handle<BoundarySignatureDeclaration>,
        bindings: HandleSpan<BoundaryTypeBinding>,
        pub declaring_scope: Option<TraitApplicationEnvironment>,
        pub abi_signatures: Vec<semantic_vocabulary::CallingSignatureId>,
        pub abi_refusal: Option<String>,
    }

    #[derive(Default)]
    pub struct PreparedCallingApplications {
        requests: Arena<PreparedCallingRequest>,
        instances: Arena<PreparedCallingInstance>,
        signatures: Arena<PreparedAppliedBoundarySignature>,
        arguments: Arena<TypeReferenceHandle>,
        bindings: Arena<BoundaryTypeBinding>,
    }

    impl PreparedCallingApplications {
        pub(crate) fn prepare(
            typed: &TypedTrees,
            declarations: &Arena<BoundarySignatureDeclaration>,
            applied_roots: &[crate::source_state::trait_definition::AppliedTraitScope<'_>],
        ) -> Self {
            let vocabularies =
                crate::source_state::calling_vocabulary::standard_calling_vocabularies(typed);
            let mut prepared = Self::default();
            if vocabularies.is_empty() {
                return prepared;
            }
            let mut declaration_index = Vec::with_capacity(declarations.len());
            for (handle, declaration) in declarations.iter() {
                declaration_index.push((super::symbol_sort_key(declaration.symbol), handle));
            }
            if declaration_index.len() > 1 {
                declaration_index.sort_unstable_by_key(|(key, _)| *key);
            }
            let find_declaration = |symbol: SymbolHandle, requirement_identity: &str| {
                let key = super::symbol_sort_key(symbol);
                let start = declaration_index.partition_point(|(entry, _)| *entry < key);
                declaration_index[start..]
                    .iter()
                    .take_while(|(entry, _)| *entry == key)
                    .find(|(_, handle)| {
                        declarations.get(*handle).requirement_identity == requirement_identity
                    })
                    .map(|(_, handle)| *handle)
                    .unwrap_or_default()
            };
            let mut signatures_buf = Vec::new();
            for boundary in typed
                .traits()
                .iter()
                .filter(|definition| definition.is_boundary)
            {
                let mut first_relationship = None;
                let mut relationship_count = 0usize;
                for requirement in typed.trait_requirements(boundary) {
                    if vocabularies
                        .iter()
                        .any(|(calling, _)| requirement.symbol == calling.symbol)
                    {
                        if first_relationship.is_none() {
                            first_relationship = Some(requirement);
                        }
                        relationship_count += 1;
                    }
                }
                let Some(relationship) = first_relationship else {
                    continue;
                };
                let span = relationship.source_span;
                let instances = (|| {
                    if relationship_count != 1 {
                        return Err(vec![
                            Diagnostic::error(format!(
                                "boundary trait `{}` selects {} Calling<Policy> policies; exactly one concrete policy may define a boundary contract",
                                boundary.name, relationship_count,
                            ))
                            .with_refusal_kind(TypingRefusalKind::BoundaryCallingPolicyInvalid)
                            .with_source_span(span),
                        ]);
                    }
                    let arguments = typed
                        .type_reference_table
                        .type_reference_handles(relationship.arguments);
                    if arguments.len() != 1 {
                        return Err(vec![
                            Diagnostic::error(format!(
                                "boundary trait `{}` has a Calling relationship with {} policy arguments; expected one",
                                boundary.name,
                                arguments.len(),
                            ))
                            .with_refusal_kind(TypingRefusalKind::BoundaryCallingPolicyInvalid)
                            .with_source_span(span),
                        ]);
                    }
                    let Some((calling, policy)) = vocabularies
                        .iter()
                        .find(|(calling, _)| calling.symbol == relationship.symbol)
                        .copied()
                    else {
                        return Err(vec![
                            Diagnostic::error("calling relationship lost its exact vocabulary")
                                .with_refusal_kind(TypingRefusalKind::BoundaryCallingPolicyInvalid)
                                .with_source_span(span),
                        ]);
                    };
                    let instances = boundary_policy_instances(typed, boundary, applied_roots)
                        .map_err(|reason| {
                            vec![
                                Diagnostic::error(format!(
                                    "boundary trait `{}` cannot evaluate Calling<Policy>: {reason}",
                                    boundary.name
                                ))
                                .with_refusal_kind(TypingRefusalKind::BoundaryCallingPolicyInvalid)
                                .with_source_span(span),
                            ]
                        })?;
                    let mut retained = Vec::with_capacity(instances.len());
                    for instance in instances {
                        let policy = prepared_policy_machine(
                            typed,
                            boundary,
                            &instance.arguments,
                            instance.argument_owner,
                            calling,
                            policy,
                        );
                        signatures_buf.clear();
                        collect_boundary_signatures(
                            typed,
                            boundary,
                            &instance.arguments,
                            instance.argument_owner,
                            &mut signatures_buf,
                        )
                        .map_err(|reason| {
                            vec![
                                Diagnostic::error(reason)
                                    .with_refusal_kind(
                                        TypingRefusalKind::BoundaryCallingPolicyInvalid,
                                    )
                                    .with_source_span(span),
                            ]
                        })?;
                        let signatures =
                            prepared
                                .signatures
                                .insert_many(signatures_buf.drain(..).map(|signature| {
                                    let declaration = find_declaration(
                                        signature.signature.symbol,
                                        &signature.requirement_identity,
                                    );
                                    let bindings =
                                        prepared.bindings.insert_many(signature.bindings);
                                    PreparedAppliedBoundarySignature {
                                        declaration,
                                        bindings,
                                        declaring_scope: Some(signature.scope),
                                        abi_signatures: Vec::new(),
                                        abi_refusal: None,
                                    }
                                }));
                        let arguments = prepared.arguments.insert_many(instance.arguments);
                        retained.push(PreparedCallingInstance {
                            argument_owner: instance.argument_owner,
                            policy,
                            arguments,
                            signatures,
                        });
                    }
                    Ok(prepared.instances.insert_many(retained))
                })();
                prepared.requests.insert(PreparedCallingRequest {
                    boundary: boundary.symbol,
                    relationship: relationship.symbol,
                    name: boundary.name.as_str().to_owned(),
                    span,
                    instances,
                });
            }
            prepared
        }

        pub fn requests(&self) -> impl Iterator<Item = &PreparedCallingRequest> {
            self.requests.iter().map(|(_, request)| request)
        }

        pub fn instances(
            &self,
            request: &PreparedCallingRequest,
        ) -> Result<&[PreparedCallingInstance], Vec<Diagnostic>> {
            let instances = request.instances.as_ref().map_err(Clone::clone)?;
            Ok(self.instances.span_or_empty(*instances))
        }

        pub fn arguments(&self, instance: &PreparedCallingInstance) -> &[TypeReferenceHandle] {
            self.arguments.span_or_empty(instance.arguments)
        }

        pub fn signatures(
            &self,
            instance: &PreparedCallingInstance,
        ) -> &[PreparedAppliedBoundarySignature] {
            self.signatures.span_or_empty(instance.signatures)
        }

        pub fn bindings(
            &self,
            signature: &PreparedAppliedBoundarySignature,
        ) -> &[BoundaryTypeBinding] {
            self.bindings.span_or_empty(signature.bindings)
        }

        pub(crate) fn declaration(
            &self,
            signature: &PreparedAppliedBoundarySignature,
        ) -> Handle<BoundarySignatureDeclaration> {
            signature.declaration
        }

        pub(crate) fn applications(
            &self,
        ) -> impl Iterator<
            Item = (
                Handle<PreparedAppliedBoundarySignature>,
                &PreparedAppliedBoundarySignature,
            ),
        > {
            self.signatures.iter()
        }

        pub(crate) fn set_abi_signatures(
            &mut self,
            application: Handle<PreparedAppliedBoundarySignature>,
            ids: Result<Vec<semantic_vocabulary::CallingSignatureId>, String>,
        ) {
            let application = self.signatures.get_mut(application);
            match ids {
                Ok(ids) => application.abi_signatures = ids,
                Err(reason) => application.abi_refusal = Some(reason),
            }
        }
    }

    struct BoundarySignatureInstance<'input> {
        signature: &'input crate::source_state::signature::StateSignature,
        requirement_identity: String,
        bindings: Vec<BoundaryTypeBinding>,
        scope: TraitApplicationEnvironment,
    }

    struct BoundaryPolicyInstance {
        pub arguments: Vec<TypeReferenceHandle>,
        pub argument_owner: symbols::SymbolHandle,
    }

    fn boundary_policy_instances(
        typed: &TypedTrees,
        boundary: &crate::source_state::trait_definition::TraitDefinition,
        applied_roots: &[crate::source_state::trait_definition::AppliedTraitScope<'_>],
    ) -> Result<Vec<BoundaryPolicyInstance>, String> {
        let parameters = typed.trait_type_parameters(boundary);
        if parameters.is_empty() {
            return Ok(vec![BoundaryPolicyInstance {
                arguments: Vec::new(),
                argument_owner: boundary.symbol,
            }]);
        }

        let portable = |scope: &crate::source_state::trait_definition::AppliedTraitScope<'_>| {
            scope
                .portable_application_identity(typed)
                .filter(|&identity| typed.type_identities.text(identity).is_some())
        };
        let mut instances = Vec::new();
        let mut covered = super::OpenKeySet::default();
        for conformance in typed
            .conformances()
            .iter()
            .filter(|conformance| conformance.trait_symbol == boundary.symbol)
        {
            let arguments = typed
                .type_reference_table
                .type_reference_handles(conformance.arguments);
            if arguments.len() != parameters.len() {
                return Err(format!(
                    "conformance `{} satisfies {}` supplies {} argument(s), expected {}",
                    typed.symbols.display_path(conformance.symbol, "::"),
                    conformance.trait_name,
                    arguments.len(),
                    parameters.len()
                ));
            }
            if let Some(identity) =
                crate::source_state::trait_definition::AppliedTraitScope::from_conformance(
                    typed,
                    conformance,
                )
                .and_then(|scope| scope.declaring_scope(typed, boundary.symbol))
                .and_then(|scope| portable(&scope))
                && !covered.insert(identity)
            {
                continue;
            }
            instances.push(BoundaryPolicyInstance {
                arguments: arguments.to_vec(),
                argument_owner: conformance.symbol,
            });
        }

        // A closed application the program names directly, as in
        // `Owner<Arguments>::member(...)`, may be supplied by a native
        // Build binding instead of a named implementation. It is then an
        // application of this boundary that no conformance covers, and
        // its declared policy must be evaluated for it all the same, so
        // each such application is an instance too. An application some
        // conformance already covers keeps that conformance's instance.
        // These are the applied roots the service catalog also reads, so
        // an application has an instance exactly when it has a surface.
        for root in applied_roots {
            root.visit(typed, &mut |scope| {
                // Only a use that applies the boundary by itself: its one
                // frame of substitutions is then the boundary's arguments.
                if scope.declaration.symbol != boundary.symbol
                    || scope.substitution_scope_starts != [0]
                    || scope.substitutions.len() != parameters.len()
                {
                    return;
                }
                let Some(identity) = portable(scope) else {
                    return;
                };
                if !covered.insert(identity) {
                    return;
                }
                instances.push(BoundaryPolicyInstance {
                    arguments: scope
                        .substitutions
                        .iter()
                        .map(|(_, argument)| *argument)
                        .collect(),
                    argument_owner: scope.argument_owner,
                });
            });
        }

        Ok(instances)
    }

    fn prepared_policy_machine(
        typed: &TypedTrees,
        boundary: &crate::source_state::trait_definition::TraitDefinition,
        boundary_arguments: &[TypeReferenceHandle],
        argument_owner: symbols::SymbolHandle,
        calling_trait: &crate::source_state::trait_definition::TraitDefinition,
        calling_policy: &crate::source_state::trait_definition::TraitDefinition,
    ) -> Result<PreparedCallingPolicy, String> {
        use crate::source_state::trait_definition::{AppliedTraitScope, TraitApplicationArguments};
        let boundary_scope = AppliedTraitScope::new(
            typed,
            boundary,
            TraitApplicationArguments {
                lexical_owner: argument_owner,
                enclosing_data_applications: &[],
                arguments: boundary_arguments,
                lifetimes: &[],
            },
        )
        .ok_or("calling policy has no complete boundary application")?;
        let calling_scope = boundary_scope
            .declaring_scope(typed, calling_trait.symbol)
            .ok_or("calling policy has no unique exact Calling application")?;
        // The authored trait application already fixes its implementation
        // operand by declaration identity. This is nomination, not a legacy
        // checked-application receipt; invocation checks the actual policy
        // with its concrete input before any calling promise is published.
        let Some([parameter]) = typed.trait_type_parameters(calling_trait).as_array() else {
            return Err("Calling must declare one exact implementation parameter".into());
        };
        let selected = calling_scope
            .named_implementation_argument(typed, parameter.symbol)
            .map_err(str::to_owned)?;
        let conformance = selected.conformance;
        let trait_definition = typed
            .trait_definition_by_symbol(conformance.trait_symbol)
            .ok_or_else(|| {
                format!(
                    "conformance `{}` names unresolved trait `{}`",
                    conformance
                        .alias
                        .as_ref()
                        .map_or("<unnamed-conformance>", |name| name.as_str()),
                    conformance.trait_name
                )
            })?;
        if trait_definition.symbol != calling_policy.symbol || !conformance.arguments.is_empty() {
            return Err(
                "calling policy must explicitly select a complete CallingPolicy implementation"
                    .to_owned(),
            );
        }
        let requirements = typed.trait_machine_signatures(calling_policy);
        let Some([requirement]) = requirements.as_array() else {
            return Err(
                "CallingPolicy must declare exactly one canonical plan requirement".to_owned(),
            );
        };
        if requirement.name.as_str() != "plan" {
            return Err("CallingPolicy has no canonical plan requirement".to_owned());
        }
        let mut matching_rows = conformance.rows.iter().filter(|row| {
            row.declaring_trait == calling_policy.symbol && row.requirement == requirement.symbol
        });
        let (Some(row), None) = (matching_rows.next(), matching_rows.next()) else {
            return Err(
                "calling policy implementation must retain exactly one CallingPolicy::plan row"
                    .to_owned(),
            );
        };
        let declared_machine = typed
            .machine(row.realization_machine)
            .ok_or_else(|| "calling policy row has no exact realization machine".to_owned())?;
        if typed
            .machine_states(declared_machine)
            .first()
            .is_none_or(|state| state.symbol != row.realization_state)
        {
            return Err(
                "calling policy row must select its realization machine's entry state".to_owned(),
            );
        }
        let machine = if let Some(capture) = selected.capture {
            let group = typed.captured_machine_applications.get(capture);
            let instance = group
                .declaration(row.realization_machine)
                .map_err(|_| "calling policy capture has competing member bodies".to_owned())?
                .ok_or_else(|| {
                    "calling policy capture is missing its prepared plan body".to_owned()
                })?;
            typed
                .machine(instance.instance)
                .ok_or_else(|| "calling policy capture lost its prepared plan machine".to_owned())?
        } else {
            declared_machine
        };
        if !typed.machine_type_parameters(machine).is_empty()
            || !machine.conformance_bounds.is_empty()
        {
            return Err("generic calling-policy realization requires an explicitly specialized machine before policy evaluation".to_owned());
        }
        Ok(PreparedCallingPolicy {
            supply: crate::source_state::trait_definition::Supply {
                slot: requirement.symbol,
                provider: conformance.symbol,
            },
            capture: selected.capture,
        })
    }

    fn collect_boundary_signatures<'a>(
        typed: &'a TypedTrees,
        definition: &'a crate::source_state::trait_definition::TraitDefinition,
        arguments: &[TypeReferenceHandle],
        argument_owner: SymbolHandle,
        signatures: &mut Vec<BoundarySignatureInstance<'a>>,
    ) -> Result<(), String> {
        let root = AppliedTraitScope::new(
            typed,
            definition,
            TraitApplicationArguments {
                lexical_owner: argument_owner,
                enclosing_data_applications: &[],
                arguments,
                lifetimes: &[],
            },
        )
        .ok_or("calling census lost its complete boundary application")?;
        let mut seen = super::OpenKeySet::default();
        let mut refusal = None;
        root.visit_parents_first(typed, &mut |scope| {
            if !scope.declaration.is_boundary || refusal.is_some() {
                return;
            }
            let Some(application) = scope.portable_application_identity(typed) else {
                refusal = Some(
                    "calling census cannot retain its complete declaring application".to_owned(),
                );
                return;
            };
            for signature in typed.trait_machine_signatures(scope.declaration) {
                let key = (super::symbol_sort_key(signature.symbol), application);
                if !seen.insert(key) {
                    continue;
                }
                let bindings = scope
                    .substitutions
                    .iter()
                    .map(|(parameter, actual)| BoundaryTypeBinding {
                        parameter_symbol: *parameter,
                        actual: *actual,
                    })
                    .collect();
                signatures.push(BoundarySignatureInstance {
                    signature,
                    requirement_identity: typed
                        .trait_requirement_callable_identity_text(scope.declaration, signature),
                    bindings,
                    scope: scope.environment(),
                });
            }
        });
        refusal.map_or(Ok(()), Err)
    }
}
pub use abi_signatures::{
    CallingStaticOperand, PreparedAbiSource, PreparedAbiStorage, PreparedBoundaryAbiSignature,
};

pub struct BoundaryCallbackSource {
    pub parameter_symbol: SymbolHandle,
    pub requirement_trait: SymbolHandle,
    pub requirement_machine: SymbolHandle,
}

pub struct PreparedBoundarySignature {
    pub telescope: BoundaryTelescope,
    pub callback_sources: Vec<BoundaryCallbackSource>,
    pub parameter_types: Vec<TypeReferenceHandle>,
    pub return_type: TypeReferenceHandle,
}

pub struct BoundarySignatureDeclaration {
    pub default_eligible: bool,
    pub symbol: SymbolHandle,
    pub package: Option<PackageKeyIdentity>,
    pub path: String,
    pub method: String,
    pub requirement_identity: String,
    pub projection: Result<PreparedBoundarySignature, String>,
}

impl Default for BoundarySignatureDeclaration {
    fn default() -> Self {
        Self {
            default_eligible: false,
            symbol: SymbolHandle::invalid(),
            package: None,
            path: String::new(),
            method: String::new(),
            requirement_identity: String::new(),
            projection: Err("boundary signature census has an absent declaration".into()),
        }
    }
}

pub struct PreparedBoundarySignatures {
    declarations: Arena<BoundarySignatureDeclaration>,
    calling: calling_applications::PreparedCallingApplications,
    abi_signatures: Vec<PreparedBoundaryAbiSignature>,
    boundary_abis: Vec<(
        SymbolHandle,
        Result<semantic_vocabulary::CallingSignatureId, String>,
    )>,
}

impl PreparedBoundarySignatures {
    pub fn empty() -> Self {
        Self {
            declarations: Arena::new(),
            calling: calling_applications::PreparedCallingApplications::default(),
            abi_signatures: Vec::new(),
            boundary_abis: Vec::new(),
        }
    }

    pub fn prepare_parallel(typed: &TypedTrees) -> Self {
        let boundary_reaching = typed.boundary_reaching_traits();
        let applied_roots = typed.applied_boundary_trait_roots(&boundary_reaching);
        Self::prepare_with_roots_mode(typed, &applied_roots, worker_budget::current_workers() > 1)
    }

    pub fn prepare_sequential(typed: &TypedTrees) -> Self {
        Self::prepare(typed)
    }

    pub(crate) fn prepare(typed: &TypedTrees) -> Self {
        let boundary_reaching = typed.boundary_reaching_traits();
        let applied_roots = typed.applied_boundary_trait_roots(&boundary_reaching);
        Self::prepare_with_roots_mode(typed, &applied_roots, false)
    }

    /// Prepare declaration ABI signatures scoped to the boundary sources named
    /// by a module with no `declaration_metadata` entries, without scanning
    /// unrelated boundary traits or whole-program application occurrences.
    pub fn prepare_for_boundaries<'a>(
        typed: &'a TypedTrees,
        boundary_sources: &[SymbolHandle],
    ) -> Self {
        if boundary_sources.is_empty() {
            return Self::empty();
        }
        let mut wanted_trait_names: Vec<&'a str> = Vec::new();
        let mut want_top_level_requirements = false;
        let mut inherited_machines: Vec<SymbolHandle> = Vec::new();
        let mut push_trait_name = |name: &'a str| {
            if !wanted_trait_names.contains(&name) {
                wanted_trait_names.push(name);
            }
        };
        let mut record_declaration_source = |symbol: SymbolHandle| {
            if let Some((owner, _)) = typed.trait_machine_signature(symbol) {
                if owner.is_boundary {
                    push_trait_name(owner.name.as_str());
                }
            } else if let Some(closed) = typed.closed_requirement_application(symbol) {
                if let Some((owner, _)) = typed.trait_machine_signature(closed.template)
                    && owner.is_boundary
                {
                    push_trait_name(owner.name.as_str());
                }
            } else if let Some(machine) = typed.machine_by_symbol(symbol)
                && machine.supply_mode
                    == source_declarations::MachineSupplyMode::TopLevelRequirement
            {
                want_top_level_requirements = true;
            }
        };
        for &symbol in boundary_sources {
            record_declaration_source(symbol);
            if let Some(machine) = typed.machine_by_symbol(symbol)
                && !machine.body_is_present
                && matches!(
                    machine.supply_mode,
                    source_declarations::MachineSupplyMode::ExternalRealization { .. }
                        | source_declarations::MachineSupplyMode::Boundary
                )
            {
                if !inherited_machines.contains(&symbol) {
                    inherited_machines.push(symbol);
                }
                for conformance in typed.machine_trait_conformances(machine) {
                    if let Some(declaration) =
                        crate::source_state::machine::resolve_satisfied_declaration(
                            typed,
                            machine,
                            conformance,
                        )
                    {
                        record_declaration_source(declaration.symbol());
                    }
                }
            }
        }
        let boundary_traits: Vec<_> = typed
            .traits()
            .iter()
            .filter(|definition| {
                definition.is_boundary && wanted_trait_names.contains(&definition.name.as_str())
            })
            .collect();
        let mut matched_trait_symbols = crate::storage::HandleSet::new();
        for definition in &boundary_traits {
            matched_trait_symbols.insert(definition.symbol);
        }
        // Any applied callable signature retained for a matched boundary trait
        // already carries its exact trait scope, so we visit those scopes
        // directly without scanning the whole program for application roots.
        let applied_scopes: Vec<_> = if matched_trait_symbols.is_empty() {
            Vec::new()
        } else {
            typed
                .applied_callable_signatures
                .iter()
                .filter_map(|(_, row)| {
                    row.trait_scope_for_declaration(&matched_trait_symbols)
                        .and_then(|scope| scope.scope(typed))
                })
                .collect()
        };
        let product =
            ProviderPlanningContext::new(typed, source_provenance::DependencyScope::Product);
        let mut declarations = Arena::new();
        for definition in boundary_traits {
            for declaration in build_boundary_trait_declarations(typed, product, definition) {
                declarations.insert(declaration);
            }
        }
        if want_top_level_requirements {
            insert_top_level_requirement_declarations(typed, product, &mut declarations);
        }
        let mut prepared = Self {
            declarations,
            calling: calling_applications::PreparedCallingApplications::default(),
            abi_signatures: Vec::new(),
            boundary_abis: Vec::new(),
        };
        abi_signatures::prepare_scoped(
            &mut prepared,
            typed,
            &applied_scopes,
            false,
            Some(&inherited_machines),
        );
        prepared
    }

    pub(crate) fn prepare_with_roots_mode(
        typed: &TypedTrees,
        applied_roots: &[crate::source_state::trait_definition::AppliedTraitScope<'_>],
        parallel: bool,
    ) -> Self {
        let product =
            ProviderPlanningContext::new(typed, source_provenance::DependencyScope::Product);
        let mut declarations = Arena::new();
        let boundary_traits: Vec<_> = typed
            .traits()
            .iter()
            .filter(|definition| definition.is_boundary)
            .collect();
        if parallel && boundary_traits.len() >= 4 {
            use worker_budget::prelude::*;
            let batches: Vec<_> = boundary_traits
                .par_iter()
                .map(|definition| build_boundary_trait_declarations(typed, product, definition))
                .collect();
            for batch in batches {
                for declaration in batch {
                    declarations.insert(declaration);
                }
            }
        } else {
            for definition in boundary_traits {
                for declaration in build_boundary_trait_declarations(typed, product, definition) {
                    declarations.insert(declaration);
                }
            }
        }
        insert_top_level_requirement_declarations(typed, product, &mut declarations);
        let calling = calling_applications::PreparedCallingApplications::prepare(
            typed,
            &declarations,
            applied_roots,
        );
        let mut prepared = Self {
            declarations,
            calling,
            abi_signatures: Vec::new(),
            boundary_abis: Vec::new(),
        };
        abi_signatures::prepare(&mut prepared, typed, applied_roots);
        prepared
    }

    pub fn declarations(&self) -> impl Iterator<Item = &BoundarySignatureDeclaration> {
        self.declarations.iter().map(|(_, declaration)| declaration)
    }

    pub fn calling(&self) -> &calling_applications::PreparedCallingApplications {
        &self.calling
    }

    pub fn abi_signatures(&self) -> &[PreparedBoundaryAbiSignature] {
        &self.abi_signatures
    }

    pub fn abi_for_boundary(
        &self,
        source: SymbolHandle,
    ) -> Option<&Result<semantic_vocabulary::CallingSignatureId, String>> {
        let key = symbol_sort_key(source);
        let index = self
            .boundary_abis
            .partition_point(|(owner, _)| symbol_sort_key(*owner) < key);
        self.boundary_abis
            .get(index)
            .filter(|(owner, _)| *owner == source)
            .map(|(_, application)| application)
    }

    pub fn applied_declaration(
        &self,
        signature: &calling_applications::PreparedAppliedBoundarySignature,
    ) -> Option<&BoundarySignatureDeclaration> {
        let declaration = self.calling.declaration(signature);
        declaration
            .is_valid()
            .then(|| self.declarations.get(declaration))
    }
}

fn build_boundary_trait_declarations(
    typed: &TypedTrees,
    product: ProviderPlanningContext<'_>,
    definition: &crate::source_state::trait_definition::TraitDefinition,
) -> Vec<BoundarySignatureDeclaration> {
    let default_eligible = product.contains(definition.symbol);
    let package = typed.symbols.symbol_package_identity(definition.symbol);
    let path = typed.trait_declaration_path(definition);
    typed
        .trait_machine_signatures(definition)
        .iter()
        .map(|signature| {
            let requirement_identity =
                typed.trait_requirement_callable_identity_text(definition, signature);
            let projection = prepare_trait_signature(typed, signature, &requirement_identity);
            BoundarySignatureDeclaration {
                default_eligible,
                symbol: signature.symbol,
                package,
                path: path.clone(),
                method: signature.name.as_str().to_owned(),
                requirement_identity,
                projection,
            }
        })
        .collect()
}

fn insert_top_level_requirement_declarations(
    typed: &TypedTrees,
    product: ProviderPlanningContext<'_>,
    declarations: &mut Arena<BoundarySignatureDeclaration>,
) {
    for machine in typed.machines().iter().filter(|machine| {
        machine.supply_mode == source_declarations::MachineSupplyMode::TopLevelRequirement
    }) {
        let Some([entry]) = typed.machine_states(machine).as_array() else {
            continue;
        };
        let requirement_identity = typed
            .machine_callable_identity_text(machine)
            .unwrap_or_default();
        let projection = prepare_top_level_signature(typed, machine, entry, &requirement_identity);
        declarations.insert(BoundarySignatureDeclaration {
            default_eligible: product.contains(machine.symbol),
            symbol: machine.symbol,
            package: typed.symbols.symbol_package_identity(machine.symbol),
            path: typed.symbols.display_path(machine.symbol, "::"),
            method: entry.name.as_str().to_owned(),
            requirement_identity,
            projection,
        });
    }
}

fn prepare_top_level_signature(
    typed: &TypedTrees,
    machine: &crate::source_state::machine::Machine,
    entry: &crate::source_state::state::State,
    owner: &str,
) -> Result<PreparedBoundarySignature, String> {
    if machine.body_is_present
        || !machine.lifetime_parameters.is_empty()
        || !typed.machine_type_parameters(machine).is_empty()
    {
        return Err("compatibility calling plans require one nongeneric bodyless top-level boundary requirement".into());
    }
    let state_parameters = typed.state_parameters(entry);
    if state_parameters.len() > BOUNDARY_NATIVE_PARAMETER_CAPACITY {
        return Err(format!(
            "top-level boundary requirement has {} native parameters; calling policies currently support at most {BOUNDARY_NATIVE_PARAMETER_CAPACITY}",
            state_parameters.len()
        ));
    }
    let mut parameters = Vec::with_capacity(state_parameters.len());
    let mut parameter_types = Vec::with_capacity(state_parameters.len());
    for (ordinal, parameter) in state_parameters.iter().enumerate() {
        parameters.push(BoundaryRuntimeFormal {
            identity: nominal_callback_native_parameter_id(owner, parameter.name.as_str()),
            native_ordinal: u32::try_from(ordinal)
                .map_err(|_| "top-level boundary requirement has too many runtime parameters")?,
        });
        parameter_types.push(parameter.type_reference);
    }
    Ok(PreparedBoundarySignature {
        telescope: BoundaryTelescope {
            parameters,
            ..Default::default()
        },
        callback_sources: Vec::new(),
        parameter_types,
        return_type: entry.return_type,
    })
}

fn prepare_trait_signature(
    typed: &TypedTrees,
    signature: &crate::source_state::signature::StateSignature,
    owner: &str,
) -> Result<PreparedBoundarySignature, String> {
    let mut binders = Vec::new();
    let mut callback_sources = Vec::new();
    let mut static_machine_ordinal = 0u32;
    let invocations =
        crate::source_state::invocations::declared_signature_invocations(typed, signature)?;
    let type_parameters = typed.state_signature_type_parameters(signature);
    for parameter in type_parameters {
        let crate::source_state::data::TypeParameterKind::Machine { contract } = &parameter.kind
        else {
            continue;
        };
        let ordinal = static_machine_ordinal;
        static_machine_ordinal = static_machine_ordinal
            .checked_add(1)
            .ok_or_else(|| "boundary signature has too many static machine binders".to_owned())?;
        let crate::source_state::data::MachineParameterContract::Nominal {
            trait_definition,
            requirement,
            ..
        } = contract
        else {
            continue;
        };
        let owner_trait = typed
            .trait_definition_by_symbol(*trait_definition)
            .ok_or_else(|| "nominal callback binder lost its declaring trait".to_owned())?;
        let requirement_row = typed
            .trait_machine_signature_by_symbol(owner_trait, *requirement)
            .ok_or_else(|| "nominal callback binder lost its exact requirement".to_owned())?;
        let requirement_identity =
            typed.trait_requirement_callable_identity_text(owner_trait, requirement_row);
        binders.push(BoundaryCallbackBinderDeclaration {
            binder: nominal_callback_binder_id(owner, ordinal, parameter.name.as_str()),
            requirement: callback_requirement_id(&requirement_identity),
            static_machine_ordinal: ordinal,
            requirement_identity,
            invokes_synchronously: invocations
                .contains(&InvocationTarget::Service(*trait_definition)),
        });
        callback_sources.push(BoundaryCallbackSource {
            parameter_symbol: parameter.symbol,
            requirement_trait: *trait_definition,
            requirement_machine: *requirement,
        });
    }
    let runtime_parameters = typed.state_signature_parameters(signature);
    let total = runtime_parameters
        .len()
        .checked_add(signature.native_callback_parameters.len())
        .ok_or_else(|| "boundary native parameter telescope length overflow".to_owned())?;
    if total > BOUNDARY_NATIVE_PARAMETER_CAPACITY {
        return Err(format!(
            "boundary signature has {total} native parameters; calling policies currently support at most {BOUNDARY_NATIVE_PARAMETER_CAPACITY}"
        ));
    }
    let mut direct_callbacks = Vec::with_capacity(signature.native_callback_parameters.len());
    for direct in &signature.native_callback_parameters {
        let ordinal = usize::try_from(direct.native_ordinal)
            .map_err(|_| "native callback parameter ordinal exceeds usize".to_owned())?;
        if ordinal >= total {
            return Err(format!(
                "native callback parameter `{}` has telescope position {}, outside {} declared native parameters",
                direct.name, direct.native_ordinal, total
            ));
        }
        if direct_callbacks
            .iter()
            .any(|prior: &BoundaryDirectCallbackDeclaration| {
                prior.native_ordinal == direct.native_ordinal || prior.name == direct.name.as_str()
            })
            || runtime_parameters
                .iter()
                .any(|runtime| runtime.name.as_str() == direct.name.as_str())
        {
            return Err(format!(
                "native callback parameter `{}` repeats a native telescope position or declared parameter name",
                direct.name
            ));
        }
        let parameter = type_parameters
            .iter()
            .find(|parameter| parameter.name.as_str() == direct.binder.as_str())
            .ok_or_else(|| {
                format!(
                    "native callback parameter `{}` names unknown machine binder `{}`",
                    direct.name, direct.binder
                )
            })?;
        let binder = callback_sources.iter().position(|source| source.parameter_symbol == parameter.symbol)
        .and_then(|position| binders.get(position))
        .ok_or_else(|| format!("native callback parameter `{}` binder `{}` does not have one exact nominal callback requirement", direct.name, direct.binder))?;
        if direct_callbacks
            .iter()
            .any(|prior| prior.binder == binder.binder)
        {
            return Err(format!(
                "native callback binder `{}` is assigned to more than one declared native callback parameter",
                direct.binder
            ));
        }
        direct_callbacks.push(BoundaryDirectCallbackDeclaration {
            name: direct.name.as_str().to_owned(),
            identity: nominal_callback_native_parameter_id(owner, direct.name.as_str()),
            native_ordinal: direct.native_ordinal,
            binder: binder.binder,
            requirement: binder.requirement,
        });
    }
    if direct_callbacks.len() > 1 {
        direct_callbacks.sort_unstable_by_key(|parameter| parameter.native_ordinal);
    }
    let mut native_ordinal = 0u32;
    let mut direct_cursor = 0usize;
    let mut parameters = Vec::with_capacity(runtime_parameters.len());
    for parameter in runtime_parameters {
        while direct_cursor < direct_callbacks.len()
            && direct_callbacks[direct_cursor].native_ordinal == native_ordinal
        {
            direct_cursor += 1;
            native_ordinal = native_ordinal
                .checked_add(1)
                .ok_or_else(|| "boundary native parameter ordinal overflow".to_owned())?;
        }
        parameters.push(BoundaryRuntimeFormal {
            identity: nominal_callback_native_parameter_id(owner, parameter.name.as_str()),
            native_ordinal,
        });
        native_ordinal = native_ordinal
            .checked_add(1)
            .ok_or_else(|| "boundary native parameter ordinal overflow".to_owned())?;
    }
    Ok(PreparedBoundarySignature {
        telescope: BoundaryTelescope {
            parameters,
            binders,
            direct_callbacks,
        },
        callback_sources,
        parameter_types: runtime_parameters
            .iter()
            .map(|parameter| parameter.type_reference)
            .collect(),
        return_type: signature.return_type,
    })
}

trait SlotHashKey: Copy + Eq {
    fn slot_hash(self) -> u64;
}

impl SlotHashKey for crate::source_state::type_identity::TypeIdentityId {
    #[inline]
    fn slot_hash(self) -> u64 {
        let low = self.storage_index().map_or(0u64, |slot| slot as u64 + 1);
        let mixed_a = low ^ (low << 17) ^ (low >> 7);
        let mixed_b = mixed_a ^ (mixed_a >> 33);
        mixed_b ^ (mixed_b >> 16)
    }
}

impl SlotHashKey
    for (
        (u32, u32),
        crate::source_state::type_identity::TypeIdentityId,
    )
{
    #[inline]
    fn slot_hash(self) -> u64 {
        let low = self.0.0 as u64;
        let gen_part = self.0.1 as u64;
        let app = self.1.storage_index().map_or(0u64, |slot| slot as u64 + 1);
        let mixed_a = (app & 0xFFFF_FFFF)
            ^ (low << 17)
            ^ (low >> 7)
            ^ (gen_part << 29)
            ^ (gen_part >> 3)
            ^ ((app & 0xFFFF_FFFF) << 13);
        let mixed_b = mixed_a ^ (mixed_a >> 33);
        mixed_b ^ (mixed_b >> 16)
    }
}

/// Open-addressed power-of-two linear-probing set for deduplicating boundary
/// policy applications and signature instances in O(1) amortized time.
struct OpenKeySet<K> {
    slots: Vec<Option<K>>,
    count: usize,
}

impl<K> Default for OpenKeySet<K> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            count: 0,
        }
    }
}

impl<K: SlotHashKey> OpenKeySet<K> {
    fn insert(&mut self, key: K) -> bool {
        if self.slots.is_empty() {
            self.rehash(8);
        } else if (self.count + 1) * 2 > self.slots.len() {
            self.rehash(self.slots.len() * 2);
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = (key.slot_hash() as usize) & mask;
        loop {
            match self.slots[slot_index] {
                None => {
                    self.slots[slot_index] = Some(key);
                    self.count += 1;
                    return true;
                }
                Some(existing) if existing == key => return false,
                Some(_) => {
                    slot_index = (slot_index + 1) & mask;
                }
            }
        }
    }

    fn rehash(&mut self, new_slot_count: usize) {
        let mut next_slots = vec![None; new_slot_count];
        let mask = new_slot_count - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut slot_index = (entry.slot_hash() as usize) & mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = Some(entry);
        }
        self.slots = next_slots;
    }
}

#[cfg(test)]
mod open_key_set_tests {
    use super::OpenKeySet;
    use crate::source_state::type_identity::TypeIdentityTable;

    #[test]
    fn open_key_set_deduplicates_identities_and_signature_keys_across_rehashes() {
        let table = TypeIdentityTable::default();
        let ids: Vec<_> = (0..28usize)
            .map(|i| table.intern(&format!("Boundary<{i}>")))
            .collect();

        let mut covered = OpenKeySet::default();
        for &id in &ids {
            assert!(covered.insert(id));
            assert!(!covered.insert(id));
        }
        assert_eq!(covered.count, 28);
        assert!(covered.slots.len() >= 64);

        let mut sig_seen = OpenKeySet::default();
        for (i, &id) in ids.iter().enumerate() {
            let key = ((i as u32 + 1, 1u32), id);
            assert!(sig_seen.insert(key));
            assert!(!sig_seen.insert(key));
        }
        assert_eq!(sig_seen.count, 28);
        assert!(sig_seen.slots.len() >= 64);
    }

    #[test]
    fn scoped_boundary_signatures_match_full_preparation_and_fall_back_on_generic_traits() {
        use super::PreparedBoundarySignatures;
        use crate::TypedTrees;
        use crate::source_state::data::{TypeParameter, TypeParameterKind};
        use crate::source_state::name::Identifier;
        use crate::source_state::signature::StateSignature;
        use crate::source_state::trait_definition::TraitDefinition;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::default();
        let wanted_trait =
            symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static("HostBoundary"));
        let wanted_method = symbols
            .insert_children(
                wanted_trait,
                [(SymbolKind::Machine, SymbolNameRef::Static("ping"))],
            )
            .start();
        let unused_trait =
            symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static("UnusedBoundary"));
        let unused_method = symbols
            .insert_children(
                unused_trait,
                [(SymbolKind::Machine, SymbolNameRef::Static("noop"))],
            )
            .start();
        let generic_trait =
            symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static("GenericBoundary"));
        let generic_children = symbols.insert_children(
            generic_trait,
            [
                (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
                (SymbolKind::Machine, SymbolNameRef::Static("run")),
            ],
        );
        let generic_param = generic_children.handle_at(0);
        let generic_method = generic_children.handle_at(1);

        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let wanted_sigs = program
            .tables
            .trait_machine_signatures
            .insert_many([StateSignature {
                symbol: wanted_method,
                name: Identifier::generated("ping"),
                ..Default::default()
            }]);
        let unused_sigs = program
            .tables
            .trait_machine_signatures
            .insert_many([StateSignature {
                symbol: unused_method,
                name: Identifier::generated("noop"),
                ..Default::default()
            }]);
        let generic_sigs = program
            .tables
            .trait_machine_signatures
            .insert_many([StateSignature {
                symbol: generic_method,
                name: Identifier::generated("run"),
                ..Default::default()
            }]);
        let generic_params = program
            .tables
            .data_type_parameters
            .insert_many([TypeParameter {
                symbol: generic_param,
                name: Identifier::generated("T"),
                kind: TypeParameterKind::Type,
                ..Default::default()
            }]);

        program.push_trait_definition(TraitDefinition {
            symbol: wanted_trait,
            name: Identifier::generated("HostBoundary"),
            is_boundary: true,
            machines: wanted_sigs,
            ..Default::default()
        });
        program.push_trait_definition(TraitDefinition {
            symbol: unused_trait,
            name: Identifier::generated("UnusedBoundary"),
            is_boundary: true,
            machines: unused_sigs,
            ..Default::default()
        });
        program.push_trait_definition(TraitDefinition {
            symbol: generic_trait,
            name: Identifier::generated("GenericBoundary"),
            is_boundary: true,
            type_parameters: generic_params,
            machines: generic_sigs,
            ..Default::default()
        });

        let full = PreparedBoundarySignatures::prepare(&program);
        let scoped = PreparedBoundarySignatures::prepare_for_boundaries(&program, &[wanted_method]);

        assert_eq!(scoped.declarations().count(), 1);
        assert_eq!(
            scoped.abi_for_boundary(wanted_method),
            full.abi_for_boundary(wanted_method)
        );
        assert!(scoped.abi_for_boundary(unused_method).is_none());

        let scoped_generic =
            PreparedBoundarySignatures::prepare_for_boundaries(&program, &[generic_method]);
        assert_eq!(scoped_generic.declarations().count(), 1);
        assert_eq!(
            scoped_generic.abi_for_boundary(generic_method),
            full.abi_for_boundary(generic_method)
        );
    }
}
