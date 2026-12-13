//! Check inherited boundary contracts and prepare the selected calling policies.
//! Policy bodies follow the ordinary machine and conformance readers. ABI storage
//! is prepared by the common metadata-storage owner, independently of value use.
#![deny(clippy::wildcard_enum_match_arm)]

use std::sync::Arc;

use crate::source_state::TypedTrees;
use crate::source_state::service_declarations::signatures::PreparedBoundaryAbiSignature;
use crate::source_state::service_declarations::{
    PreparedServiceCatalog, provider_declarations::ProviderPlanningContext,
};
use crate::source_state::trait_definition::{
    AppliedTraitScope, TraitApplicationArguments, TraitApplicationEnvironment,
};
use semantic_vocabulary::{CallingSignatureId, MachineId};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

use crate::publication::identity as foreign;
use crate::read::Program;

pub(crate) use lowered_source_publication::CallingPolicySelections;

#[derive(Default)]
pub(crate) struct SourceCallingPolicies {
    pub(crate) requests: Vec<SourceCallingRequest>,
    catalog: Option<Arc<PreparedServiceCatalog>>,
    pub(crate) signatures: Vec<SourceCallingSignature>,
    pub(crate) entries: Vec<SourceProgramEntryContract>,
    completed_applications: Vec<(SymbolHandle, SymbolHandle, String)>,
    completed_application_slots: crate::read::InlineOpenIndex,
    headers: Vec<SourceCallingHeader>,
    header_slots: crate::read::InlineOpenIndex,
}

struct SourceCallingHeader {
    requirement: SymbolHandle,
    declaring: TraitApplicationEnvironment,
}

pub(crate) struct SourceCallingSignature {
    pub(crate) id: CallingSignatureId,
    row: usize,
}

impl SourceCallingPolicies {
    fn contains_completed_application(
        &self,
        coordinate: &(SymbolHandle, SymbolHandle, String),
    ) -> bool {
        self.completed_application_slots
            .find_position(
                &self.completed_applications,
                crate::read::hash_value(coordinate),
                |existing| existing == coordinate,
            )
            .is_some()
    }

    fn record_completed_application(&mut self, coordinate: (SymbolHandle, SymbolHandle, String)) {
        if self.contains_completed_application(&coordinate) {
            return;
        }
        let new_index = self.completed_applications.len();
        self.completed_applications.push(coordinate);
        self.completed_application_slots.record_pushed(
            &self.completed_applications,
            new_index,
            crate::read::hash_value,
        );
    }

    fn record_header(&mut self, header: SourceCallingHeader) {
        let target_hash = crate::read::hash_value(&header.requirement);
        if self
            .header_slots
            .find_position(&self.headers, target_hash, |known| {
                known.requirement == header.requirement && known.declaring == header.declaring
            })
            .is_some()
        {
            return;
        }
        let new_index = self.headers.len();
        self.headers.push(header);
        self.header_slots
            .record_pushed(&self.headers, new_index, |known| {
                crate::read::hash_value(&known.requirement)
            });
    }

    #[cfg(test)]
    fn set_completed_applications(&mut self, entries: Vec<(SymbolHandle, SymbolHandle, String)>) {
        self.completed_applications = entries;
        self.completed_application_slots
            .rebuild(&self.completed_applications, crate::read::hash_value);
    }

    pub(crate) fn signatures<'source>(
        &'source self,
        typed: &'source TypedTrees,
        context: MachineId,
    ) -> Checked<impl ExactSizeIterator<Item = Checked<&'source PreparedBoundaryAbiSignature>>>
    {
        let rows = match &self.catalog {
            Some(catalog) => catalog
                .bind(ProviderPlanningContext::new(
                    typed,
                    source_provenance::DependencyScope::Product,
                ))
                .map_err(|diagnostic| foreign(context, diagnostic.message))?
                .signatures()
                .abi_signatures(),
            None => &[],
        };
        Ok(self.signatures.iter().map(move |signature| {
            rows.get(signature.row)
                .filter(|row| row.id == signature.id)
                .ok_or_else(|| {
                    foreign(
                        context,
                        "selected calling ABI lost its exact prepared catalog row",
                    )
                })
        }))
    }
}

pub(crate) struct SourceProgramEntryContract {
    pub(crate) target: String,
    pub(crate) declaration: String,
    pub(crate) application: String,
    pub(crate) physical_source_digest: [u8; 32],
    pub(crate) entry: MachineId,
}

pub(crate) struct SourceCallingRequest {
    pub(crate) declaration: String,
    pub(crate) display_name: String,
    pub(crate) span: source_text::SourceSpan,
    pub(crate) instances: Vec<SourceCallingInstance>,
}

pub(crate) struct SourceCallingInstance {
    pub(crate) declaring_application: String,
    pub(crate) policy: MachineId,
    pub(crate) signatures: Vec<CallingSignatureId>,
    pub(crate) schema: std::sync::Arc<service_surface::ServiceSurface>,
}

fn application_identity(typed: &TypedTrees, scope: &AppliedTraitScope<'_>) -> Option<String> {
    scope
        .portable_application_identity(typed)
        .and_then(|identity| typed.type_identity_text(identity))
        .filter(|identity| !identity.is_empty())
}

impl Program<'_> {
    /// Calling metadata admits the same complete source header as a call does,
    /// without supplying a body or creating a boundary invocation. Read the
    /// prepared application, not its unapplied declaration's clause handles.
    fn read_calling_requirement_header(
        &mut self,
        context: MachineId,
        scope: &AppliedTraitScope<'_>,
        requirement: SymbolHandle,
    ) -> Checked<crate::body::Signature> {
        let typed = self.typed;
        let (owner, declared) = typed
            .trait_machine_signature(requirement)
            .filter(|(owner, _)| owner.is_boundary && owner.symbol == scope.declaration.symbol)
            .ok_or_else(|| {
                foreign(
                    context,
                    "Calling requirement lost its exact declaring boundary header",
                )
            })?;
        let source = typed
            .applied_callable_signature(scope, requirement)
            .or_else(|| scope.keeps_declared_signatures(typed).then_some(declared))
            .ok_or_else(|| {
                foreign(
                    context,
                    "Calling requirement lost its prepared source contract application",
                )
            })?;
        let signature = if source.type_parameters.is_empty() {
            self.boundary_signature(context, source)
                .map(|(signature, _)| signature)
        } else {
            let scope = self.applied_scope(context, scope)?;
            self.static_requirement_signature(context, source, scope, true, true)
        }
        .map_err(|refusal| self.read_failure_at(refusal, requirement, "the Calling header"))?;
        self.admitted_declarations.include(owner.symbol);
        Ok(signature)
    }
    /// Find the services and entry contracts this header names while their
    /// calling policies can still add machine bodies. Read its types and
    /// clauses later during storage preparation.
    fn prepare_calling_header_dependencies(
        &mut self,
        context: MachineId,
        source: &crate::source_state::signature::StateSignature,
    ) -> Checked<()> {
        self.reach_ceiling(context, source.symbol, source.service_reach_row)?;
        let parameters = crate::read::span(
            |span| self.typed.state_parameters.span(span),
            source.parameters,
            context,
            "Calling header parameter span",
        )?;
        self.entry_ceiling(
            context,
            self.typed.state_signature_invokes(source),
            parameters,
            true,
        )?;
        Ok(())
    }

    fn prepare_calling_requirement_header(
        &mut self,
        context: MachineId,
        declaring: &AppliedTraitScope<'_>,
        requirement: SymbolHandle,
        prepared: &mut SourceCallingPolicies,
    ) -> Checked<()> {
        let typed = self.typed;
        let (_, declared) = typed
            .trait_machine_signature(requirement)
            .filter(|(owner, _)| owner.is_boundary && owner.symbol == declaring.declaration.symbol)
            .ok_or_else(|| {
                foreign(
                    context,
                    "Calling requirement lost its exact declaring boundary header",
                )
            })?;
        let applied = typed
            .applied_callable_signature(declaring, requirement)
            .or_else(|| {
                declaring
                    .keeps_declared_signatures(typed)
                    .then_some(declared)
            })
            .ok_or_else(|| {
                foreign(
                    context,
                    "Calling requirement lost its prepared source contract application",
                )
            })?;
        self.prepare_calling_header_dependencies(context, applied)
            .map_err(|refusal| self.read_failure_at(refusal, requirement, "the Calling header"))?;
        // A template whose local operands determine its storage has its own
        // check form. Concrete calls supply the ABI storage descriptions.
        if !applied.type_parameters.is_empty() && self.checked_as_template(applied) {
            self.record_generic_template(declared.symbol);
            return Ok(());
        }
        let header = SourceCallingHeader {
            requirement,
            declaring: declaring.environment(),
        };
        prepared.record_header(header);
        Ok(())
    }

    pub(in crate::read) fn read_calling_requirement_headers(
        &mut self,
        context: MachineId,
        prepared: &SourceCallingPolicies,
    ) -> Checked<()> {
        if self.type_purpose != crate::read::storage_metadata::TypePurpose::StorageDescription {
            return Err(foreign(
                context,
                "Calling headers before the complete body closure",
            ));
        }
        for header in &prepared.headers {
            let scope = header.declaring.scope(self.typed).ok_or_else(|| {
                foreign(
                    context,
                    "Calling header lost its exact declaring application",
                )
            })?;
            self.read_calling_requirement_header(context, &scope, header.requirement)?;
        }
        Ok(())
    }

    pub(crate) fn require_complete_boundary_parent_contracts(
        &self,
        context: MachineId,
        prepared: &SourceCallingPolicies,
    ) -> Checked<()> {
        for environment in &self.boundary_parent_contracts {
            let scope = environment.scope(self.typed).ok_or_else(|| {
                foreign(
                    context,
                    "boundary parent contract lost its exact application",
                )
            })?;
            let identity = application_identity(self.typed, &scope).ok_or_else(|| {
                foreign(
                    context,
                    "boundary parent contract has no complete application identity",
                )
            })?;
            if !prepared.contains_completed_application(&(
                scope.declaration.symbol,
                scope.argument_owner,
                identity,
            )) {
                return Err(foreign(
                    context,
                    "boundary parent contract has no admitted contract owner",
                ));
            }
        }
        Ok(())
    }

    pub(crate) fn prepare_calling_policies<'source>(
        &mut self,
        context: MachineId,
        selected: Option<CallingPolicySelections<'source>>,
        prepared: &mut SourceCallingPolicies,
    ) -> Checked<bool> {
        let typed = self.typed;
        let (applications, entries) = match selected {
            Some(selected) => {
                if !std::ptr::eq(typed, selected.source) {
                    return Err(foreign(
                        context,
                        "calling policy selections belong to another source owner",
                    ));
                }
                (selected.applications, selected.entries)
            }
            None => (&[][..], &[][..]),
        };
        if applications.is_empty()
            && entries.is_empty()
            && self.boundary_parent_contracts.is_empty()
        {
            return Ok(false);
        }
        let context_source =
            ProviderPlanningContext::new(typed, source_provenance::DependencyScope::Product);
        let mut environments = Vec::with_capacity(
            applications.len() + entries.len() + self.boundary_parent_contracts.len(),
        );
        environments.extend(
            applications
                .iter()
                .map(|environment| (environment.clone(), true)),
        );
        environments.extend(
            entries
                .iter()
                .map(|entry| (entry.application.clone(), true)),
        );
        environments.extend(
            self.boundary_parent_contracts
                .iter()
                .map(|environment| (environment.clone(), false)),
        );
        let before = prepared.completed_applications.len();
        let prepared_catalog = match &prepared.catalog {
            Some(catalog) => Arc::clone(catalog),
            None => {
                let catalog = self
                    .shared
                    .calling_catalog(typed, source_provenance::DependencyScope::Product)
                    .as_ref()
                    .map(Arc::clone)
                    .map_err(|reason| foreign(context, reason.clone()))?;
                prepared.catalog = Some(Arc::clone(&catalog));
                catalog
            }
        };
        let bound_catalog = prepared_catalog
            .bind(context_source)
            .map_err(|diagnostic| foreign(context, diagnostic.message))?;
        let catalog = bound_catalog.signatures();
        let calling = catalog.calling();
        let mut calling_vocabulary = None;
        for (environment, nominated) in &environments {
            let nominated = *nominated;
            let scope = environment.scope(typed).ok_or_else(|| {
                foreign(
                    context,
                    "selected calling schema has no current exact application",
                )
            })?;
            let owner = application_identity(typed, &scope).ok_or_else(|| {
                foreign(
                    context,
                    "selected calling schema has no complete application identity",
                )
            })?;
            let coordinate = (
                scope.declaration.symbol,
                scope.argument_owner,
                owner.clone(),
            );
            if prepared.contains_completed_application(&coordinate) {
                continue;
            }
            if !scope.declaration.is_boundary {
                return Err(foreign(
                    context,
                    "selected calling schema is not a boundary declaration",
                ));
            }
            self.served(context, scope.declaration.symbol)?;
            let declaration = typed
                .normalized_hermetic_symbol_identity(scope.declaration.symbol)
                .map_err(|reason| foreign(context, reason))?;
            // Explicit nominations select Product calling contracts. A boundary
            // read only to complete its inherited contract belongs to this compilation.
            let purpose = if nominated {
                source_provenance::DependencyScope::Product
            } else {
                self.purpose
            };
            let schema =
                crate::source_state::service_declarations::projection::from_typed_application(
                    ProviderPlanningContext::new(typed, purpose),
                    scope.clone(),
                )
                .map_err(|diagnostic| crate::read::unavailable(context, diagnostic.message))?;
            schema
                .validate_correspondence()
                .map_err(|diagnostic| foreign(context, diagnostic.message))?;
            if schema.declaration.root_application_identity() != Some(owner.as_str()) {
                return Err(foreign(
                    context,
                    "selected schema projection changed its complete root application",
                ));
            }
            let mut requests = calling
                .requests()
                .filter(|request| request.boundary == scope.declaration.symbol);
            let request = match (requests.next(), requests.next()) {
                (Some(request), None) => Some(request),
                (None, None) if !nominated => None,
                (None, None) | (Some(_), Some(_)) | (None, Some(_)) => {
                    return Err(crate::read::unavailable(
                        context,
                        "selected schema has no unique prepared Calling relationship",
                    ));
                }
            };
            let vocabulary = calling_vocabulary.get_or_insert_with(|| {
                crate::source_state::calling_vocabulary::standard_calling_vocabularies(typed)
            });
            self.prepare_inherited_boundary_contracts(
                context,
                &scope,
                request.map(|request| request.relationship),
                vocabulary,
            )?;
            let Some(request) = request else {
                prepared.record_completed_application(coordinate);
                continue;
            };
            let instances = calling.instances(request).map_err(|diagnostics| {
                crate::read::unavailable(
                    context,
                    diagnostics
                        .into_iter()
                        .map(|diagnostic| diagnostic.message)
                        .collect::<Vec<_>>()
                        .join("; "),
                )
            })?;
            // Prepared Calling instances are deduplicated by complete portable
            // application identity (an unapplied boundary or a closed
            // application named in both a conformance and a Build nomination
            // keeps one canonical instance). Match by that complete identity
            // after resolving each instance's arguments in its own lexical owner.
            let mut matched = None;
            for instance in instances {
                let candidate = AppliedTraitScope::new(
                    typed,
                    scope.declaration,
                    TraitApplicationArguments {
                        lexical_owner: instance.argument_owner,
                        enclosing_data_applications: &[],
                        arguments: calling.arguments(instance),
                        lifetimes: &[],
                    },
                )
                .ok_or_else(|| {
                    foreign(
                        context,
                        "prepared Calling instance lost its complete source application",
                    )
                })?;
                let candidate = application_identity(typed, &candidate).ok_or_else(|| {
                    foreign(
                        context,
                        "prepared Calling instance has no portable application identity",
                    )
                })?;
                if candidate == owner && matched.replace(instance).is_some() {
                    return Err(foreign(
                        context,
                        "selected Calling application has competing prepared instances",
                    ));
                }
            }
            let instance = matched.ok_or_else(|| {
                foreign(
                    context,
                    "selected schema application has no exactly corresponding Calling instance",
                )
            })?;
            let policy = *instance
                .policy
                .as_ref()
                .map_err(|reason| crate::read::unavailable(context, reason.clone()))?;
            let implementation = policy
                .realization(typed)
                .map_err(|reason| crate::read::unavailable(context, reason))?
                .symbol;
            // Formation/refinement is the ordinary exact selected conformance,
            // never an inferred contract fabricated from the machine body.
            let formed = if let Some(capture) = policy.capture {
                let record = &typed
                    .captured_machine_applications
                    .get(capture)
                    .conformance_application;
                let identity =
                    std::str::from_utf8(record.identity_encoding.as_ref()).map_err(|_| {
                        foreign(
                            context,
                            "Calling policy capture has non-UTF-8 application identity",
                        )
                    })?;
                self.applied_conformance_declaration(
                    context,
                    policy.supply.provider,
                    Some((record, identity)),
                )?
            } else {
                self.conformance_declaration(context, policy.supply.provider)?
            };
            if !formed {
                return Err(foreign(
                    context,
                    "Calling policy has no exact source implementation declaration",
                ));
            }
            let policy = self.machine(implementation)?;
            self.retain_calling_policy_body(policy);
            if !self
                .fixed_contracts
                .contains(&crate::read::FixedContract::Interface(policy))
            {
                self.fixed_contracts
                    .push(crate::read::FixedContract::Interface(policy));
            }
            self.admitted_declarations.include(scope.declaration.symbol);
            let mut signatures = Vec::new();
            for signature in calling.signatures(instance) {
                if let Some(reason) = &signature.abi_refusal {
                    return Err(crate::read::unavailable(context, reason.clone()));
                }
                let source = catalog.applied_declaration(signature).ok_or_else(|| {
                    foreign(
                        context,
                        "Calling instance lost an exact requirement declaration",
                    )
                })?;
                let declaring = signature
                    .declaring_scope
                    .as_ref()
                    .and_then(|scope| scope.scope(typed))
                    .ok_or_else(|| {
                        foreign(
                            context,
                            "Calling signature lost its exact declaring application",
                        )
                    })?;
                self.prepare_calling_requirement_header(
                    context,
                    &declaring,
                    source.symbol,
                    prepared,
                )?;
                // The census returns an empty roster for an unused generic
                // requirement. Its checked policy still belongs to the schema.
                for &id in &signature.abi_signatures {
                    let mut rows = catalog
                        .abi_signatures()
                        .iter()
                        .enumerate()
                        .filter(|(_, row)| row.id == id);
                    let (row_index, row) = match (rows.next(), rows.next()) {
                        (Some(row), None) => row,
                        (None, None) | (Some(_), Some(_)) | (None, Some(_)) => {
                            return Err(foreign(
                                context,
                                "Calling signature has no unique complete ABI key",
                            ));
                        }
                    };
                    if !row
                        .projections_in_context(typed, self.purpose)
                        .any(|projection| projection.source == source.symbol)
                    {
                        return Err(foreign(
                            context,
                            "Calling ABI key does not retain its exact requirement source",
                        ));
                    }
                    if !signatures.contains(&id) {
                        signatures.push(id);
                    }
                    if !prepared.signatures.iter().any(|known| known.id == id) {
                        prepared
                            .signatures
                            .push(SourceCallingSignature { id, row: row_index });
                    }
                }
            }
            let new_instance = SourceCallingInstance {
                declaring_application: owner,
                policy,
                signatures,
                schema: schema.declaration,
            };
            match prepared
                .requests
                .iter_mut()
                .find(|known| known.declaration == declaration)
            {
                Some(known) => {
                    if let Some(existing) = known.instances.iter().find(|known| {
                        known.declaring_application == new_instance.declaring_application
                    }) {
                        if existing.policy != new_instance.policy
                            || existing.signatures != new_instance.signatures
                            || existing.schema != new_instance.schema
                        {
                            return Err(foreign(
                                context,
                                "equal Calling applications select different policies or signatures",
                            ));
                        }
                    } else {
                        known.instances.push(new_instance);
                    }
                }
                None => prepared.requests.push(SourceCallingRequest {
                    declaration,
                    display_name: request.name.clone(),
                    span: request.span,
                    instances: vec![new_instance],
                }),
            }
            prepared.record_completed_application(coordinate);
        }
        let mut entry_targets = Vec::with_capacity(entries.len());
        for entry in entries {
            if entry_targets.contains(&entry.target) {
                return Err(foreign(
                    context,
                    "selected entry target has competing source contract nominations",
                ));
            }
            entry_targets.push(entry.target);
            if entry.target.is_empty() {
                return Err(foreign(
                    context,
                    "selected entry contract has no exact target coordinate",
                ));
            }
            let scope = entry.application.scope(typed).ok_or_else(|| {
                foreign(
                    context,
                    "selected entry contract lost its complete source application",
                )
            })?;
            let application = application_identity(typed, &scope).ok_or_else(|| {
                foreign(
                    context,
                    "selected entry contract has no canonical full application identity",
                )
            })?;
            let declaration = typed
                .normalized_hermetic_symbol_identity(scope.declaration.symbol)
                .map_err(|reason| foreign(context, reason))?;
            if !prepared.requests.iter().any(|request| {
                request.declaration == declaration
                    && request
                        .instances
                        .iter()
                        .any(|instance| instance.declaring_application == application)
            }) {
                return Err(foreign(
                    context,
                    "selected entry contract has no admitted normalized schema application",
                ));
            }
            let implementation = self.machine(entry.implementation)?;
            if let Some(known) = prepared
                .entries
                .iter()
                .find(|known| known.target == entry.target)
            {
                if known.declaration != declaration
                    || known.application != application
                    || known.physical_source_digest != entry.physical_source_digest
                    || known.entry != implementation
                {
                    return Err(foreign(
                        context,
                        "selected entry target has competing source contract nominations",
                    ));
                }
                continue;
            }
            if !self
                .fixed_contracts
                .contains(&crate::read::FixedContract::Interface(implementation))
            {
                self.fixed_contracts
                    .push(crate::read::FixedContract::Interface(implementation));
            }
            prepared.entries.push(SourceProgramEntryContract {
                target: entry.target.to_owned(),
                declaration,
                application,
                physical_source_digest: entry.physical_source_digest,
                entry: implementation,
            });
        }
        if prepared.signatures.len() > 1 {
            prepared.signatures.sort_by_key(|signature| signature.id);
        }
        Ok(prepared.completed_applications.len() != before)
    }
}

#[cfg(test)]
mod inherited_contract_owner_tests {
    use super::*;
    use crate::source_inputs::SourceMap;
    use crate::source_state::name::Identifier;
    use crate::source_state::signature::StateSignature;
    use crate::source_state::trait_definition::{TraitDefinition, TraitRequirement};
    use crate::source_symbols::SymbolTableBuilder;
    use source_admission::SourceOrigin;
    use source_text::{SourceSpan, Span};
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn inherited_callable_parents_require_completion_of_the_exact_application() {
        let mut sources = SourceMap::default();
        let source = sources
            .add_with_metadata(
                "parents/main.omg".into(),
                "Child Parent Other".into(),
                "parents".into(),
                semantic_vocabulary::PackageKeyIdentity::from_digest([9; 32]),
                SourceOrigin::User,
            )
            .source_id;
        let mut symbols = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            [(0, 5), (6, 12), (13, 18)].map(|(start, end)| {
                (
                    SymbolKind::Trait,
                    SymbolNameRef::Source(SourceSpan::new(source, Span::new(start, end))),
                )
            }),
        );
        let child = declarations.handle_at(0);
        let parent = declarations.handle_at(1);
        let other = declarations.handle_at(2);
        let requirement = symbols
            .insert_children(
                parent,
                [(SymbolKind::State, SymbolNameRef::Static("enter"))],
            )
            .handle_at(0);
        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let unit = typed
            .type_reference_table
            .insert(crate::source_state::types::TypeReferenceNode::Unit);
        let machines = typed.trait_machine_signatures.insert_many([StateSignature {
            symbol: requirement,
            name: Identifier::from("enter"),
            return_type: unit,
            ..Default::default()
        }]);
        typed.push_trait_definition(TraitDefinition {
            symbol: parent,
            name: Identifier::from("Parent"),
            is_boundary: true,
            machines,
            ..Default::default()
        });
        let parents = typed.trait_requirements.insert_many([TraitRequirement {
            symbol: parent,
            name: Identifier::from("Parent"),
            ..Default::default()
        }]);
        typed.push_trait_definition(TraitDefinition {
            symbol: child,
            name: Identifier::from("Child"),
            is_boundary: true,
            requires: parents,
            ..Default::default()
        });
        typed.push_trait_definition(TraitDefinition {
            symbol: other,
            name: Identifier::from("Other"),
            is_boundary: true,
            requires: parents,
            ..Default::default()
        });
        let scope =
            AppliedTraitScope::abstract_scope(typed.trait_definition_by_symbol(child).unwrap());
        let identity = application_identity(&typed, &scope).unwrap();
        let other_scope =
            AppliedTraitScope::abstract_scope(typed.trait_definition_by_symbol(other).unwrap());
        let other_identity = application_identity(&typed, &other_scope).unwrap();
        let context = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        program
            .require_boundary_parent_contract(context, &scope)
            .unwrap();
        assert_eq!(program.boundary_parent_contracts.len(), 1);
        let mut policies = SourceCallingPolicies::default();
        for wrong in [
            None,
            Some((other, other_scope.argument_owner, other_identity.clone())),
            Some((child, other, identity.clone())),
            Some((child, scope.argument_owner, other_identity)),
        ] {
            policies.set_completed_applications(wrong.into_iter().collect());
            let refused = program
                .require_complete_boundary_parent_contracts(context, &policies)
                .expect_err("another completed application cannot supply the inherited contract");
            assert_eq!(
                refused.reason,
                terminal_check_tables::RefusalReason::ForeignIdentity
            );
            assert_eq!(
                refused.detail,
                "boundary parent contract has no admitted contract owner"
            );
        }
    }
}

#[cfg(test)]
mod header_reading_tests {
    use super::*;
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;
    use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
    use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding as Binding;
    use crate::source_state::domain::ProofFact;
    use crate::source_state::expression::{
        BinaryOperator, ExpressionNode, TableBinaryExpression, TableNamePath, TableUnaryExpression,
        UnaryOperator,
    };
    use crate::source_state::signature::{
        SignatureContract, SignatureContractKind, StateParameter, StateSignature,
    };
    use crate::source_state::trait_definition::{TraitApplicationArguments, TraitDefinition};
    use crate::source_state::types::TypeReferenceNode;
    use crate::source_symbols::{SymbolTableBuilder, builtin_type_symbols};
    use symbols::{BuiltinTypeAtom, SymbolKind, SymbolNameRef};

    fn fixture(valid_predicate: bool) -> (TypedTrees, SymbolHandle, SymbolHandle, SymbolHandle) {
        header_fixture(valid_predicate, false, false)
    }

    fn header_fixture(
        valid_predicate: bool,
        linear: bool,
        sibling: bool,
    ) -> (TypedTrees, SymbolHandle, SymbolHandle, SymbolHandle) {
        let mut sources = crate::source_inputs::SourceMap::default();
        let source = sibling.then(|| {
            sources
                .add_with_metadata(
                    "headers/main.omg".into(),
                    "Raw Other Token clause_helper reaches none".into(),
                    "headers".into(),
                    semantic_vocabulary::PackageKeyIdentity::from_digest([37; 32]),
                    source_admission::SourceOrigin::User,
                )
                .source_id
        });
        let name = |start, end, fallback| {
            source.map_or(SymbolNameRef::Static(fallback), |source| {
                SymbolNameRef::Source(source_text::SourceSpan::new(
                    source,
                    source_text::Span::new(start, end),
                ))
            })
        };
        let mut builder = SymbolTableBuilder::with_sources(sibling.then(|| Arc::new(sources)));
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            builtin_type_symbols().into_iter().chain([
                (SymbolKind::Trait, name(0, 3, "Raw")),
                (SymbolKind::Trait, name(4, 9, "Other")),
                (SymbolKind::Data, name(10, 15, "Token")),
                (SymbolKind::Machine, name(16, 29, "clause_helper")),
            ]),
        );
        let owner = children.handles().nth(symbols::BUILTIN_TYPE_COUNT).unwrap();
        let other = children
            .handles()
            .nth(symbols::BUILTIN_TYPE_COUNT + 1)
            .unwrap();
        let mut members = vec![(SymbolKind::State, SymbolNameRef::Static("read"))];
        if sibling {
            members.push((SymbolKind::State, SymbolNameRef::Static("selected")));
        }
        let members = builder.insert_children(owner, members);
        let requirement = members.handle_at(0);
        let selected = sibling.then(|| members.handle_at(1));
        let parameters = builder.insert_children(
            requirement,
            [
                (SymbolKind::Parameter, SymbolNameRef::Static("left")),
                (SymbolKind::Parameter, SymbolNameRef::Static("right")),
            ],
        );
        let token = children
            .handles()
            .nth(symbols::BUILTIN_TYPE_COUNT + 2)
            .unwrap();
        let helper = children
            .handles()
            .nth(symbols::BUILTIN_TYPE_COUNT + 3)
            .unwrap();
        let token_members = builder.insert_children(
            token,
            [
                (SymbolKind::Field, SymbolNameRef::Static("allowed")),
                (SymbolKind::Domain, SymbolNameRef::Static("Allowed")),
            ],
        );
        let field = token_members.handle_at(0);
        let domain = token_members.handle_at(1);
        let helper_entry = builder
            .insert_children(
                helper,
                [(SymbolKind::State, SymbolNameRef::Static("entry"))],
            )
            .start();
        let helper_parameter = builder
            .insert_children(
                helper_entry,
                [(SymbolKind::Parameter, SymbolNameRef::Static("flag"))],
            )
            .start();
        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let boolean_symbol = typed
            .symbols
            .builtin_atom_symbol(BuiltinTypeAtom::Bool)
            .unwrap();
        let boolean = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: boolean_symbol,
            name: "bool".into(),
        });
        let unit = typed.type_reference_table.insert(TypeReferenceNode::Unit);
        let token_type = typed.type_reference_table.insert(TypeReferenceNode::Named {
            symbol: token,
            name: "Token".into(),
        });
        let members =
            typed
                .data_members
                .insert_many([crate::source_state::data::DataMember::Field(
                    crate::source_state::data::DataField {
                        symbol: field,
                        name: "allowed".into(),
                        type_reference: boolean,
                        ..Default::default()
                    },
                )]);
        typed.push_data_definition(crate::source_state::data::DataDefinition {
            symbol: token,
            name: "Token".into(),
            members,
            properties: crate::source_state::data::DataProperties {
                multiplicity: language_core::Multiplicity::Linear,
            },
            ..Default::default()
        });
        let semantic_id = typed.semantic_domains.intern("Token::Allowed");
        typed.push_domain_definition(crate::source_state::domain::DomainDefinition {
            symbol: domain,
            name: "Allowed".into(),
            target_type: token_type,
            semantic_id,
            ..Default::default()
        });
        let semantic_id = typed
            .retain_domain_application(domain, token_type, &[])
            .unwrap();
        let constraints = typed.type_reference_table.insert_constraints([
            crate::source_state::types::TypeConstraintNode::Domain(
                crate::source_state::types::DomainConstraint {
                    name: "Allowed".into(),
                    symbol: domain,
                    semantic_id,
                    ..Default::default()
                },
            ),
        ]);
        let qualified = typed
            .type_reference_table
            .insert(TypeReferenceNode::Constrained {
                base_type: token_type,
                constraints,
            });
        let helper_parameters = typed.state_parameters.insert_many([StateParameter {
            symbol: helper_parameter,
            name: "flag".into(),
            type_reference: boolean,
            ..Default::default()
        }]);
        let mut helper_members = Default::default();
        typed
            .expression_table
            .push_name_path_member(&mut helper_members, "flag".into());
        let helper_body = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members: helper_members,
                head_symbol: helper_parameter,
                symbol: helper_parameter,
                ..Default::default()
            }));
        let statements = typed.statement_table.insert_statements([
            crate::source_state::statement::StatementNode::Expression(helper_body),
        ]);
        let states = typed
            .machine_states
            .insert_many([crate::source_state::state::State {
                symbol: helper_entry,
                name: "entry".into(),
                parameters: helper_parameters,
                return_type: boolean,
                statement_nodes: statements,
                ..Default::default()
            }]);
        typed.push_machine(crate::source_state::machine::Machine {
            symbol: helper,
            name: "clause_helper".into(),
            states,
            body_is_present: true,
            body_status: crate::source_state::machine::MachineBodyStatus::Complete,
            ..Default::default()
        });
        let formals = typed
            .state_parameters
            .insert_many(
                parameters
                    .handles()
                    .enumerate()
                    .map(|(i, symbol)| StateParameter {
                        symbol,
                        name: if i == 0 {
                            "left".into()
                        } else {
                            "right".into()
                        },
                        type_reference: if linear && i == 0 { qualified } else { boolean },
                        ..Default::default()
                    }),
            );
        let mut left_members = Default::default();
        typed
            .expression_table
            .push_name_path_member(&mut left_members, "left".into());
        let mut right_members = Default::default();
        typed
            .expression_table
            .push_name_path_member(&mut right_members, "right".into());
        let left = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members: left_members,
                head_symbol: parameters.handle_at(0),
                symbol: parameters.handle_at(0),
                ..Default::default()
            }));
        let left = if linear {
            let field = typed.expression_table.insert(ExpressionNode::Member(
                crate::source_state::expression::TableMemberExpression {
                    receiver: left,
                    selection: crate::source_state::expression::MemberSelection::Field(field),
                    member: "allowed".into(),
                    case_variant: None,
                },
            ));
            let arguments = typed.expression_table.insert_expression_handles([field]);
            typed.expression_table.insert(ExpressionNode::Call(Box::new(
                crate::source_state::expression::TableCallExpression {
                    target_symbol: helper,
                    target: "clause_helper".into(),
                    arguments,
                    ..Default::default()
                },
            )))
        } else {
            left
        };
        let right = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members: right_members,
                head_symbol: parameters.handle_at(1),
                symbol: parameters.handle_at(1),
                ..Default::default()
            }));
        let negation = typed
            .expression_table
            .insert(ExpressionNode::Unary(TableUnaryExpression {
                operator: UnaryOperator::LogicalNot,
                operand: right,
            }));
        let predicate =
            typed
                .expression_table
                .insert(ExpressionNode::Binary(TableBinaryExpression {
                    left,
                    operator: BinaryOperator::And,
                    right: negation,
                    policy: numerics::arithmetic::ArithmeticDomain::Exact,
                    policy_operands: None,
                    negation: false,
                }));
        for expression in [predicate, negation] {
            let occurrence = typed
                .record_late_bound_authored_declaration_selection(
                    Default::default(),
                    Exposure::PublicInterface,
                    Kind::Operator,
                    Binding::CheckedOperator,
                )
                .unwrap();
            typed
                .expression_table
                .attach_authored_selection_occurrences(expression, [occurrence]);
        }
        let predicate = if valid_predicate {
            predicate
        } else {
            typed
                .expression_table
                .insert(ExpressionNode::TypeExpression(unit))
        };
        let facts = typed
            .proof_facts
            .insert_many([ProofFact::Expression(predicate)]);
        let contracts = typed.signature_contracts.insert_many([SignatureContract {
            kind: SignatureContractKind::Requires,
            facts,
            binding: None,
            ..Default::default()
        }]);
        let no_services = typed.service_reach_rows.intern(Vec::new());
        let mut signatures = vec![StateSignature {
            symbol: requirement,
            name: "read".into(),
            parameters: formals,
            return_type: unit,
            contracts,
            service_reach_row: no_services,
            contract_axes: language_core::CallableContractAxes::from_clauses(
                selected.is_some(),
                true,
                false,
            )
            .unwrap(),
            ..Default::default()
        }];
        if let Some(selected) = selected {
            for owner in [requirement, selected] {
                typed.authored_service_reach_rows.push(
                    crate::source_state::signature::AuthoredServiceReachRow {
                        owner,
                        keyword_source_spans: vec![source_text::SourceSpan::new(
                            source.unwrap(),
                            source_text::Span::new(30, 37),
                        )],
                        targets: Vec::new(),
                        installation_bound: false,
                    },
                );
            }
            let falsity = typed
                .expression_table
                .insert(ExpressionNode::Boolean(false));
            let predicate =
                typed
                    .expression_table
                    .insert(ExpressionNode::Unary(TableUnaryExpression {
                        operator: UnaryOperator::LogicalNot,
                        operand: falsity,
                    }));
            let occurrence = typed
                .record_late_bound_authored_declaration_selection(
                    Default::default(),
                    Exposure::PublicInterface,
                    Kind::Operator,
                    Binding::CheckedOperator,
                )
                .unwrap();
            typed
                .expression_table
                .attach_authored_selection_occurrences(predicate, [occurrence]);
            let facts = typed
                .proof_facts
                .insert_many([ProofFact::Expression(predicate)]);
            let contracts = typed.signature_contracts.insert_many([SignatureContract {
                kind: SignatureContractKind::Requires,
                facts,
                ..Default::default()
            }]);
            signatures.push(StateSignature {
                symbol: selected,
                name: "selected".into(),
                return_type: unit,
                contracts,
                service_reach_row: no_services,
                contract_axes: language_core::CallableContractAxes::CLOSED_NONE,
                ..Default::default()
            });
        }
        let machines = typed.trait_machine_signatures.insert_many(signatures);
        for (symbol, name, machines) in [
            (owner, "Raw", machines),
            (other, "Other", Default::default()),
        ] {
            typed.push_trait_definition(TraitDefinition {
                symbol,
                name: name.into(),
                is_boundary: true,
                machines,
                ..Default::default()
            });
        }
        (typed, owner, other, requirement)
    }

    #[test]
    fn a_selected_boundary_header_does_not_admit_its_unread_sibling() {
        for valid_predicate in [true, false] {
            let (typed, owner, _, unread) = header_fixture(valid_predicate, false, true);
            let declaration = typed.trait_definition_by_symbol(owner).unwrap();
            let selected = typed
                .trait_machine_signatures
                .span(declaration.machines)
                .unwrap()[1]
                .symbol;
            let context = MachineId::new(1).unwrap();
            let mut program = Program::new(&typed, false);
            let (boundary, signature) = program
                .read_boundary_declaration(context, selected)
                .expect("the selected sibling has a valid checked contract")
                .expect("the selected sibling is an ordinary boundary requirement");
            assert!(!signature.requires.is_empty());
            let row = program.boundaries.row(boundary).unwrap();
            assert_eq!(row.source, selected);
            assert_eq!(row.owner, owner);
            let (registered, parents) = program.services.get(row.owning_service.unwrap()).unwrap();
            assert_eq!(registered.declaration.symbol, owner);
            assert!(parents.is_empty());
            assert_eq!(program.admitted_signature_views.len(), 1);
            assert_eq!(program.admitted_signature_views[0].symbol, selected);
            assert!(program.admitted_declarations.contains(selected));
            assert!(!program.admitted_declarations.contains(unread));

            // A real boundary read owns this member's source, while its
            // declaring service supplies identity rather than sibling clauses.
            let captured = crate::capture_source_questions(&mut program, context)
                .expect("the unrelated unread header must not require operator completions");
            assert!(captured.declarations.contains(&selected));
            assert!(!captured.declarations.contains(&unread));
            assert!(captured.questions.iter().any(|question| {
                question.lexical_owner == selected
                    && question.target
                        == crate::publication::selection_questions::RawSelectionTarget::Intrinsic(
                            crate::declaration_selection::AuthoredDeclarationSelectionIntrinsic::BuiltinOperator,
                        )
            }));
            assert!(
                program
                    .admitted_bodies
                    .explicit_symbols()
                    .unwrap()
                    .is_empty()
            );

            // Demanding the sibling itself still owes its complete contract.
            let requested = program.read_boundary_declaration(context, unread);
            if valid_predicate {
                assert!(!requested.unwrap().unwrap().1.requires.is_empty());
                assert_eq!(program.admitted_signature_views.len(), 2);
                let captured = crate::capture_source_questions(&mut program, context)
                    .expect("both requested headers now have real reader completions");
                assert!(captured.questions.iter().any(|question| {
                    question.lexical_owner == unread
                        && question.target
                            == crate::publication::selection_questions::RawSelectionTarget::Intrinsic(
                                crate::declaration_selection::AuthoredDeclarationSelectionIntrinsic::BuiltinOperator,
                            )
                }));
            } else {
                let refused = requested.expect_err("a demanded invalid header must refuse");
                assert_eq!(
                    refused.reason,
                    terminal_check_tables::RefusalReason::Violation
                );
                assert_eq!(program.boundaries.rows.len(), 1);
                assert_eq!(program.admitted_signature_views.len(), 1);
                assert!(!program.admitted_declarations.contains(unread));
            }
        }
    }

    #[test]
    fn queued_calling_header_describes_linear_qualified_inputs_and_checks_its_clauses() {
        let (typed, owner, _, requirement) = header_fixture(true, true, false);
        let scope = AppliedTraitScope::new(
            &typed,
            typed.trait_definition_by_symbol(owner).unwrap(),
            TraitApplicationArguments {
                lexical_owner: owner,
                enclosing_data_applications: &[],
                arguments: &[],
                lifetimes: &[],
            },
        )
        .unwrap();
        let context = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        let mut policies = SourceCallingPolicies::default();
        program
            .prepare_calling_requirement_header(context, &scope, requirement, &mut policies)
            .unwrap();
        assert_eq!(policies.headers.len(), 1);
        assert!(program.admitted_signature_views.is_empty());
        let (_, source) = typed.trait_machine_signature(requirement).unwrap();
        let reference = typed.state_parameters.span(source.parameters).unwrap()[0].type_reference;
        let crate::body::ValueType::Record(record, _, _) =
            program.value_type(context, reference).unwrap()
        else {
            panic!("the qualified input must retain its linear record type");
        };
        assert!(program.symbols.is_empty());
        program.begin_declaration_storage(context, 0).unwrap();
        program.prepare_calling_storage(context, &policies).unwrap();
        assert_eq!(program.admitted_signature_views.len(), 1);
        // Storage description preserves the same declared multiplicity;
        // reading a calling header neither creates a value nor retires a claim.
        assert_eq!(
            program.records.get(record).unwrap().multiplicity,
            terminal_psi::StructuralMultiplicity::Linear,
        );
        let signature = program
            .read_calling_requirement_header(context, &scope, requirement)
            .unwrap();
        assert!(signature.parameters[0].qualification() != crate::body::Qualification::NONE);
        assert!(!signature.requires.is_empty());
        program.completed_operators.finish();
        crate::publication::selection_questions::capture_with_bodies(
            &typed,
            &program.admitted_declarations,
            &program.admitted_bodies,
            &program.completed_operators,
            &program.admitted_signature_views,
            &program.admitted_signature_view_owners,
            &[],
        )
        .expect("the field/helper predicate retains exact And and Not completions");
        assert!(program.symbols.is_empty());
        assert!(program.signatures.is_empty());
        assert!(program.boundaries.rows.is_empty());
        assert!(program.fixed_contracts.is_empty());
        let helper = typed
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "clause_helper")
            .unwrap();
        assert!(program.admitted_bodies.contains(helper.symbol));
        assert!(
            program
                .machine(helper.symbol)
                .unwrap_err()
                .detail
                .contains("machine admission after storage metadata")
        );
    }

    #[test]
    fn queued_linear_calling_header_refuses_an_unformed_clause_at_its_source() {
        let (typed, owner, _, requirement) = header_fixture(false, true, false);
        let scope = AppliedTraitScope::new(
            &typed,
            typed.trait_definition_by_symbol(owner).unwrap(),
            TraitApplicationArguments {
                lexical_owner: owner,
                enclosing_data_applications: &[],
                arguments: &[],
                lifetimes: &[],
            },
        )
        .unwrap();
        let context = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        let mut policies = SourceCallingPolicies::default();
        program
            .prepare_calling_requirement_header(context, &scope, requirement, &mut policies)
            .unwrap();
        program.begin_declaration_storage(context, 0).unwrap();
        let Err(refused) = program.prepare_calling_storage(context, &policies) else {
            panic!("a queued linear header must not skip its unformed clause");
        };
        assert_eq!(
            refused.reason,
            terminal_check_tables::RefusalReason::Violation
        );
        assert!(
            refused
                .detail
                .contains("a contract predicate must have type bool")
        );
        assert!(refused.detail.contains("the Calling header"));
        assert!(refused.detail.contains("Raw::read"));
        assert!(program.admitted_signature_views.is_empty());
        assert!(program.symbols.is_empty());
    }

    #[test]
    fn calling_policy_readings_reuse_the_shared_product_catalog() {
        let (typed, owner, _, _) = fixture(true);
        let scope = AppliedTraitScope::new(
            &typed,
            typed.trait_definition_by_symbol(owner).unwrap(),
            TraitApplicationArguments {
                lexical_owner: owner,
                enclosing_data_applications: &[],
                arguments: &[],
                lifetimes: &[],
            },
        )
        .unwrap();
        let applications = [scope.environment()];
        let selected = CallingPolicySelections {
            source: &typed,
            applications: &applications,
            entries: &[],
        };
        let shared = crate::shared_reading(&typed);
        let context = MachineId::new(1).unwrap();
        let mut prior = None;
        for purpose in [
            source_provenance::DependencyScope::Product,
            source_provenance::DependencyScope::Build,
        ] {
            let mut program = Program::with_captures(&typed, false, purpose, Arc::clone(&shared));
            let mut policies = SourceCallingPolicies::default();
            let refusal = program
                .prepare_calling_policies(context, Some(selected), &mut policies)
                .expect_err("the fixture has no Calling relationship to authorize");
            // Check before asking for the cache directly: the production policy
            // reader must have populated its existing Product slot itself.
            assert_eq!(shared.prepared_calling_catalogs(), 1);
            let product = shared
                .calling_catalog(&typed, source_provenance::DependencyScope::Product)
                .as_ref()
                .unwrap();
            assert!(Arc::ptr_eq(policies.catalog.as_ref().unwrap(), product));
            if let Some(prior) = &prior {
                assert_eq!(&refusal.detail, prior);
            } else {
                prior = Some(refusal.detail);
            }
        }
        // The other consumer still owns its actual dependency purpose. A Build
        // request cannot reuse a Product binding even though its source is equal.
        let product = shared
            .calling_catalog(&typed, source_provenance::DependencyScope::Product)
            .as_ref()
            .unwrap();
        assert!(
            product
                .bind(ProviderPlanningContext::new(
                    &typed,
                    source_provenance::DependencyScope::Build
                ))
                .is_err()
        );
        let foreign = TypedTrees::default();
        assert!(
            product
                .bind(ProviderPlanningContext::new(
                    &foreign,
                    source_provenance::DependencyScope::Product
                ))
                .is_err()
        );
        for purpose in [
            source_provenance::DependencyScope::Product,
            source_provenance::DependencyScope::Build,
        ] {
            let mut reader = Program::with_captures(&typed, false, purpose, Arc::clone(&shared));
            reader.begin_declaration_storage(context, 0).unwrap();
            // This is the existing ABI consumer, rather than a second direct
            // cache query. Its own exact schema checks remain independent.
            let _ = reader.prepare_calling_abis(context, &[owner]);
            assert_eq!(
                shared.prepared_calling_catalogs(),
                if purpose == source_provenance::DependencyScope::Product {
                    1
                } else {
                    2
                }
            );
        }
    }

    #[test]
    fn service_identity_does_not_admit_unread_boundary_headers() {
        for valid_predicate in [true, false] {
            let (typed, owner, _, requirement) = fixture(valid_predicate);
            let declaration = typed.trait_definition_by_symbol(owner).unwrap();
            let scope = AppliedTraitScope::new(
                &typed,
                declaration,
                TraitApplicationArguments {
                    lexical_owner: owner,
                    enclosing_data_applications: &[],
                    arguments: &[],
                    lifetimes: &[],
                },
            )
            .unwrap();
            let expected_identity = scope.portable_application_identity(&typed).unwrap();
            let context = MachineId::new(1).unwrap();
            let mut program = Program::new(&typed, false);
            let service = program.declared_service(context, declaration).unwrap();
            let (registered, parents) = program.services.get(service).unwrap();
            assert_eq!(registered.declaration.symbol, owner);
            assert_eq!(
                registered.portable_application_identity(&typed),
                Some(expected_identity)
            );
            assert!(parents.is_empty());
            assert_eq!(program.services.len(), 1);
            assert!(program.admitted_signature_views.is_empty());
            assert!(program.signatures.is_empty());
            assert!(program.boundaries.rows.is_empty());
            assert!(program.fixed_contracts.is_empty());

            // Use the production capture path. Registering a canonical service
            // identity does not select its members' source contract clauses.
            let metadata = crate::capture_source_questions(&mut program, context)
                .expect("service identity alone must not require unread header operators");
            assert!(!metadata.declarations.contains(&owner));
            assert!(metadata.questions.is_empty());

            // An actual header request still owes the ordinary reader's full
            // contract validation and exact operator completions.
            let header = program.read_calling_requirement_header(context, &scope, requirement);
            if valid_predicate {
                assert!(!header.unwrap().requires.is_empty());
                assert_eq!(program.admitted_signature_views.len(), 1);
                let captured = crate::capture_source_questions(&mut program, context)
                    .expect("the requested header now has actual checked reader completions");
                assert!(captured.declarations.contains(&owner));
                let conjunction = typed
                    .expression_table
                    .iter_backing_expressions()
                    .find_map(|(handle, node)| {
                        if let ExpressionNode::Binary(binary) = node
                            && binary.operator == BinaryOperator::And
                        {
                            Some(handle)
                        } else {
                            None
                        }
                    })
                    .unwrap();
                let occurrence = typed
                    .expression_table
                    .authored_selection_occurrences(conjunction)
                    .next()
                    .unwrap();
                assert!(captured.questions.iter().any(|question| {
                    question.lexical_owner == requirement
                        && question.occurrence == occurrence
                        && question.target
                            == crate::publication::selection_questions::RawSelectionTarget::Intrinsic(
                                crate::declaration_selection::AuthoredDeclarationSelectionIntrinsic::BuiltinOperator,
                            )
                }));
            } else {
                let refusal =
                    header.expect_err("identity registration cannot admit an invalid contract");
                assert_eq!(
                    refusal.reason,
                    terminal_check_tables::RefusalReason::Violation
                );
                assert!(program.admitted_signature_views.is_empty());
            }
            assert!(program.signatures.is_empty());
            assert!(program.boundaries.rows.is_empty());
            assert!(program.fixed_contracts.is_empty());
        }
    }

    #[test]
    fn calling_header_admission_reads_the_complete_bodyless_precondition() {
        let (typed, owner, _, requirement) = fixture(true);
        let declaration = typed.trait_definition_by_symbol(owner).unwrap();
        let scope = AppliedTraitScope::new(
            &typed,
            declaration,
            TraitApplicationArguments {
                lexical_owner: owner,
                enclosing_data_applications: &[],
                arguments: &[],
                lifetimes: &[],
            },
        )
        .unwrap();
        let context = MachineId::new(1).unwrap();
        let mut program = Program::new(&typed, false);
        program.admitted_declarations.include(owner);
        program.completed_operators.finish();
        let unresolved = crate::publication::selection_questions::capture(
            &typed,
            &program.admitted_declarations,
            &program.completed_operators,
            &program.admitted_signature_views,
        )
        .unwrap_err();
        assert!(unresolved.to_string().contains("CheckedOperator"));
        let signature = program
            .read_calling_requirement_header(context, &scope, requirement)
            .unwrap();
        assert!(!signature.requires.is_empty());
        assert_eq!(program.admitted_signature_views.len(), 1);
        assert_eq!(program.admitted_signature_views[0].symbol, requirement);
        program.completed_operators.finish();
        crate::publication::selection_questions::capture(
            &typed,
            &program.admitted_declarations,
            &program.completed_operators,
            &program.admitted_signature_views,
        )
        .expect("the exact And and negation have actual checked reader completions");
        assert!(program.signatures.is_empty());
        assert!(program.boundaries.rows.is_empty());
        assert!(program.fixed_contracts.is_empty());
    }

    #[test]
    fn calling_header_admission_refuses_another_declaring_scope() {
        let (typed, _, other, requirement) = fixture(true);
        let declaration = typed.trait_definition_by_symbol(other).unwrap();
        let scope = AppliedTraitScope::new(
            &typed,
            declaration,
            TraitApplicationArguments {
                lexical_owner: other,
                enclosing_data_applications: &[],
                arguments: &[],
                lifetimes: &[],
            },
        )
        .unwrap();
        let mut program = Program::new(&typed, false);
        let refusal = program
            .read_calling_requirement_header(MachineId::new(1).unwrap(), &scope, requirement)
            .unwrap_err();
        assert!(refusal.detail.contains("exact declaring boundary header"));
        assert!(program.admitted_signature_views.is_empty());
    }

    #[test]
    fn calling_header_admission_does_not_skip_an_unformed_contract() {
        let (typed, owner, _, requirement) = fixture(false);
        let declaration = typed.trait_definition_by_symbol(owner).unwrap();
        let scope = AppliedTraitScope::new(
            &typed,
            declaration,
            TraitApplicationArguments {
                lexical_owner: owner,
                enclosing_data_applications: &[],
                arguments: &[],
                lifetimes: &[],
            },
        )
        .unwrap();
        let mut program = Program::new(&typed, false);
        let refusal = program
            .read_calling_requirement_header(MachineId::new(1).unwrap(), &scope, requirement)
            .expect_err(
                "ABI metadata cannot admit a contract that the callable reader cannot form",
            );
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Violation
        );
        assert!(program.admitted_signature_views.is_empty());
        assert!(program.boundaries.rows.is_empty());
    }
}
