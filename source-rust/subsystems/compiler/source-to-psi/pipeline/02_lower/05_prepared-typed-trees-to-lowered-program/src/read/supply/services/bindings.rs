//! Service binding preparation, entry ceilings, application binders, and readiness publication.
#![deny(clippy::wildcard_enum_match_arm)]

use semantic_vocabulary::{MachineId, ServiceId, ServiceReachId, ServiceReachRowId};
use terminal_check_tables::Checked;
use terminal_psi::TerminalModule;

use super::unavailable;
use crate::Unserved;
use crate::publication::identity as foreign;
use crate::publication::reach::{SourceEnvelope, SourceInvocation as Invocation};
use crate::read::Program;
use crate::read::refuse_at;
use crate::source_state::trait_definition::{AppliedTraitScope, TraitApplicationArguments};

impl Program<'_> {
    pub(crate) fn prepare_service_bindings(
        &mut self,
        context: MachineId,
    ) -> Checked<Vec<(ServiceReachId, semantic_vocabulary::ServiceId)>> {
        let mut roots = Vec::new();
        for (_, row) in self.callables.contracts.iter() {
            source_roots(&row.envelope, &mut roots);
        }
        for (_, row) in self.callables.envelopes.iter() {
            if let Some(row) = row {
                source_roots(row, &mut roots);
            }
        }
        for row in self.declarations.values() {
            source_roots(&row.envelope, &mut roots);
        }
        for (_, row) in self.boundaries.rows.iter() {
            source_roots(&row.envelope, &mut roots);
        }
        for row in &self.external_providers.rows {
            source_roots(&row.envelope, &mut roots);
        }
        self.static_contracts.service_roots(&mut roots);
        let roots = crate::publication::reach::source_closure(self.typed, context, &roots)?;
        let mut bindings = Vec::with_capacity(roots.len());
        for source in roots {
            let id = self.applied_source_service(context, source)?;
            bindings.push((source, id));
        }
        Ok(bindings)
    }

    pub(crate) fn service_map(
        &mut self,
        context: MachineId,
    ) -> Checked<crate::publication::reach::ServiceMap> {
        let bindings = self.prepare_service_bindings(context)?;
        let services = if self.services.is_empty() {
            if !bindings.is_empty() {
                return Err(foreign(
                    context,
                    "service binding has no namespace declaration",
                ));
            }
            crate::publication::reach::ServiceMap::default()
        } else {
            let catalog = self
                .shared
                .calling_catalog(self.typed, self.purpose)
                .as_ref()
                .map(std::sync::Arc::clone)
                .map_err(|reason| foreign(context, reason.clone()))?;
            let catalog = catalog
                .bind(
                    crate::source_state::provider_declarations::ProviderPlanningContext::new(
                        self.typed,
                        self.purpose,
                    ),
                )
                .map_err(|error| foreign(context, error.message))?;
            crate::publication::reach::ServiceMap::prepare(
                self.typed,
                context,
                &self.services,
                bindings,
                self.applied_reach.clone(),
                catalog,
            )?
        };
        let contracts = self.callables.contracts.keys().collect::<Vec<_>>();
        for contract in contracts {
            let row = self.callables.contracts.get_mut(contract).ok_or_else(|| {
                foreign(
                    context,
                    "callable contract disappeared while projecting its envelope",
                )
            })?;
            row.signature.reaches =
                crate::Ceiling::Authored(services.row(context, &row.envelope.service_reach)?);
            row.signature.invokes = crate::Ceiling::Authored(
                services
                    .envelope(context, &row.envelope)?
                    .invocations
                    .into_iter()
                    .filter_map(|entry| match entry {
                        terminal_psi::TerminalCallableInvocation::Service(service) => Some(service),
                        terminal_psi::TerminalCallableInvocation::Parameter(_)
                        | terminal_psi::TerminalCallableInvocation::ProjectedParameter { .. } => {
                            None
                        }
                    })
                    .collect(),
            );
        }
        let boundaries = self.boundaries.rows.keys().collect::<Vec<_>>();
        for boundary in boundaries {
            let row = self.boundaries.rows.get_mut(boundary).ok_or_else(|| {
                foreign(
                    context,
                    "boundary disappeared while projecting its envelope",
                )
            })?;
            row.signature.reaches =
                crate::Ceiling::Authored(services.row(context, &row.envelope.service_reach)?);
            row.signature.invokes = crate::Ceiling::Authored(
                services
                    .envelope(context, &row.envelope)?
                    .invocations
                    .into_iter()
                    .filter_map(|entry| match entry {
                        terminal_psi::TerminalCallableInvocation::Service(service) => Some(service),
                        terminal_psi::TerminalCallableInvocation::Parameter(_)
                        | terminal_psi::TerminalCallableInvocation::ProjectedParameter { .. } => {
                            None
                        }
                    })
                    .collect(),
            );
        }
        Ok(services)
    }
}
fn source_roots(envelope: &SourceEnvelope, roots: &mut Vec<ServiceReachId>) {
    roots.extend_from_slice(&envelope.service_reach);
    roots.extend(
        envelope
            .invocations
            .iter()
            .filter_map(|target| match target {
                Invocation::Service(service) => Some(*service),
                Invocation::Parameter(_) | Invocation::ProjectedParameter { .. } => None,
            }),
    );
}

impl<'t> Program<'t> {
    pub(in crate::read) fn service(
        &mut self,
        caller: MachineId,
        scope: AppliedTraitScope<'t>,
    ) -> Checked<ServiceId> {
        self.service_with_parent_contract(caller, scope, true)
    }

    /// Registers a boundary service designated as Build metadata (for example
    /// `Build::service::<S>` or `Build::provider_ready::<S>`). Validates the
    /// service lineage and ordinary parent contracts without lowering the
    /// trait's Product `Calling` ABI headers in target-neutral Build
    /// compilation, where target `FixedLayout` plans do not exist yet.
    pub(in crate::read) fn designated_service(
        &mut self,
        caller: MachineId,
        scope: AppliedTraitScope<'t>,
    ) -> Checked<ServiceId> {
        self.service_with_parent_contract(caller, scope, false)
    }

    fn service_with_parent_contract(
        &mut self,
        caller: MachineId,
        scope: AppliedTraitScope<'t>,
        require_calling_contract: bool,
    ) -> Checked<ServiceId> {
        let defect = |reason| foreign(caller, reason);
        if !scope.declaration.is_boundary {
            return Err(defect("ordinary trait cannot declare a service identity"));
        }
        let existing = self.services.iter().find_map(|(service, (known, _))| {
            known
                .same_application(self.typed, &scope)
                .then_some(service)
        });
        if let Some(service) = existing {
            if require_calling_contract {
                self.require_boundary_parent_contract(caller, &scope)?;
            }
            return Ok(service);
        }
        if self.resolving_services.contains(&scope.declaration.symbol) {
            return Err(crate::reject(
                caller,
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::MachineEntry),
                "cyclic applied service parent declarations",
            ));
        }
        if scope.portable_application_identity(self.typed).is_none() {
            return Err(defect("service has no complete exact application identity"));
        }
        self.resolving_services.push(scope.declaration.symbol);
        let parents: Checked<Vec<ServiceId>> = (|| {
            let declared = scope.parent_scopes(self.typed).map_err(defect)?;
            let mut services = Vec::new();
            let mut has_ordinary_parent = false;
            for parent in declared {
                if parent.declaration.is_boundary {
                    services.push(self.service_with_parent_contract(
                        caller,
                        parent,
                        require_calling_contract,
                    )?);
                } else {
                    has_ordinary_parent = true;
                }
            }
            if has_ordinary_parent {
                if require_calling_contract {
                    self.require_boundary_parent_contract(caller, &scope)?;
                } else {
                    Self::check_boundary_parents(self.typed, caller, &scope)?;
                }
            }
            Ok(services)
        })();
        self.resolving_services.pop();
        let mut parents = parents?;
        parents.sort_unstable();
        parents.dedup();
        // Service lineage retains the exact application as metadata. Contract
        // readers separately admit the source headers they actually check.
        Ok(self.services.push((scope, parents)))
    }

    pub(super) fn applied_source_service(
        &mut self,
        caller: MachineId,
        source: ServiceReachId,
    ) -> Checked<ServiceId> {
        let typed = self.typed;
        let Some(scope) = typed.service_reach_scope(source) else {
            let Some(row) = typed.service_reaches.definition(source) else {
                return Err(foreign(caller, "service reach row is absent"));
            };
            if row.application.is_some() {
                return Err(foreign(
                    caller,
                    format!(
                        "boundary service `{}` lost its complete declared application",
                        row.name.as_str()
                    ),
                ));
            }
            let Some(declaration) = typed.trait_definition_by_symbol(row.symbol) else {
                return Err(foreign(
                    caller,
                    "service reach row has no trait declaration",
                ));
            };
            if !declaration.is_boundary {
                return Err(foreign(
                    caller,
                    "service reach row does not name a boundary trait",
                ));
            }
            return Err(crate::reject(
                caller,
                self.declared_at(row.symbol),
                format!(
                    "boundary service `{}` is parameterized and requires explicit static \
                     arguments in an effect row",
                    row.name.as_str()
                ),
            ));
        };
        self.service(caller, scope)
    }

    pub(in crate::read) fn declared_service(
        &mut self,
        caller: MachineId,
        owner: &'t crate::source_state::trait_definition::TraitDefinition,
    ) -> Checked<ServiceId> {
        let scope = AppliedTraitScope::new(
            self.typed,
            owner,
            TraitApplicationArguments {
                lexical_owner: owner.symbol,
                enclosing_data_applications: &[],
                arguments: &[],
                lifetimes: &[],
            },
        )
        .ok_or_else(|| {
            foreign(
                caller,
                "boundary service needs its complete applied declaration",
            )
        })?;
        self.service(caller, scope)
    }

    pub(in crate::read) fn reach_ceiling(
        &mut self,
        caller: MachineId,
        owner: symbols::SymbolHandle,
        row: ServiceReachRowId,
    ) -> Checked<crate::Ceiling> {
        let Some(sources) =
            crate::publication::reach::authored_source_ceiling(self.typed, caller, owner, row)?
        else {
            return Ok(crate::Ceiling::Inferred);
        };
        // A generic machine read at a call's type arguments publishes its
        // row at those arguments: `forward::<field::Value>` reaches
        // `Identity<field::Value>`, not `Identity<forward::Value>`
        // (wiki/spec/language/effects.md#boundary-services-with-parameters).
        // The application's bindings are the innermost source frame.
        let arguments = self
            .source_scope
            .substitutions
            .iter()
            .copied()
            .filter(|(binder, _)| {
                self.typed
                    .declaration_type_parameters(owner)
                    .iter()
                    .any(|parameter| parameter.symbol == *binder)
            })
            .collect::<Vec<_>>();
        let mut services = Vec::with_capacity(sources.len());
        for source in sources {
            if arguments.is_empty() {
                services.push(self.applied_source_service(caller, source)?);
                continue;
            }
            let typed = self.typed;
            // Each enclosing frame closes the actuals the frame inside it
            // wrote: `relay::<forward::Value, Other>` read inside
            // `forward::<field::Value>` reaches `Identity<field::Value>`.
            let mut scope = typed
                .service_reach_scope(source)
                .and_then(|scope| scope.under_invocation(typed, owner, owner, &arguments, &[]));
            let mut frame = self.source_scope.parent.as_deref();
            while let Some(current) = frame {
                if let Some((binder, actual)) = current.substitutions.first() {
                    // The frame binds its declaration's parameters to
                    // actuals written in the declaration that called it.
                    let declaration = typed.symbols.get(*binder).parent;
                    let written = typed.type_reference_table.operand_lifetime_owner(*actual);
                    let written = if written.is_valid() {
                        written
                    } else {
                        declaration
                    };
                    scope = scope.and_then(|scope| {
                        scope.under_invocation(
                            typed,
                            declaration,
                            written,
                            &current.substitutions,
                            &[],
                        )
                    });
                }
                frame = current.parent.as_deref();
            }
            let scope = scope.ok_or_else(|| {
                foreign(
                    caller,
                    "applied service reach lost its call's type arguments",
                )
            })?;
            let service = self.service(caller, scope)?;
            if !self
                .applied_reach
                .iter()
                .any(|row| row.0 == caller && row.1 == source)
            {
                self.applied_reach.push((caller, source, service));
            }
            services.push(service);
        }
        services.sort_unstable();
        services.dedup();
        Ok(crate::Ceiling::Authored(services))
    }

    /// Prepare each selected callable and its binder ceiling in the same
    /// catalog as the executable body. An unused binding needs its own
    /// checked declaration but contributes no call or service reach.
    pub(crate) fn application_binders(
        &mut self,
        owner: MachineId,
    ) -> Checked<crate::declare::BinderReach> {
        let symbol = self.machine_symbol(owner)?;
        self.application_binders_for(owner, symbol)
    }

    /// A callable passed to a bodyless operation needs its checked body too.
    /// The context locates diagnostics; the selected declaration owns the binders.
    pub(in crate::read) fn application_binders_for(
        &mut self,
        owner: MachineId,
        symbol: symbols::SymbolHandle,
    ) -> Checked<crate::declare::BinderReach> {
        use crate::source_state::static_applications::StaticMachineBindingValue;

        let typed = self.typed;
        let defect = |what| foreign(owner, what);
        let Some(instantiation) = typed.machine_instantiation(symbol).map_err(defect)? else {
            return Ok(Vec::new());
        };
        let bindings = typed
            .expression_table
            .static_machine_application_bindings(instantiation.binding_application());
        let mut bounds = Vec::new();
        for binding in bindings {
            let StaticMachineBindingValue::Machine(argument) = &binding.value else {
                continue;
            };
            let contract = typed
                .retained_static_machine_contract(binding.parameter)
                .ok_or_else(|| defect("a static callback binding has no source requirement"))?;
            let signature = contract.signature();
            let bound =
                match self.reach_ceiling(owner, signature.symbol, signature.service_reach_row)? {
                    crate::Ceiling::Inferred => None,
                    crate::Ceiling::Authored(bound) => Some(bound),
                };
            let selected = typed
                .machine_by_symbol(argument.symbol)
                .or_else(|| {
                    typed
                        .unique_machine_by_entry_state_symbol(argument.symbol)
                        .map(|(machine, _)| machine)
                })
                .ok_or_else(|| defect("a static callback binding has no exact selected machine"))?;
            if typed.machine_callable_parameters(selected).is_empty() {
                if let Some((declaring_trait, _)) = typed.trait_machine_signature(signature.symbol)
                    && declaring_trait.is_boundary
                {
                    self.provider(selected.symbol, declaring_trait.symbol, signature.symbol)?;
                } else {
                    self.machine(selected.symbol)?;
                }
            }
            bounds.push((binding.parameter, bound));
        }
        Ok(bounds)
    }

    /// What a header says about synchronous entry: its `invokes` rows as
    /// the requirement identities they name. `bodyless` is a requirement,
    /// boundary or not.
    ///
    /// effects.md, "Direct synchronous invocation": on a checked body an
    /// omitted clause means "Infer and publish its entries" and a written
    /// one bounds them; on a bodyless requirement omission is "No
    /// synchronous entry", an empty written row. "A row names a parameter
    /// path or a requirement identity." A parameter path stands for the
    /// binding a call supplies, so charging a caller for it needs the
    /// actual substituted at each call. The complete SourceEnvelope retains
    /// that origin while this signature row records only service entries.
    pub(in crate::read) fn entry_ceiling(
        &mut self,
        caller: MachineId,
        rows: arena::RootRows<'_, crate::source_state::signature::AuthoredInvocation>,
        parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
        bodyless: bool,
    ) -> Checked<crate::Ceiling> {
        use crate::source_state::signature::AuthoredInvocationTarget as Named;
        if rows.is_empty() && !bodyless {
            return Ok(crate::Ceiling::Inferred);
        }
        let mut entries = Vec::with_capacity(rows.len());
        for row in rows {
            match row.target {
                Named::AppliedService(service) => {
                    entries.push(self.applied_source_service(caller, service)?);
                }
                Named::Service(symbol) => {
                    let source = self
                        .typed
                        .service_reaches
                        .id_for_symbol(symbol)
                        .ok_or_else(|| {
                            unavailable(
                                caller,
                                "the named effect does not select a boundary service",
                            )
                        })?;
                    entries.push(self.applied_source_service(caller, source)?);
                }
                Named::Parameter { ordinal, symbol }
                    if symbol.is_valid()
                        && parameters
                            .get(ordinal as usize)
                            .is_some_and(|formal| formal.symbol == symbol) =>
                {
                    // The full envelope retains this exact formal origin;
                    // this header row is only its service projection.
                }
                Named::Parameter { .. } => {
                    return Err(foreign(caller, "invokes has no exact formal origin"));
                }
                // "A row names a parameter path or a requirement identity",
                // and typing found that nothing the row's source can see
                // has its name, so it names neither in every program. A
                // row whose name something visible has may name one where
                // typing does not follow it yet.
                Named::Undeclared => {
                    return Err(crate::reject(
                        caller,
                        crate::SourceOrigin::of(row.source_span),
                        format!(
                            "`invokes {}` names no parameter and no requirement: a name no declaration visible \
                             here has is an error wherever it appears",
                            row.name.as_str()
                        ),
                    ));
                }
                Named::Unresolved => {
                    return Err(refuse_at(
                        caller,
                        Unserved::Typing(
                            "invokes naming a declaration typing does not select as a requirement",
                        ),
                    ));
                }
            }
        }
        entries.sort_unstable();
        entries.dedup();
        Ok(crate::Ceiling::Authored(entries))
    }

    /// Notes that a Build selection awaits a provider for `service`.
    pub(in crate::read) fn awaits(&mut self, service: ServiceId) {
        if !self.readiness.contains(&service) {
            self.readiness.push(service);
        }
    }

    /// The trait that declares each awaited requirement, by its exact
    /// owner's identity, interned in `module`. The provider the Build host
    /// later installs is matched on this identity and on the application
    /// identity of the service row, so both are the ones a provider's own
    /// module states for the same declarations.
    pub(crate) fn publish_readiness(
        &self,
        caller: MachineId,
        module: &mut TerminalModule,
    ) -> Checked<Vec<(ServiceId, terminal_psi::NominalDeclarationIdentity)>> {
        if self.readiness.is_empty() {
            return Ok(Vec::new());
        }
        let sources = self
            .typed
            .symbols
            .toolchain_source_identities()
            .map_err(|_| {
                foreign(
                    caller,
                    "an awaited requirement has a toolchain source with no exact identity",
                )
            })?;
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let rows = self
            .readiness
            .iter()
            .map(|service| {
                let (scope, _) = self
                    .services
                    .get(*service)
                    .ok_or("an awaited requirement lost its service row")?;
                crate::declare::nominal(
                    self.typed,
                    sources,
                    scope.declaration.symbol,
                    &mut identities,
                )
                .map(|identity| {
                    (
                        *service,
                        terminal_psi::NominalDeclarationIdentity::new(identity),
                    )
                })
            })
            .collect::<Result<Vec<_>, &'static str>>();
        module.identities = identities.build();
        rows.map_err(|reason| foreign(caller, reason))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::data::{TypeParameter, TypeParameterKind};
    use crate::source_state::trait_definition::TraitDefinition;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Violation};

    #[test]
    fn applied_source_service_classifies_handoff_defects_and_bare_parameterized_services() {
        let mut symbols = SymbolTableBuilder::new();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = symbols.insert_children(
            root,
            [
                (SymbolKind::Trait, SymbolNameRef::Static("Plain")),
                (SymbolKind::Trait, SymbolNameRef::Static("Ordinary")),
                (SymbolKind::Trait, SymbolNameRef::Static("Sensor")),
                (SymbolKind::TypeParameter, SymbolNameRef::Static("T")),
            ],
        );
        let plain_sym = children.handle_at(0);
        let ordinary_sym = children.handle_at(1);
        let sensor_sym = children.handle_at(2);
        let param_sym = children.handle_at(3);

        let mut typed = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let sensor_params = typed.data_type_parameters.insert_many([TypeParameter {
            symbol: param_sym,
            name: "T".into(),
            kind: TypeParameterKind::Type,
            bounds: Default::default(),
        }]);
        typed.push_trait_definition(TraitDefinition {
            symbol: plain_sym,
            name: "Plain".into(),
            is_boundary: true,
            ..Default::default()
        });
        typed.push_trait_definition(TraitDefinition {
            symbol: ordinary_sym,
            name: "Ordinary".into(),
            is_boundary: false,
            ..Default::default()
        });
        typed.push_trait_definition(TraitDefinition {
            symbol: sensor_sym,
            name: "Sensor".into(),
            is_boundary: true,
            type_parameters: sensor_params,
            ..Default::default()
        });
        let plain_reach = typed.service_reaches.intern(plain_sym, "Plain");
        let ordinary_reach = typed.service_reaches.intern(ordinary_sym, "Ordinary");
        let bare_sensor_reach = typed.service_reaches.intern(sensor_sym, "Sensor");

        let caller = MachineId::new(1).expect("1 is nonzero");
        let mut program = Program::new(&typed, false);

        // Positive twin: plain boundary service resolves cleanly.
        assert!(program.applied_source_service(caller, plain_reach).is_ok());

        // Broken handoffs: absent ServiceReachId and non-boundary trait -> ForeignIdentity.
        assert_eq!(
            program
                .applied_source_service(caller, ServiceReachId::default())
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            program
                .applied_source_service(caller, ordinary_reach)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // Bare parameterized boundary trait in an effect row -> Violation.
        assert_eq!(
            program
                .applied_source_service(caller, bare_sensor_reach)
                .unwrap_err()
                .reason,
            Violation
        );
    }
}
