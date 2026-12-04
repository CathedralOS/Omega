//! Admit the exact provider records chosen by source policy. No candidate
//! body, schema application or declaration is inferred from a name.

use crate::source_state::provider_declarations::ProviderPlanningContext;
use crate::source_state::service_declarations::projection;
use crate::source_state::trait_definition::AppliedTraitScope;
use semantic_vocabulary::MachineId;
use terminal_check_tables::Checked;

use crate::declare::provider_selections::{
    ProviderSelections, ProviderUse, SourceProviderSelection, SourceProviderSelections,
};
use crate::read::Program;
use lowered_source_publication::provider_selections::ProviderSchemaInput;

impl<'source> Program<'source> {
    /// Record each boundary requirement that every Build selection in this
    /// compilation supplies with one unique fused provider machine. Any
    /// requirement with differing per-target providers or an independently
    /// composed provider is marked `None` so contract clauses never unfold an
    /// ambiguous or replaceable body.
    pub(crate) fn index_selected_boundary_providers(&mut self, selected: ProviderSelections<'_>) {
        let typed = self.typed;
        if !std::ptr::eq(typed, selected.source) {
            return;
        }
        let mut record = |requirement: symbols::SymbolHandle,
                          realization: Option<symbols::SymbolHandle>| {
            let key = (requirement.arena_index(), requirement.generation());
            self.selected_boundary_providers
                .entry(key)
                .and_modify(|existing| {
                    if *existing != realization {
                        *existing = None;
                    }
                })
                .or_insert(realization);
        };
        for choice in selected.choices {
            let ProviderUse::Selection {
                composition_mode, ..
            } = &choice.use_as
            else {
                continue;
            };
            let fused =
                *composition_mode == semantic_vocabulary::source_selections::CompositionMode::Fused;
            if !typed.symbols.symbols().nodes().is_valid(choice.provider) {
                continue;
            }
            let provider = typed.implementation_value_head(choice.provider);
            let Some(declaration) = typed.conformance_by_symbol(provider) else {
                continue;
            };
            let non_generic = choice.provider_application.is_none()
                && declaration.type_parameters.is_empty()
                && declaration.lifetime_parameters.is_empty();
            match &choice.schema {
                ProviderSchemaInput::BoundaryOperator(slot_symbol)
                | ProviderSchemaInput::BoundaryRequirement(slot_symbol) => {
                    let realized = (fused && non_generic)
                        .then(|| {
                            crate::source_state::trait_definition::Supply {
                                slot: *slot_symbol,
                                provider,
                            }
                            .realization(typed, *slot_symbol)
                            .ok()
                            .map(|machine| machine.symbol)
                        })
                        .flatten();
                    record(*slot_symbol, realized);
                }
                ProviderSchemaInput::BoundaryTrait(schema) => {
                    let Some(scope) = schema.scope(typed) else {
                        continue;
                    };
                    let Ok(inherited_scopes) = projection::inherited_scopes(typed, scope) else {
                        continue;
                    };
                    for inherited in inherited_scopes {
                        if !inherited.declaration.is_boundary {
                            continue;
                        }
                        for requirement in typed.trait_machine_signatures(inherited.declaration) {
                            let realized = (fused && non_generic)
                                .then(|| {
                                    crate::source_state::trait_definition::Supply {
                                        slot: inherited.declaration.symbol,
                                        provider,
                                    }
                                    .realization(typed, requirement.symbol)
                                    .ok()
                                    .map(|machine| machine.symbol)
                                })
                                .flatten();
                            record(requirement.symbol, realized);
                        }
                    }
                }
            }
        }
    }

    pub(crate) fn prepare_provider_selections(
        &mut self,
        context: MachineId,
        selected: ProviderSelections<'_>,
    ) -> Checked<SourceProviderSelections<'source>> {
        let typed = self.typed;
        if !std::ptr::eq(typed, selected.source) {
            return Err(crate::read::unavailable(
                context,
                "provider choices belong to another frozen source owner",
            ));
        }
        let mut prepared = SourceProviderSelections {
            source: typed,
            rows: Vec::new(),
        };
        let symbol_key =
            |symbol: symbols::SymbolHandle| (symbol.arena_index(), symbol.generation());
        let supply_key = |row: &crate::SuppliedRequirement| {
            (
                symbol_key(row.provider),
                symbol_key(row.requirement),
                row.machine,
            )
        };
        let mut supplied_keys = self
            .supplied
            .iter()
            .map(supply_key)
            .collect::<std::collections::BTreeSet<_>>();
        for selected in selected.choices {
            if matches!(&selected.use_as, ProviderUse::Selection { target, .. } if target.is_empty())
                || !typed.symbols.symbols().nodes().is_valid(selected.provider)
            {
                return Err(crate::read::unavailable(
                    context,
                    "provider choice has a missing target or stale declaration",
                ));
            }
            let provider = typed.implementation_value_head(selected.provider);
            let declaration = typed.conformance_by_symbol(provider).ok_or_else(|| {
                crate::read::unavailable(
                    context,
                    "selected provider is not a complete named implementation record",
                )
            })?;
            let (provider_scope, provider_application, implementation_record) =
                if let Some(application) = selected.provider_application {
                    if !typed.product_operand_applications.is_valid(application) {
                        return Err(crate::read::unavailable(
                            context,
                            "provider choice has a stale complete static application",
                        ));
                    }
                    let actual = typed.product_operand_applications.get(application);
                    if actual.role
                        != Some(crate::declaration_selection::ProductOperandRole::Provider)
                    {
                        return Err(crate::read::unavailable(
                            context,
                            "provider choice application has a different source operand role",
                        ));
                    }
                    let implementation = actual.implementation.as_ref().ok_or_else(|| {
                        crate::read::unavailable(
                            context,
                            "provider choice application has no exact closed implementation record",
                        )
                    })?;
                    if implementation.declaration != provider {
                        return Err(crate::read::unavailable(
                            context,
                            "provider choice application selects another declaration",
                        ));
                    }
                    let provider_scope =
                        implementation.trait_scope.scope(typed).ok_or_else(|| {
                            crate::read::unavailable(
                                context,
                                "provider choice lost its actual closed implementation namespace",
                            )
                        })?;
                    let identity = typed
                        .product_operand_application_identity(application)
                        .map_err(|reason| crate::read::unavailable(context, reason))?
                        .filter(|identity| !identity.is_empty())
                        .ok_or_else(|| {
                            crate::read::unavailable(
                                context,
                                "provider choice has no complete portable static record identity",
                            )
                        })?;
                    (provider_scope, Some(identity), Some(implementation))
                } else {
                    if !declaration.type_parameters.is_empty()
                        || !declaration.lifetime_parameters.is_empty()
                    {
                        return Err(crate::read::unavailable(
                            context,
                            "selected provider requires its complete static application namespace",
                        ));
                    }
                    (
                        AppliedTraitScope::from_conformance(typed, declaration).ok_or_else(
                            || {
                                crate::read::unavailable(
                                    context,
                                    "provider has no complete declared schema application",
                                )
                            },
                        )?,
                        None,
                        None,
                    )
                };
            let scope = match &selected.schema {
                ProviderSchemaInput::BoundaryTrait(schema) => {
                    schema.scope(typed).ok_or_else(|| {
                        crate::read::unavailable(
                            context,
                            "provider choice lost its complete schema application",
                        )
                    })?
                }
                ProviderSchemaInput::BoundaryOperator(slot_symbol)
                | ProviderSchemaInput::BoundaryRequirement(slot_symbol) => {
                    let slot_symbol = *slot_symbol;
                    let is_operator =
                        matches!(&selected.schema, ProviderSchemaInput::BoundaryOperator(_));
                    let projected = if is_operator {
                        projection::from_boundary_token(
                            ProviderPlanningContext::new(typed, self.purpose),
                            slot_symbol,
                        )
                        .map_err(|diagnostic| {
                            crate::read::unavailable(context, diagnostic.message)
                        })?
                    } else {
                        let requirement =
                            typed.machine_by_symbol(slot_symbol).ok_or_else(|| {
                                crate::read::unavailable(
                                    context,
                                    "provider choice lost its standalone boundary requirement",
                                )
                            })?;
                        projection::from_typed_boundary_requirement(
                            ProviderPlanningContext::new(typed, self.purpose),
                            requirement,
                        )
                        .map_err(|diagnostic| {
                            crate::read::unavailable(context, diagnostic.message)
                        })?
                    };
                    projected.validate_correspondence().map_err(|diagnostic| {
                        crate::read::unavailable(context, diagnostic.message)
                    })?;
                    let application = projected
                        .declaration
                        .root_application_identity()
                        .ok_or_else(|| {
                            crate::read::unavailable(
                                context,
                                "provider schema has no canonical complete application identity",
                            )
                        })?
                        .to_owned();
                    let supply = crate::source_state::trait_definition::Supply {
                        slot: slot_symbol,
                        provider,
                    };
                    let realization = supply
                        .realization(typed, slot_symbol)
                        .map_err(|reason| crate::read::unavailable(context, reason))?;
                    let declaring = typed
                        .boundary_token_requirement(slot_symbol)
                        .map_or(slot_symbol, |(owner, _)| owner.symbol);
                    let machine = self.provider(realization.symbol, declaring, slot_symbol)?;
                    if !self
                        .fixed_contracts
                        .contains(&crate::read::FixedContract::Interface(machine))
                    {
                        self.fixed_contracts
                            .push(crate::read::FixedContract::Interface(machine));
                    }
                    let (boundary, boundary_signature) = self
                        .read_boundary_declaration(context, slot_symbol)?
                        .ok_or_else(|| {
                            crate::read::unavailable(
                                context,
                                "boundary operator or requirement lost its exact declaration",
                            )
                        })?;
                    let boundary_row = self.boundaries.row(boundary).ok_or_else(|| {
                        crate::read::unavailable(
                            context,
                            "boundary operator or requirement lost its lowered header",
                        )
                    })?;
                    let source_requirement = boundary_row.declaration.callable.clone();
                    let boundary_envelope =
                        crate::callables::static_contracts::StaticSourceEnvelope {
                            service_reach:
                                crate::callables::static_contracts::SourceServiceCeiling::Closed(
                                    boundary_row.envelope.service_reach.clone(),
                                ),
                            invocations: boundary_row.envelope.invocations.clone(),
                            suspends: boundary_row.envelope.suspends,
                            blocks: boundary_row.envelope.blocks,
                            termination: boundary_row.envelope.termination.clone(),
                        };
                    let realization_machine =
                        typed.machine_by_symbol(realization.symbol).ok_or_else(|| {
                            crate::read::unavailable(
                                context,
                                "provider realization lost its machine declaration",
                            )
                        })?;
                    let source_candidate = typed
                        .machine_callable_identity_text(realization_machine)
                        .ok_or_else(|| {
                            crate::read::unavailable(
                                context,
                                "provider realization has no original callable identity",
                            )
                        })?;
                    let provider_identity_text = match &provider_application {
                        Some(identity) => identity.clone(),
                        None => typed
                            .normalized_hermetic_symbol_identity(provider)
                            .map_err(|reason| crate::read::unavailable(context, reason))?,
                    };
                    let already_recorded = self.static_contracts.conformances.iter().any(|row| {
                        row.declaration == provider
                            && row.requirement == slot_symbol
                            && row.provider.as_ref().is_some_and(|candidate| {
                                candidate.boundary == boundary
                                    && candidate.provider_identity == provider_identity_text
                            })
                    });
                    if !already_recorded {
                        self.static_contracts
                            .conformances
                            .push(crate::callables::static_contracts::SourceConformance {
                            declaration: provider,
                            requirement: slot_symbol,
                            application: application.clone(),
                            implementation:
                                crate::callables::static_contracts::SourceImplementation::Machine(
                                    machine,
                                ),
                            captured_scalars: Vec::new(),
                            signature: boundary_signature,
                            envelope: boundary_envelope,
                            provider: Some(
                                terminal_check_tables::contracts::StaticProviderCandidate {
                                    boundary,
                                    declaration: provider,
                                    provider_identity: provider_identity_text.clone(),
                                    source_requirement,
                                    source_candidate,
                                    package: typed
                                        .symbols
                                        .symbol_package_identity(realization.symbol),
                                },
                            ),
                        });
                    }
                    let row = crate::SuppliedRequirement {
                        provider,
                        requirement: slot_symbol,
                        machine,
                    };
                    if supplied_keys.insert(supply_key(&row)) {
                        self.supplied.push(row);
                    }
                    prepared.rows.push(SourceProviderSelection {
                        use_as: selected.use_as.clone(),
                        members: Vec::new(),
                        schema_declaration: typed
                            .normalized_hermetic_symbol_identity(slot_symbol)
                            .map_err(|reason| crate::read::unavailable(context, reason))?,
                        schema_application: application,
                        surface: projected.declaration,
                        provider_declaration: provider,
                        provider_identity: provider_identity_text,
                        provider_application,
                        provider_package: typed.symbols.symbol_package_identity(provider),
                        provider_custody:
                            crate::publication::selection_questions::declaration_custody(
                                typed, provider,
                            )
                            .map_err(|reason| {
                                crate::read::unavailable(context, reason.to_string())
                            })?,
                    });
                    self.admitted_declarations.include(provider);
                    self.admitted_declarations.include(slot_symbol);
                    continue;
                }
            };
            let supplied = provider_scope
                .declaring_scope(typed, scope.declaration.symbol)
                .ok_or_else(|| {
                    crate::read::unavailable(
                        context,
                        "provider does not declare the selected schema",
                    )
                })?;
            if !supplied.same_application(typed, &scope) {
                return Err(crate::read::unavailable(
                    context,
                    "provider supplies a different complete schema application",
                ));
            }
            // The shared reader forms the complete implementation and retains
            // every operation's actual refinement question and body root.
            if !self.applied_conformance_declaration(
                context,
                provider,
                implementation_record.zip(provider_application.as_deref()),
            )? {
                return Err(crate::read::unavailable(
                    context,
                    "provider choice has no exact implementation declaration",
                ));
            }
            let projected = projection::from_typed_application(
                ProviderPlanningContext::new(typed, self.purpose),
                scope.clone(),
            )
            .map_err(|diagnostic| crate::read::unavailable(context, diagnostic.message))?;
            projected
                .validate_correspondence()
                .map_err(|diagnostic| crate::read::unavailable(context, diagnostic.message))?;
            let application = scope
                .portable_application_identity(typed)
                .and_then(|identity| typed.type_identity_text(identity))
                .filter(|identity| !identity.is_empty())
                .ok_or_else(|| {
                    crate::read::unavailable(
                        context,
                        "provider schema has no canonical complete application identity",
                    )
                })?;
            if projected.declaration.root_application_identity() != Some(application.as_str()) {
                return Err(crate::read::unavailable(
                    context,
                    "provider schema projection changed its actual root application",
                ));
            }
            // The canonical conformance questions already retain each exact
            // receiving header and body. Publish those same supplies rather
            // than reading the choice again as a bare trait nomination.
            let questions = self
                .static_contracts
                .conformance_questions(provider, provider_application.as_deref())
                .ok_or_else(|| {
                    crate::read::unavailable(
                        context,
                        "provider lost its checked conformance questions",
                    )
                })?;
            let scope_boundary_owners = projection::inherited_scopes(typed, scope.clone())
                .map_err(|diagnostic| crate::read::unavailable(context, diagnostic.message))?
                .into_iter()
                .filter(|inherited| inherited.declaration.is_boundary)
                .map(|inherited| inherited.declaration.symbol)
                .collect::<Vec<_>>();
            let mut members = Vec::new();
            for question in questions {
                let (
                    Some(candidate),
                    crate::callables::static_contracts::SourceImplementation::Machine(machine),
                ) = (&question.provider, question.implementation)
                else {
                    continue;
                };
                if !projected.declaration.matches_receiving_application(
                    &candidate.source_requirement,
                    Some(&question.application),
                ) {
                    continue;
                }
                let boundary_row =
                    self.boundaries
                        .rows
                        .get(candidate.boundary)
                        .ok_or_else(|| {
                            crate::read::unavailable(
                                context,
                                "provider lost its exact receiving header",
                            )
                        })?;
                if !scope_boundary_owners.contains(&boundary_row.owner) {
                    continue;
                }
                let requirement = boundary_row.source;
                let row = crate::SuppliedRequirement {
                    provider,
                    requirement,
                    machine,
                };
                if supplied_keys.insert(supply_key(&row)) {
                    self.supplied.push(row);
                }
                if matches!(selected.use_as, ProviderUse::Export) {
                    members.push(terminal_psi::ProviderExportMember {
                        boundary: candidate.boundary,
                        machine,
                    });
                }
            }
            prepared.rows.push(SourceProviderSelection {
                use_as: selected.use_as.clone(),
                members,
                schema_declaration: typed
                    .normalized_hermetic_symbol_identity(scope.declaration.symbol)
                    .map_err(|reason| crate::read::unavailable(context, reason))?,
                schema_application: application,
                surface: projected.declaration,
                provider_declaration: provider,
                provider_identity: match &provider_application {
                    Some(identity) => identity.clone(),
                    None => typed
                        .normalized_hermetic_symbol_identity(provider)
                        .map_err(|reason| crate::read::unavailable(context, reason))?,
                },
                provider_application,
                provider_package: typed.symbols.symbol_package_identity(provider),
                provider_custody: crate::publication::selection_questions::declaration_custody(
                    typed, provider,
                )
                .map_err(|reason| crate::read::unavailable(context, reason.to_string()))?,
            });
            self.admitted_declarations.include(provider);
            self.admitted_declarations.include(scope.declaration.symbol);
        }
        Ok(prepared)
    }
}
