// Settles Terminal boundary-application demands against retained native bindings and selected provider plans.

use diagnostics::Diagnostic;

pub struct BoundaryApplicationSettlement<'input> {
    pub selected_provider_plans: &'input build_providers::selections::SelectedProviderPlanFacts,
    pub selected_provider_provenance:
        Vec<provider_admission::CompilerIntrinsicPlanProvenance<'input>>,
    pub calling_applications: Vec<calling_conventions::BoundaryCallingApplication>, // Unique per calling ABI identity when native bindings are present.
}

impl BoundaryApplicationSettlement<'_> {
    pub fn settle(
        &self,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        scope: &crate::NativeExecutionScope,
    ) -> Result<boundary_applications::TerminalBoundaryApplicationCoverage, Vec<Diagnostic>> {
        settle(
            artifact,
            self.selected_provider_plans,
            &self.selected_provider_provenance,
            &self.calling_applications,
            &native_binding_admission::RetainedNativeBindings::default(),
            None,
            scope,
        )
    }
}

pub fn settle(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    provenance: &[provider_admission::CompilerIntrinsicPlanProvenance<'_>],
    calling: &[calling_conventions::BoundaryCallingApplication],
    native_bindings: &native_binding_admission::RetainedNativeBindings,
    profile: Option<target::TargetProfile>,
    scope: &crate::NativeExecutionScope,
) -> Result<boundary_applications::TerminalBoundaryApplicationCoverage, Vec<Diagnostic>> {
    let demands = scope.reach().boundary_application_demands();
    demands
        .validate_for_terminal(artifact.manifest().semantic())
        .map_err(|message| {
            vec![
                Diagnostic::error(message)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
            ]
        })?;
    let provenance = provenance
        .iter()
        .map(
            |row| provider_correspondence::CompilerIntrinsicPlanProvenance {
                plan: row.plan,
                semantic_schema: row.semantic_schema,
                row_executions: row.row_executions,
            },
        )
        .collect::<Vec<_>>();
    let module = artifact.semantic_module();
    // When no native bindings were admitted, every demand goes straight to
    // provider correspondence without splitting the demand list.
    let native_realizations = if native_bindings.rows.is_empty() {
        let provider_realizations = provider_correspondence::select_boundary_applications(
            &provenance,
            selected,
            module,
            demands,
        )?;
        provider_realizations.rows().to_vec()
    } else {
        let mut native_by_state: Vec<(&str, usize)> = Vec::new();
        let mut native_invocation_local: Vec<usize> = Vec::new();
        for (position, row) in native_bindings.rows.iter().enumerate() {
            let Some(state) = module
                .boundary_machine(row.boundary)
                .and_then(|boundary| boundary.declaration.as_ref())
                .map(|declaration| declaration.source.state.identity())
            else {
                continue;
            };
            if module.identities.is_invocation_local(state) {
                native_invocation_local.push(position);
            } else if let Some(text) = module
                .identities
                .text(state)
                .filter(|text| !text.is_empty())
            {
                native_by_state.push((text, position));
            }
        }
        if native_by_state.len() > 1 && !native_by_state.is_sorted_by_key(|&(text, _)| text) {
            native_by_state.sort_unstable_by_key(|&(text, _)| text);
        }
        let mut calling_by_abi: Vec<(&semantic_vocabulary::CallingAbiIdentity, usize)> = calling
            .iter()
            .enumerate()
            .map(|(position, application)| (&application.abi, position))
            .collect();
        if calling_by_abi.len() > 1 && !calling_by_abi.is_sorted_by_key(|&(abi, _)| abi) {
            calling_by_abi.sort_unstable_by_key(|&(abi, _)| abi);
        }
        let mut provider_demands = Vec::new();
        let mut native_realizations = Vec::new();
        for demand in demands.rows() {
            let demand_decl = demand.requirement().declaration();
            let first_row = if module
                .identities
                .is_invocation_local(demand_decl.identity())
            {
                let mut matches = native_invocation_local
                    .iter()
                    .map(|&position| &native_bindings.rows[position])
                    .filter(|row| {
                        module
                            .boundary_machine(row.boundary)
                            .and_then(|boundary| boundary.declaration.as_ref())
                            .is_some_and(|declaration| {
                                declaration.source.state.same_identity_as(
                                    &module.identities,
                                    demand_decl,
                                    &module.identities,
                                )
                            })
                    });
                let first = matches.next();
                if matches.next().is_some() {
                    return Err(vec![
                        Diagnostic::error("native boundary application has competing receipts")
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::NativeProposalInvalid,
                            ),
                    ]);
                }
                first
            } else if let Some(demand_text) = module
                .identities
                .text(demand_decl.identity())
                .filter(|text| !text.is_empty())
            {
                let start = native_by_state.partition_point(|&(text, _)| text < demand_text);
                let mut matches = native_by_state[start..]
                    .iter()
                    .take_while(|&&(text, _)| text == demand_text)
                    .map(|&(_, position)| &native_bindings.rows[position]);
                let first = matches.next();
                if matches.next().is_some() {
                    return Err(vec![
                        Diagnostic::error("native boundary application has competing receipts")
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::NativeProposalInvalid,
                            ),
                    ]);
                }
                first
            } else {
                None
            };
            let Some(row) = first_row else {
                provider_demands.push(demand.clone());
                continue;
            };
            // Native bindings supply a concrete ABI realization directly, so
            // any unapplied type/value arguments mean the demand was not fully
            // specialized before settlement.
            if !matches!(
                demand.application(),
                terminal_psi::BoundaryApplication::Empty
            ) {
                return Err(vec![
                    Diagnostic::error(
                        "native binding application needs its complete applied requirement",
                    )
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                ]);
            }
            let abi =
                module
                    .calling_abi_identity(row.boundary)
                    .map_err(|reason| {
                        vec![Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::NativeRefusalKind::NativeProposalInvalid,
                        )]
                    })?;
            let abi_start = calling_by_abi.partition_point(|&(candidate, _)| candidate < &abi);
            let mut applications = calling_by_abi[abi_start..]
                .iter()
                .take_while(|&&(candidate, _)| candidate == &abi)
                .map(|&(_, position)| &calling[position]);
            let application = applications
                .next()
                .filter(|_| applications.next().is_none())
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error(
                            "native boundary application has no unique calling application",
                        )
                        .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                    ]
                })?;
            let profile = profile.ok_or_else(|| {
                vec![
                    Diagnostic::error("native boundary application has no target")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                ]
            })?;
            let execution = native_binding_admission::validate_native_binding_execution(
                row,
                native_bindings,
                module,
                profile,
                application,
            )
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
                ]
            })?;
            native_realizations.push(
                boundary_applications::BoundaryApplicationRealizationCompanion::native_binding(
                    demand.terminal_operation(),
                    execution.receipt(),
                    execution.contract(),
                    execution.calling(),
                )
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::NativeRefusalKind::NativeProposalInvalid,
                        ),
                    ]
                })?,
            );
        }
        let provider_demands = terminal_psi::TerminalBoundaryApplicationDemands::new(
            demands.terminal_psi(),
            provider_demands,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
            ]
        })?;
        let provider_realizations = provider_correspondence::select_boundary_applications(
            &provenance,
            selected,
            module,
            &provider_demands,
        )?;
        native_realizations.extend_from_slice(provider_realizations.rows());
        native_realizations
    };
    let realizations = boundary_applications::TerminalBoundaryApplicationRealizations::new(
        demands,
        native_realizations,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
        ]
    })?;
    let opaque_applications = project_opaque_applications(calling, artifact.semantic_module())
        .map_err(|message| {
            vec![
                Diagnostic::error(message)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
            ]
        })?;
    boundary_applications::TerminalBoundaryApplicationCoverage::new(demands.clone(), realizations)
        .map_err(|message| {
            vec![
                Diagnostic::error(message)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
            ]
        })
        .map(|coverage| coverage.with_opaque_applications(opaque_applications))
}

fn project_opaque_applications(
    calling_applications: &[calling_conventions::BoundaryCallingApplication],
    module: &terminal_psi::TerminalModule,
) -> Result<boundary_applications::BoundaryOpaqueRepresentationApplications, &'static str> {
    let rows = calling_applications
    .iter()
    .flat_map(|application| {
        application.opaque_applications.iter().map(|use_| {
            module
                .identities
                .index_of(&application.requirement_identity)
                .ok_or(
                    "boundary opaque application names a requirement absent from the module identity table",
                )
                .map(|requirement_identity| {
                    boundary_applications::BoundaryOpaqueRepresentationApplication {
                        abi: application.abi.clone(),
                        requirement_identity,
                        shape_root: use_.shape_root,
                        application_report_fingerprint: use_.application_report_fingerprint,
                        selected_application_commitment: use_
                            .selected_application_commitment,
                    }
                })
        })
    })
    .collect::<Result<_, _>>()?;
    boundary_applications::BoundaryOpaqueRepresentationApplications::new(rows)
}
