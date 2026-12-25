// Selects the program entry nominated by Build, retains its checked terminal
// signature and visible arrival parameters (`visible_parameters`), attaches
// evaluated semantic and physical calling plans (`calling_plans`), and binds
// the unique checked physical entry adapter for hosted and storage targets.
//
// An entry moves through three stages: `from_terminal` validates the entry
// machine's return shape and visible parameters against its target slot;
// `with_calling_plans` verifies target identity, requirement names, and
// recomputed commitments on the evaluated calling applications; and
// `bind_physical_adapter` resolves the single checked adapter machine that
// bridges physical arrival to the semantic entry (skipped for UEFI physical
// images, which arrive directly at the entry machine).
//
// Scope boundary: this module validates and binds the entry's checked contract,
// calling plans, and adapter identity. It does not synthesize entry bridge
// instructions or allocate registers; those belong to `entry-planning` in the
// allocation stage.

use diagnostics::Diagnostic;
mod calling_plans;
mod published;
mod visible_parameters;
pub use calling_plans::{ProgramEntryCallingPlanRequest, entry_calling_policy};
pub use published::PublishedEntryNomination;
pub(crate) use published::plan_published_entry_calling_conventions_with_analyses;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedProgramEntryCallingPlans {
    pub semantic_calling_application: calling_conventions::BoundaryCallingApplication, // Calling plan for the logical entry continuation.
    pub physical_calling_application: calling_conventions::BoundaryCallingApplication, // Calling plan for the raw OS/firmware arrival handoff.
    pub storage_entry: program_entry_contracts::SelectedProgramStorageEntryPlan, // Target storage contract joined to both applications.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedCompilerProgramEntry {
    signature: program_entry_contracts::SelectedProgramEntrySignature, // Checked machine identity, slot, result, and visible parameters.
    calling_plans: Option<SelectedProgramEntryCallingPlans>, // Populated by `with_calling_plans` once providers are settled.
    physical_adapter: Option<terminal_psi::PreparedNominalRoot>, // Checked adapter bridging physical arrival; `None` for direct UEFI entries.
}

impl SelectedCompilerProgramEntry {
    pub fn from_terminal(
        module: &terminal_psi::TerminalModule,
        machine: semantic_vocabulary::MachineId,
        slot: target::ProgramEntrySlotDeclaration,
    ) -> Result<Self, Vec<Diagnostic>> {
        let refuse = |reason: String| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
            ]
        };
        let body = module.machine(machine).ok_or_else(|| {
            refuse("the selected entry has no independently published machine".into())
        })?;
        let checked = body
            .declaration
            .as_ref()
            .ok_or_else(|| refuse("the selected entry has no checked declaration".into()))?;
        // UEFI physical images return an 8-byte status word directly to
        // firmware; hosted and storage entries return Unit because termination
        // goes through the host runtime or exit boundary.
        let result = if slot.schema == target::ProgramEntrySchema::UefiPhysicalImage {
            let terminal_psi::TerminalMachineResult::Structural(output) = &body.result else {
                return Err(refuse(
                    "the selected `uefi_x86_64::PhysicalEntry` must return EfiReturn in PreExitReturn"
                        .into(),
                ));
            };
            let geometry = calling_conventions::terminal_layout::NativeGeometry::new(
                &module.types.structural_types,
            )
            .map_err(|error| {
                refuse(format!(
                    "UEFI physical entry result has invalid type geometry: {error:?}"
                ))
            })?;
            let shape = geometry.shape(output.structural_type).map_err(|error| {
                refuse(format!(
                    "UEFI physical entry result has invalid geometry: {error:?}"
                ))
            })?;
            if shape.byte_size != 8 || shape.alignment != 8 {
                return Err(refuse(
                    "the selected UEFI physical entry return type must be one 8-byte x86-64 word"
                        .into(),
                ));
            }
            program_entry_contracts::ProgramEntryResultSignature::Value {
                normalized_type_identity: checked.result_type,
                value_shape: calling_conventions::ValueShape::integer(8, 8),
            }
        } else {
            if body.result != terminal_psi::TerminalMachineResult::Unit {
                return Err(refuse("the selected program entry must return Unit".into()));
            }
            program_entry_contracts::ProgramEntryResultSignature::Unit
        };
        let visible =
            visible_parameters::from_terminal(module, body, checked, slot).map_err(refuse)?;
        let declaration = module
            .identities
            .text(checked.machine.identity())
            .filter(|identity| !identity.is_empty())
            .ok_or_else(|| {
                refuse("the selected entry lost its nominal declaration identity".into())
            })?;
        let callable_text = module
            .identities
            .text(checked.callable)
            .filter(|identity| !identity.is_empty())
            .ok_or_else(|| refuse("selected entry lost its checked callable identity".into()))?;
        let (entry_callable, entry_result, entry_identities) = if visible.is_empty() {
            let mut compact_identities = terminal_psi::TerminalIdentityTableBuilder::default();
            let compact_callable = compact_identities.intern(callable_text);
            let compact_result = match result {
                program_entry_contracts::ProgramEntryResultSignature::Unit => {
                    program_entry_contracts::ProgramEntryResultSignature::Unit
                }
                program_entry_contracts::ProgramEntryResultSignature::Value {
                    normalized_type_identity,
                    value_shape,
                } => {
                    let result_text = module
                        .identities
                        .text(normalized_type_identity)
                        .filter(|identity| !identity.is_empty())
                        .ok_or_else(|| {
                            refuse("selected entry result lost its checked type identity".into())
                        })?;
                    program_entry_contracts::ProgramEntryResultSignature::Value {
                        normalized_type_identity: compact_identities.intern(result_text),
                        value_shape,
                    }
                }
            };
            (compact_callable, compact_result, compact_identities.build())
        } else {
            (checked.callable, result, module.identities.clone())
        };
        let signature =
            program_entry_contracts::SelectedProgramEntrySignature::from_checked_declaration_with_result(
                slot,
                declaration.to_owned(),
                declaration.to_owned(),
                module
                    .identities
                    .text(checked.state.identity())
                    .filter(|identity| !identity.is_empty())
                    .ok_or_else(|| refuse("selected entry lost its checked state identity".into()))?
                    .to_owned(),
                entry_callable,
                visible,
                entry_result,
                entry_identities,
            )
            .map_err(refuse)?;
        Ok(Self {
            signature,
            calling_plans: None,
            physical_adapter: None,
        })
    }

    pub fn nominal_root(&self) -> Result<terminal_psi::PreparedNominalRoot, Vec<Diagnostic>> {
        terminal_psi::PreparedNominalRoot::new(
            self.signature.declaration(),
            self.machine_name(),
            None,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason.to_string())
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
            ]
        })
    }

    pub fn with_calling_plans(
        mut self,
        plans: SelectedProgramEntryCallingPlans,
    ) -> Result<Self, Vec<Diagnostic>> {
        let slot = self.signature.target_slot();
        let refuse = |reason: &str| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
            ]
        };
        if plans.storage_entry.target_slot() != slot
            || plans.semantic_calling_application.target != slot.owner.native_target()
            || plans.physical_calling_application.target != slot.owner.native_target()
        {
            return Err(refuse(
                "entry arrival plans belong to another selected target",
            ));
        }
        let semantic = plans
            .storage_entry
            .identities()
            .text(plans.storage_entry.requirement_identity())
            .ok_or_else(|| refuse("entry storage plan lost its semantic arrival identity"))?;
        let physical = plans
            .storage_entry
            .physical_contract()
            .ok_or_else(|| refuse("entry storage plan has no checked physical arrival contract"))?;
        if plans.semantic_calling_application.requirement_identity != semantic
            || physical.identities().text(physical.requirement_identity())
                != Some(
                    plans
                        .physical_calling_application
                        .requirement_identity
                        .as_str(),
                )
        {
            return Err(refuse(
                "entry arrival plans name different requirements from their storage contract",
            ));
        }
        for application in [
            &plans.semantic_calling_application,
            &plans.physical_calling_application,
        ] {
            if application.commitment == [0; 32]
                || application.report_fingerprint == 0
                || application.recomputed_commitment().map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
                    ]
                })? != application.commitment
            {
                return Err(refuse(
                    "entry arrival plan lost its checked calling application",
                ));
            }
        }
        self.calling_plans = Some(plans);
        Ok(self)
    }

    pub fn machine_name(&self) -> &str {
        self.signature.machine_name()
    }

    pub fn physical_adapter(&self) -> Option<&terminal_psi::PreparedNominalRoot> {
        self.physical_adapter.as_ref()
    }

    pub fn bind_physical_adapter(
        &mut self,
        module: &terminal_psi::TerminalModule,
        declarations: &[build_providers::plans::ProviderPlan],
    ) -> Result<(), Vec<Diagnostic>> {
        // UEFI physical images arrive directly at the entry machine with no
        // intermediate physical-to-semantic adapter.
        if self.signature.target_slot().schema == target::ProgramEntrySchema::UefiPhysicalImage {
            return Ok(());
        }
        let Some(plans) = &self.calling_plans else {
            return Ok(());
        };
        let contract = plans.storage_entry.physical_contract().ok_or_else(|| {
            vec![
                Diagnostic::error("selected entry lost its physical contract")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
            ]
        })?;
        let requirement = contract
            .identities()
            .text(contract.requirement_identity())
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("physical contract lost its requirement identity")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
                ]
            })?;
        let mut selected = None;
        for declaration in declarations {
            let plan = declaration;
            let target_prefix = format!(
                "targets::{}::",
                plans.storage_entry.target_slot().owner.target_name()
            );
            for row in &plan.rows {
                let row_requirement = plan.identity_text(row.requirement_identity);
                let matches_requirement = row_requirement == requirement
                    || requirement
                        .strip_prefix(target_prefix.as_str())
                        .is_some_and(|local| row_requirement == local);
                if !matches_requirement {
                    continue;
                }
                let owner = declaration.provider_declaration.as_deref().ok_or_else(|| {
                    vec![
                        Diagnostic::error("physical entry adapter lost its selecting owner")
                            .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
                    ]
                })?;
                let mut choices = module
                    .interfaces
                    .provider_selections
                    .iter()
                    .filter(|choice| {
                        choice.target == plans.storage_entry.target_slot().owner.target_name()
                            && module.identities.text(choice.provider_declaration) == Some(owner)
                            && module
                                .service_schema(
                                    choice.schema_declaration,
                                    choice.schema_application,
                                )
                                .is_ok_and(|schema| {
                                    schema.surface.as_ref() == plan.schema.declaration.as_ref()
                                })
                    });
                if choices.next().is_none() || choices.next().is_some() {
                    return Err(vec![
                        Diagnostic::error(
                            "physical entry adapter has no unique explicit source provider choice",
                        )
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
                    ]);
                }
                if !matches!(
                    row.binding,
                    build_providers::plans::ProviderBinding::CheckedAdapter { .. }
                ) {
                    return Err(vec![
                        Diagnostic::error("selected physical entry adapter is absent")
                            .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
                    ]);
                }
                let header =
                    target_provider_admission::selected_checked_adapter_header(plan, row, module)
                        .map_err(|reason| {
                        vec![
                            Diagnostic::error(reason).with_refusal_kind(
                                diagnostics::NativeRefusalKind::ProgramEntryInvalid,
                            ),
                        ]
                    })?;
                if !header.supplies_checked_body || header.type_parameter_count != 0 {
                    return Err(vec![
                        Diagnostic::error("physical entry adapter must have a checked source body")
                            .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
                    ]);
                }
                let rows =
                    target_provider_admission::selected_provider_candidate_rows(plan, module)
                        .map_err(|reason| {
                            vec![Diagnostic::error(reason).with_refusal_kind(
                                diagnostics::NativeRefusalKind::ProgramEntryInvalid,
                            )]
                        })?;
                let candidates = rows
                    .iter()
                    .find(|candidate| candidate.row == row)
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "physical entry adapter lost its exact requirement row",
                            )
                            .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
                        ]
                    })?;
                let [position] = candidates.candidate_positions.as_slice() else {
                    return Err(
                        vec![Diagnostic::error(format!(
                        "physical entry requirement has {} canonical realizations instead of one",
                        candidates.candidate_positions.len(),
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid)],
                    );
                };
                let candidate = &module.interfaces.provider_candidates[*position];
                let machine = module.machine(candidate.candidate).ok_or_else(|| {
                    vec![
                        Diagnostic::error("selected physical entry adapter is absent")
                            .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
                    ]
                })?;
                let declaration = machine
                    .declaration
                    .as_ref()
                    .and_then(|declaration| module.identities.text(declaration.machine.identity()))
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "physical entry adapter lost its nominal declaration",
                            )
                            .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
                        ]
                    })?;
                let root =
                    terminal_psi::PreparedNominalRoot::new(declaration, "", None).map_err(
                        |reason| {
                            vec![Diagnostic::error(reason.to_string()).with_refusal_kind(
                                diagnostics::NativeRefusalKind::ProgramEntryInvalid,
                            )]
                        },
                    )?;
                if selected.replace(root).is_some() {
                    return Err(vec![
                        Diagnostic::error("physical arrival has more than one selected adapter")
                            .with_refusal_kind(diagnostics::NativeRefusalKind::ProgramEntryInvalid),
                    ]);
                }
            }
        }
        self.physical_adapter = selected;
        Ok(())
    }

    pub const fn source_signature(
        &self,
    ) -> &program_entry_contracts::SelectedProgramEntrySignature {
        &self.signature
    }

    pub const fn calling_plans(&self) -> Option<&SelectedProgramEntryCallingPlans> {
        self.calling_plans.as_ref()
    }
}
