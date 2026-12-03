//! Close chosen provider bodies over accepted canonical declarations.
//! ABI planning consumes these exact choices and cannot select replacements.

mod fixed_image;

use crate::provider_candidates::{
    CheckedProviderQuery, CheckedProviderRow, selected_candidate_positions,
};
use semantic_vocabulary::{BoundaryMachineId, PackageKeyIdentity};
use terminal_psi::{TerminalModule, TerminalProviderSelection, TerminalServiceSchema};

fn text(
    module: &TerminalModule,
    index: terminal_psi::TerminalIdentityIndex,
) -> Result<&str, String> {
    module
        .identities
        .text(index)
        .filter(|value| !value.is_empty())
        .ok_or_else(|| "provider realization contains an unresolved canonical declaration".into())
}

struct Candidate<'a> {
    provider: terminal_psi::TerminalIdentityIndex,
    owner: terminal_psi::TerminalIdentityIndex,
    requirement: &'a str,
    source_callable: &'a str,
    row: &'a terminal_psi::ProviderCandidateConformance,
}

fn candidates(module: &TerminalModule) -> Result<Vec<Candidate<'_>>, String> {
    let mut rows = Vec::with_capacity(module.interfaces.provider_candidates.len());
    for row in &module.interfaces.provider_candidates {
        let body = module
            .machine(row.candidate)
            .ok_or("canonical provider candidate has no executable body")?;
        let declared = body
            .declaration
            .as_ref()
            .ok_or("canonical provider candidate has no checked declaration")?;
        if declared.callable != row.candidate_identity {
            return Err("canonical provider candidate changes its checked body identity".into());
        }
        module
            .boundary_machine(row.boundary)
            .ok_or("canonical provider candidate lost its required boundary")?;
        text(module, row.provider_identity)?;
        text(module, row.provider_declaration.identity())?;
        rows.push(Candidate {
            provider: row.provider_identity,
            owner: row.provider_declaration.identity(),
            requirement: text(module, row.source_requirement_identity)?,
            source_callable: text(module, row.source_candidate_identity)?,
            row,
        });
    }
    rows.sort_by_key(|row| {
        (
            row.provider,
            row.owner,
            row.requirement,
            row.source_callable,
        )
    });
    Ok(rows)
}

fn chosen_candidates<'a, 'rows>(
    choice: &TerminalProviderSelection,
    candidates: &'rows [Candidate<'a>],
) -> &'rows [Candidate<'a>] {
    let key = (choice.provider_identity, choice.provider_declaration);
    let begin = candidates.partition_point(|row| (row.provider, row.owner) < key);
    let end = begin + candidates[begin..].partition_point(|row| (row.provider, row.owner) == key);
    &candidates[begin..end]
}

fn schema_is_demanded(
    module: &TerminalModule,
    schema: &TerminalServiceSchema,
    candidates: &[Candidate<'_>],
    reached: &[BoundaryMachineId],
) -> Result<bool, String> {
    for &boundary in reached {
        let declaration = module
            .boundary_machine(boundary)
            .ok_or("provider demand names an absent boundary")?;
        let requirement = text(module, declaration.identity)?;
        if schema
            .surface
            .methods
            .iter()
            .any(|method| schema.surface.identity_text(method.requirement_identity) == requirement)
            || candidates.iter().any(|candidate| {
                candidate.row.boundary == boundary
                    && schema.surface.methods.iter().any(|method| {
                        schema.surface.identity_text(method.requirement_identity)
                            == candidate.requirement
                    })
            })
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Identify the failed selection for diagnostics. The selector matches provider
/// and owner IDs first, then compares the canonical requirement text within that group.
#[derive(Debug)]
pub enum ProviderSelectionError {
    MissingSupplies {
        target: String,
        boundaries: Vec<BoundaryMachineId>,
    },
    MissingCheckedRow {
        provider_declaration: terminal_psi::TerminalIdentityIndex,
        provider_identity: terminal_psi::TerminalIdentityIndex,
        schema_declaration: terminal_psi::TerminalIdentityIndex,
        schema_application: terminal_psi::TerminalIdentityIndex,
        requirement_identity: String,
    },
    ExistingDiagnostics(String),
}

impl From<String> for ProviderSelectionError {
    fn from(reason: String) -> Self {
        Self::ExistingDiagnostics(reason)
    }
}

impl From<&str> for ProviderSelectionError {
    fn from(reason: &str) -> Self {
        Self::ExistingDiagnostics(reason.to_owned())
    }
}

impl ProviderSelectionError {
    pub fn diagnostic(&self, module: &TerminalModule) -> String {
        match self {
            Self::MissingSupplies { target, boundaries } => format!(
                "reached requirements have no normalized chosen provider or exact native leaf: target `{target}`, boundaries {boundaries:?}"
            ),
            Self::MissingCheckedRow {
                provider_identity,
                requirement_identity,
                ..
            } => match module.identities.text(*provider_identity) {
                Some(provider) => format!(
                    "chosen provider `{provider}` has no proved row for `{requirement_identity}`"
                ),
                None => {
                    "chosen provider missing a checked row also lost its diagnostic identity".into()
                }
            },
            Self::ExistingDiagnostics(reason) => reason.clone(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChosenProviderRow {
    pub requirement: String,
    pub machine: String,
    pub machine_package: Option<PackageKeyIdentity>,
    pub realization: LogicalRealization,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LogicalRealization {
    /// Positions in the proved body-candidate table, including each closed application.
    Checked(Vec<usize>),
    /// Position in the checked external-conformance table of this exact module.
    External(usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogicalProvider {
    pub choice: TerminalProviderSelection,
    pub schema: TerminalServiceSchema,
    pub rows: Vec<ChosenProviderRow>,
    pub origin_package: Option<PackageKeyIdentity>,
    pub covered: Vec<BoundaryMachineId>,
}

pub fn satisfies_plan_name(target: &str, trait_name: &str, provider_type: &str) -> String {
    match (target.is_empty(), provider_type.is_empty()) {
        (true, true) => format!("satisfies::{trait_name}"),
        (false, true) => format!("{target}::satisfies::{trait_name}"),
        (true, false) => format!("{provider_type}::satisfies::{trait_name}"),
        (false, false) => format!("{target}::{provider_type}::satisfies::{trait_name}"),
    }
}

fn selected_logical_providers(
    module: &TerminalModule,
    target: &str,
    reached: &[BoundaryMachineId],
) -> Result<Vec<LogicalProvider>, ProviderSelectionError> {
    let candidates = candidates(module)?;
    let mut lifetime_families = module
        .proofs
        .closed_conformance_applications
        .iter()
        .flat_map(|application| &application.schemas)
        .filter(|schema| schema.lifetime_parameter_count != 0)
        .map(|schema| text(module, schema.public_requirement_identity))
        .collect::<Result<Vec<_>, _>>()?;
    lifetime_families.sort_unstable();
    lifetime_families.dedup();
    let mut selections = Vec::new();
    for choice in module
        .interfaces
        .provider_selections
        .iter()
        .filter(|choice| choice.target == target)
    {
        let schema = module.service_schema(choice.schema_declaration, choice.schema_application)?;
        let chosen = chosen_candidates(choice, &candidates);
        if !schema_is_demanded(module, schema, chosen, reached)? {
            continue;
        }
        let provider = text(module, choice.provider_identity)?;
        let owner = text(module, choice.provider_declaration)?;
        let mut package = None::<Option<PackageKeyIdentity>>;
        let plan_name = satisfies_plan_name(
            target,
            schema.surface.identity_text(schema.surface.trait_name),
            provider,
        );
        let mut rows = Vec::with_capacity(schema.surface.methods.len());
        for method in &schema.surface.methods {
            let requirement = schema.surface.identity_text(method.requirement_identity);
            let begin = chosen.partition_point(|row| row.requirement < requirement);
            let end = begin + chosen[begin..].partition_point(|row| row.requirement == requirement);
            let selected = &chosen[begin..end];
            let external = fixed_image::selected(module, choice, requirement)?;
            if let Some((position, declaration)) = external {
                if !selected.is_empty() {
                    return Err(format!("chosen provider `{provider}` has both a checked body and a sealed external supply for `{requirement}`").into());
                }
                let row_package = declaration.realization_package;
                if package.is_some_and(|previous| previous != row_package) {
                    return Err(
                        "chosen map needs an unrepresented cross-package adapter closure".into(),
                    );
                }
                package = Some(row_package);
                rows.push(ChosenProviderRow {
                    requirement: requirement.to_owned(),
                    machine: text(module, declaration.realization.callable)?.to_owned(),
                    machine_package: row_package,
                    realization: LogicalRealization::External(position),
                });
                continue;
            }
            let chosen_for_schema = |candidate: &Candidate<'_>| {
                if schema.surface.receiver_applications.is_empty() {
                    return true;
                }
                let Some(boundary) = module.boundary_machine(candidate.row.boundary) else {
                    return false;
                };
                // A member-specific schema names the exact requirement
                // declaration. Its slot application distinguishes overloads,
                // while the boundary itself retains its declaring service.
                if boundary.declaration.as_ref().is_some_and(|checked| {
                    checked.source.semantic_declaration == schema.declaration
                }) {
                    return true;
                }
                let Some(service_id) = boundary.owning_service else {
                    return true;
                };
                let Some(service_identity) = module
                    .interfaces
                    .services
                    .iter()
                    .find(|service| service.id == service_id)
                    .and_then(|service| module.identities.text(service.identity))
                else {
                    return true;
                };
                schema
                    .surface
                    .receiver_applications
                    .iter()
                    .any(|application| {
                        let app = schema.surface.identity_text(application.application);
                        let name = schema.surface.identity_text(application.trait_name);
                        app == service_identity || name == service_identity
                    })
            };
            let first = match selected
                .iter()
                .find(|candidate| chosen_for_schema(candidate))
            {
                Some(first) => first,
                None => {
                    let is_generic_template = requirement.contains("$T");
                    let method_reached = reached.iter().any(|&boundary| {
                        module
                            .boundary_machine(boundary)
                            .and_then(|decl| module.identities.text(decl.identity))
                            .is_some_and(|identity| identity == requirement)
                    });
                    let has_required_instance = module
                        .interfaces
                        .provider_instance_requirements
                        .iter()
                        .any(|obligations| {
                            obligations.package == method.requirement_owner_package_identity
                                && module.identities.text(obligations.template) == Some(requirement)
                                && !obligations.required_instances.is_empty()
                        });
                    if is_generic_template && !method_reached && !has_required_instance {
                        continue;
                    }
                    return Err(ProviderSelectionError::MissingCheckedRow {
                        provider_declaration: choice.provider_declaration,
                        provider_identity: choice.provider_identity,
                        schema_declaration: schema.declaration,
                        schema_application: schema.application,
                        requirement_identity: requirement.to_owned(),
                    });
                }
            };
            if selected
                .iter()
                .filter(|candidate| chosen_for_schema(candidate))
                .any(|row| {
                    row.source_callable != first.source_callable
                        || row.row.source_candidate_package_identity
                            != first.row.source_candidate_package_identity
                })
            {
                return Err(format!("chosen provider `{provider}` has competing exact realizations for `{requirement}`").into());
            }
            if lifetime_families.binary_search(&requirement).is_ok() {
                return Err("selected provider lifetime family needs its exact retained partition coordinate".into());
            }
            let row_package = first.row.source_candidate_package_identity;
            if package.is_some_and(|previous| previous != row_package) {
                return Err(
                    "chosen map needs an unrepresented cross-package adapter closure".into(),
                );
            }
            package = Some(row_package);
            let query = CheckedProviderRow {
                requirement,
                declared_requirement: requirement,
                machine: first.source_callable,
                machine_package: row_package,
            };
            let mut matches = selected_candidate_positions(
                CheckedProviderQuery {
                    name: &plan_name,
                    declaration: owner,
                    provider,
                    surface: &schema.surface,
                    rows: std::slice::from_ref(&query),
                },
                module,
            )?;
            let positions = matches
                .pop()
                .filter(|positions| !positions.is_empty())
                .ok_or("chosen plan does not rejoin the canonical checked candidate")?;
            rows.push(ChosenProviderRow {
                requirement: requirement.to_owned(),
                machine: first.source_callable.to_owned(),
                machine_package: row_package,
                realization: LogicalRealization::Checked(positions),
            });
        }
        let boundary_belongs_to_schema = |boundary: BoundaryMachineId| {
            if schema.surface.receiver_applications.is_empty() {
                return true;
            }
            let Some(service_id) = module
                .boundary_machine(boundary)
                .and_then(|declaration| declaration.owning_service)
            else {
                return true;
            };
            let Some(service_identity) = module
                .interfaces
                .services
                .iter()
                .find(|service| service.id == service_id)
                .and_then(|service| module.identities.text(service.identity))
            else {
                return true;
            };
            schema
                .surface
                .receiver_applications
                .iter()
                .any(|application| {
                    let app = schema.surface.identity_text(application.application);
                    let name = schema.surface.identity_text(application.trait_name);
                    app == service_identity || name == service_identity
                })
        };
        let mut covered = Vec::new();
        for &boundary in reached {
            if !boundary_belongs_to_schema(boundary) {
                continue;
            }
            let declaration = module
                .boundary_machine(boundary)
                .ok_or("provider demand names an absent boundary")?;
            let identity = text(module, declaration.identity)?;
            if chosen
                .iter()
                .any(|candidate| candidate.row.boundary == boundary)
                || schema.surface.methods.iter().any(|method| {
                    schema.surface.identity_text(method.requirement_identity) == identity
                })
            {
                covered.push(boundary);
            }
        }
        selections.push(LogicalProvider {
            choice: choice.clone(),
            schema: schema.clone(),
            rows,
            origin_package: package.flatten(),
            covered,
        });
    }
    Ok(selections)
}

/// Logical provider choices fixed by source settlement. These records contain
/// exact canonical declarations and candidate coordinates, never source state.
/// Native planning may attach ABI plans but cannot rerun logical selection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedLogicalProviders {
    program: terminal_psi::TerminalPsiIdentity,
    target: String,
    reached: Vec<BoundaryMachineId>,
    providers: Vec<LogicalProvider>,
}

impl ClosedLogicalProviders {
    /// Source settlement calls this while closing its body worklist. The caller
    /// supplies the identity of the accepted module being settled; receiving
    /// native admission checks that identity against its canonical input.
    pub fn select(
        module: &TerminalModule,
        program: terminal_psi::TerminalPsiIdentity,
        target: &str,
        reached: &[BoundaryMachineId],
    ) -> Result<Self, ProviderSelectionError> {
        Ok(Self {
            program,
            target: target.to_owned(),
            reached: reached.to_vec(),
            providers: selected_logical_providers(module, target, reached)?,
        })
    }

    pub fn program(&self) -> terminal_psi::TerminalPsiIdentity {
        self.program
    }
    pub fn target(&self) -> &str {
        &self.target
    }
    pub fn requirements(&self) -> &[BoundaryMachineId] {
        &self.reached
    }
    pub fn providers(&self) -> &[LogicalProvider] {
        &self.providers
    }

    pub fn require_program(
        &self,
        program: terminal_psi::TerminalPsiIdentity,
    ) -> Result<(), &'static str> {
        if self.program != program {
            return Err("logical provider choices belong to a different accepted program");
        }
        Ok(())
    }
}
