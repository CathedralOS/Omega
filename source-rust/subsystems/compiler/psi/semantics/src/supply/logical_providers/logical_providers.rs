// Resolves each target's chosen provider selections against the module's
// checked `provider_candidates` and sealed `external_providers`, producing a
// `ClosedLogicalProviders` table bound to one `TerminalPsiIdentity`.
//
// For each `TerminalProviderSelection` matching `target`, we first check
// whether any reached boundary demands its service schema. If so, we match
// every method in `schema.surface.methods` against either a sealed external
// supply (verified against its revision-pinned Core declaration in
// `fixed_image.rs`) or a unique checked candidate row, rejecting mixed
// checked/external supplies, competing realizations, cross-package adapter
// closures, and unrepresented lifetime-family partitions. Every checked row is
// rejoined through `selected_candidate_positions` so downstream stages hold
// exact candidate indices rather than re-searching by name.
//
// Scope boundary: this module fixes logical provider choices using only
// canonical declarations and candidate indices. ABI layout, calling
// conventions, and native code emission live downstream and cannot substitute
// or re-pick providers once `ClosedLogicalProviders` is built.

mod fixed_image;

use crate::provider_candidates::{
    CheckedProviderQuery, CheckedProviderRow, boundary_slot_belongs_to_surface,
    selected_candidate_positions,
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
    provider: &'a str,
    owner: &'a str,
    requirement: &'a str,     // Canonical source requirement identity text.
    source_callable: &'a str, // Canonical source candidate callable identity text.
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
        text(module, row.candidate_identity)?;
        text(module, row.requirement_identity)?;
        module
            .boundary_machine(row.boundary)
            .ok_or("canonical provider candidate lost its required boundary")?;
        let provider = text(module, row.provider_identity)?;
        let owner = text(module, row.provider_declaration.identity())?;
        rows.push(Candidate {
            provider,
            owner,
            requirement: text(module, row.source_requirement_identity)?,
            source_callable: text(module, row.source_candidate_identity)?,
            row,
        });
    }
    if rows.len() > 1
        && !rows.is_sorted_by_key(|row| {
            (
                row.provider,
                row.owner,
                row.requirement,
                row.source_callable,
            )
        })
    {
        rows.sort_by_key(|row| {
            (
                row.provider,
                row.owner,
                row.requirement,
                row.source_callable,
            )
        });
    }
    Ok(rows)
}

fn chosen_candidates<'a, 'rows>(
    module: &TerminalModule,
    choice: &TerminalProviderSelection,
    candidates: &'rows [Candidate<'a>],
) -> &'rows [Candidate<'a>] {
    let (Some(provider), Some(owner)) = (
        module
            .identities
            .text(choice.provider_identity)
            .filter(|value| !value.is_empty()),
        module
            .identities
            .text(choice.provider_declaration)
            .filter(|value| !value.is_empty()),
    ) else {
        return &[];
    };
    let key = (provider, owner);
    let begin = candidates.partition_point(|row| (row.provider, row.owner) < key);
    let end = begin + candidates[begin..].partition_point(|row| (row.provider, row.owner) == key);
    &candidates[begin..end]
}

fn schema_has_requirement(schema: &TerminalServiceSchema, requirement: &str) -> bool {
    schema
        .surface
        .methods
        .iter()
        .any(|method| schema.surface.identity_text(method.requirement_identity) == requirement)
}

fn boundary_belongs_to_schema(
    module: &TerminalModule,
    schema: &TerminalServiceSchema,
    boundary: BoundaryMachineId,
) -> bool {
    boundary_slot_belongs_to_surface(&schema.surface, module, boundary)
}

fn schema_is_demanded(
    module: &TerminalModule,
    schema: &TerminalServiceSchema,
    candidates: &[Candidate<'_>],
    reached: &[BoundaryMachineId],
) -> Result<bool, String> {
    if reached.is_empty() {
        return Ok(false);
    }
    for &boundary in reached {
        let declaration = module
            .boundary_machine(boundary)
            .ok_or("provider demand names an absent boundary")?;
        let requirement = text(module, declaration.identity)?;
        if schema_has_requirement(schema, requirement)
            || candidates.iter().any(|candidate| {
                candidate.row.boundary == boundary
                    && schema_has_requirement(schema, candidate.requirement)
            })
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Provider-selection failure; matches provider and owner IDs first, then
/// compares canonical requirement names within that group.
#[derive(Debug)]
pub enum ProviderSelectionError {
    MissingSupplies {
        target: Box<str>,
        boundaries: Vec<BoundaryMachineId>,
    },
    MissingCheckedRow {
        provider_declaration: terminal_psi::TerminalIdentityIndex,
        provider_identity: terminal_psi::TerminalIdentityIndex,
        schema_declaration: terminal_psi::TerminalIdentityIndex,
        schema_application: terminal_psi::TerminalIdentityIndex,
        requirement_identity: Box<str>,
    },
    ExistingDiagnostics(Box<str>),
}

impl From<String> for ProviderSelectionError {
    fn from(reason: String) -> Self {
        Self::ExistingDiagnostics(reason.into())
    }
}

impl From<&str> for ProviderSelectionError {
    fn from(reason: &str) -> Self {
        Self::ExistingDiagnostics(reason.into())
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
            Self::ExistingDiagnostics(reason) => reason.to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChosenProviderRow {
    pub requirement: Box<str>, // Canonical requirement identity from the service schema.
    pub machine: Box<str>,     // Canonical callable identity of the selected realization.
    pub machine_package: Option<PackageKeyIdentity>,
    pub realization: LogicalRealization,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LogicalRealization {
    /// Indices into `provider_candidates` for each closed application.
    Checked(Vec<usize>),
    /// Index into this module's checked external-conformance table.
    External(usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogicalProvider {
    pub choice: TerminalProviderSelection,
    pub schema: TerminalServiceSchema,
    pub rows: Vec<ChosenProviderRow>,
    pub origin_package: Option<PackageKeyIdentity>, // Single package shared by all rows; mixed packages are rejected.
    pub covered: Vec<BoundaryMachineId>, // Subset of `reached` boundaries satisfied by this provider.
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
    if lifetime_families.len() > 1 {
        if !lifetime_families.is_sorted() {
            lifetime_families.sort_unstable();
        }
        lifetime_families.dedup();
    }
    let mut selections = Vec::new();
    for choice in module
        .interfaces
        .provider_selections
        .iter()
        .filter(|choice| choice.target.as_ref() == target)
    {
        let schema = module.service_schema(choice.schema_declaration, choice.schema_application)?;
        let chosen = chosen_candidates(module, choice, &candidates);
        if !schema_is_demanded(module, schema, chosen, reached)? {
            continue;
        }
        module.provider_selection(
            &choice.target,
            choice.schema_declaration,
            choice.schema_application,
        )?;
        let provider = text(module, choice.provider_identity)?;
        let owner = text(module, choice.provider_declaration)?;
        let mut package = None::<Option<PackageKeyIdentity>>;
        let plan_name = satisfies_plan_name(
            target,
            schema.surface.identity_text(schema.surface.trait_name),
            provider,
        );
        let has_sealed_external = module.interfaces.external_providers.iter().any(|supply| {
            supply.sealed_intrinsic.is_some()
                && supply.provider.as_ref().is_some_and(|owner| {
                    owner.declaration.identity() == choice.provider_declaration
                        && owner.identity == choice.provider_identity
                        && owner.package == choice.provider_package
                })
        });
        let mut rows = Vec::with_capacity(schema.surface.methods.len());
        for method in &schema.surface.methods {
            let requirement = schema.surface.identity_text(method.requirement_identity);
            let begin = chosen.partition_point(|row| row.requirement < requirement);
            let end = begin + chosen[begin..].partition_point(|row| row.requirement == requirement);
            let selected = &chosen[begin..end];
            let external = if has_sealed_external {
                fixed_image::selected(module, choice, requirement)?
            } else {
                None
            };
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
                    requirement: requirement.into(),
                    machine: text(module, declaration.realization.callable)?.into(),
                    machine_package: row_package,
                    realization: LogicalRealization::External(position),
                });
                continue;
            }
            let (first_index, first) = match selected.iter().enumerate().find(|(_, candidate)| {
                boundary_belongs_to_schema(module, schema, candidate.row.boundary)
            }) {
                Some(found) => found,
                None => {
                    // Generic template methods (identified by `$T` in the
                    // canonical requirement name) only need a checked row when
                    // the method itself was reached or has retained instance
                    // obligations; otherwise an uninstantiated template method
                    // can be skipped cleanly.
                    if requirement.contains("$T") {
                        let method_reached = reached.iter().any(|&boundary| {
                            module
                                .boundary_machine(boundary)
                                .and_then(|decl| module.identities.text(decl.identity))
                                .is_some_and(|identity| identity == requirement)
                        });
                        if !method_reached {
                            let has_required_instance = module
                                .interfaces
                                .provider_instance_requirements
                                .iter()
                                .any(|obligations| {
                                    obligations.package == method.requirement_owner_package_identity
                                        && module.identities.text(obligations.template)
                                            == Some(requirement)
                                        && !obligations.required_instances.is_empty()
                                });
                            if !has_required_instance {
                                continue;
                            }
                        }
                    }
                    return Err(ProviderSelectionError::MissingCheckedRow {
                        provider_declaration: choice.provider_declaration,
                        provider_identity: choice.provider_identity,
                        schema_declaration: schema.declaration,
                        schema_application: schema.application,
                        requirement_identity: requirement.into(),
                    });
                }
            };
            if first_index + 1 < selected.len()
                && selected[first_index + 1..].iter().any(|row| {
                    (row.source_callable != first.source_callable
                        || row.row.source_candidate_package_identity
                            != first.row.source_candidate_package_identity)
                        && boundary_belongs_to_schema(module, schema, row.row.boundary)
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
                requirement: requirement.into(),
                machine: first.source_callable.into(),
                machine_package: row_package,
                realization: LogicalRealization::Checked(positions),
            });
        }
        let mut covered = Vec::new();
        for &boundary in reached {
            if !boundary_belongs_to_schema(module, schema, boundary) {
                continue;
            }
            let declaration = module
                .boundary_machine(boundary)
                .ok_or("provider demand names an absent boundary")?;
            let identity = text(module, declaration.identity)?;
            if chosen
                .iter()
                .any(|candidate| candidate.row.boundary == boundary)
                || schema_has_requirement(schema, identity)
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

/// Fixed logical provider choices produced during source resolution, holding
/// only canonical declarations and candidate indices for native ABI planning.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosedLogicalProviders {
    program: terminal_psi::TerminalPsiIdentity, // Pins these choices to one accepted Terminal Psi artifact.
    target: std::sync::Arc<str>,
    reached: Vec<BoundaryMachineId>,
    providers: Vec<LogicalProvider>,
}

impl ClosedLogicalProviders {
    /// Builds fixed provider choices for an accepted module; native checks
    /// verify that `program` matches their input.
    pub fn select(
        module: &TerminalModule,
        program: terminal_psi::TerminalPsiIdentity,
        target: &str,
        reached: &[BoundaryMachineId],
    ) -> Result<Self, ProviderSelectionError> {
        Ok(Self {
            program,
            target: std::sync::Arc::from(target),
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

/// Authenticate the exact Core requirement and its selected implementation
/// before a runtime supplies a sealed WebAssembly operation.
pub fn selected_wasm_operation<'module>(
    module: &'module TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Result<
    (
        language_core::sealed_intrinsics::WasmOperation,
        &'module str,
    ),
    String,
> {
    let invalid = || "expected one checked WebAssembly provider for this boundary".to_owned();
    let mut declarations = module
        .interfaces
        .boundary_machines
        .iter()
        .filter(|row| row.identity == boundary.identity);
    if declarations.next() != Some(boundary) || declarations.next().is_some() {
        return Err(invalid());
    }
    let service = boundary
        .owning_service
        .and_then(|id| module.service(id))
        .ok_or_else(invalid)?;
    let mut choices = module
        .interfaces
        .provider_selections
        .iter()
        .filter(|choice| choice.schema_application == service.identity);
    let choice = choices.next().ok_or_else(invalid)?;
    if choices.next().is_some() {
        return Err(invalid());
    }
    let choice = module.provider_selection(
        &choice.target,
        choice.schema_declaration,
        choice.schema_application,
    )?;
    if !boundary.declaration.as_ref().is_some_and(|checked| {
        checked.service_declaration != [0; 32] && checked.source.contract != [0; 32]
    }) {
        return Err(invalid());
    }
    let requirement = text(module, boundary.identity)?;
    let (_, supply) = fixed_image::selected(module, choice, requirement)?.ok_or_else(invalid)?;
    let Some(terminal_psi::TerminalSealedNativeIntrinsic::Wasm(operation)) =
        supply.sealed_intrinsic
    else {
        return Err(invalid());
    };
    Ok((operation, &choice.target))
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
    use semantic_vocabulary::source_selections::CompositionMode;
    use semantic_vocabulary::{BoundaryCompletion, BoundaryRequirementKind, MachineId};
    use service_surface::{ServiceMethod, ServiceReceiverApplication, ServiceSurface};
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        CheckedMachineDeclaration, NominalDeclarationIdentity, ProviderCandidateConformance,
        ProviderRefinement, ProviderSignature, SemanticFingerprint, TerminalIdentityIndex,
        TerminalPsiIdentity,
    };

    fn test_schema(
        declaration: TerminalIdentityIndex,
        application: TerminalIdentityIndex,
    ) -> TerminalServiceSchema {
        let mut surface = ServiceSurface::default();
        let trait_id = surface.identities.intern("Svc");
        let app_id = surface.identities.intern("Svc()");
        let req_id = surface.identities.intern("Svc::step");
        let empty = surface.identities.intern("");
        surface.trait_name = trait_id;
        surface.receiver_applications = vec![ServiceReceiverApplication {
            application: app_id,
            trait_name: trait_id,
            trait_package_identity: None,
            argument_identities: Vec::new(),
            lifetime_argument_identities: Vec::new(),
            requirement_identities: vec![req_id],
        }];
        surface.methods = vec![ServiceMethod {
            completion: BoundaryCompletion::NormalReturn,
            name: "step".into(),
            requirement_owner: "Svc".into(),
            requirement_owner_package_identity: None,
            requirement_identity: req_id,
            parameter_count: 0,
            parameter_type_identities: Vec::new(),
            declared_type_signature: [0; 32],
            entry_claims: Vec::new(),
            has_result: false,
            result_type_identity: empty,
            result_claims: Vec::new(),
            domain_memberships: Vec::new(),
            service_reach: Vec::new(),
            synchronous_invocations: Vec::new(),
            may_suspend: false,
            may_block: false,
            admitted_same_stack_bytes: 0,
            terminates_guarantee: false,
            termination_premises: Vec::new(),
        }];
        TerminalServiceSchema {
            declaration,
            application,
            surface: surface.into(),
        }
    }

    fn base_module(
        candidate_identity: TerminalIdentityIndex,
        provider_choice_index: TerminalIdentityIndex,
    ) -> (TerminalModule, BoundaryMachineId) {
        let boundary = BoundaryMachineId::new(1).unwrap();
        let machine_id = MachineId::new(1).unwrap();
        let mut machine = crate::module_analyses::tests::machine(1, Vec::new());
        machine.declaration = Some(CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(TerminalIdentityIndex(3)),
            state: NominalDeclarationIdentity::new(TerminalIdentityIndex(3)),
            semantic_declaration: TerminalIdentityIndex(3),
            parameter_types: Vec::new(),
            callable: candidate_identity,
            result_type: TerminalIdentityIndex::ABSENT,
            contract: [1; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        });

        let mut module = TerminalModule::for_entry(machine_id);
        module.identities = vec![
            String::new(),
            "Svc::step".into(),
            "Prov".into(),
            "ProvDecl".into(),
            "Prov::step".into(),
            "SvcDecl".into(),
            "Svc()".into(),
            "Prov".into(),
        ]
        .into();
        module.machines.push(machine);
        module
            .interfaces
            .boundary_machines
            .push(BoundaryMachineDeclaration {
                id: boundary,
                declaration: None,
                numeric_intrinsic: None,
                role: BoundaryDeclarationRole::Callable,
                kind: BoundaryRequirementKind::Trait,
                completion: BoundaryCompletion::NormalReturn,
                unconditional_termination: false,
                identity: TerminalIdentityIndex(1),
                owner: NominalDeclarationIdentity::new(TerminalIdentityIndex(5)),
                attachment: None,
                parameter_order: Vec::new(),
                scalar_parameters: Vec::new(),
                scalar_secret_parameters: Vec::new(),
                crash_routes: Vec::new(),
                structural_parameters: Vec::new(),
                result: BoundaryMachineResult::Unit,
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
            });
        module.interfaces.service_schemas.push(test_schema(
            TerminalIdentityIndex(5),
            TerminalIdentityIndex(6),
        ));
        module
            .interfaces
            .provider_candidates
            .push(ProviderCandidateConformance {
                boundary,
                requirement_identity: TerminalIdentityIndex(1),
                source_requirement_identity: TerminalIdentityIndex(1),
                declaration_application: TerminalIdentityIndex::ABSENT,
                receiving_application: TerminalIdentityIndex::ABSENT,
                receiving_region_arguments: Vec::new(),
                provider_identity: TerminalIdentityIndex(2),
                provider_declaration: NominalDeclarationIdentity::new(TerminalIdentityIndex(3)),
                candidate_identity,
                source_candidate_identity: TerminalIdentityIndex(4),
                source_candidate_package_identity: None,
                candidate: machine_id,
                signature: ProviderSignature::empty(),
                refinement: ProviderRefinement::empty(),
            });
        module
            .interfaces
            .provider_selections
            .push(TerminalProviderSelection {
                target: "x86_64-linux".into(),
                composition_mode: CompositionMode::Fused,
                schema_declaration: TerminalIdentityIndex(5),
                schema_application: TerminalIdentityIndex(6),
                provider_declaration: TerminalIdentityIndex(3),
                provider_identity: provider_choice_index,
                provider_application: None,
                provider_package: None,
                provider_custody: DeclarationCustody::Toolchain,
            });
        (module, boundary)
    }

    #[test]
    fn select_matches_aliased_provider_text_and_rejects_absent_candidate_or_competing_selections() {
        // Choice uses aliased provider index 7 ("Prov"), candidate uses index 2 ("Prov").
        let (module, boundary) = base_module(TerminalIdentityIndex(4), TerminalIdentityIndex(7));
        let program = TerminalPsiIdentity {
            vocabulary_marker: module.vocabulary_marker,
            program_fingerprint: SemanticFingerprint::from_bytes([9; 32]),
        };
        let closed =
            ClosedLogicalProviders::select(&module, program, "x86_64-linux", &[boundary]).unwrap();
        assert_eq!(closed.providers().len(), 1);
        assert_eq!(closed.providers()[0].rows.len(), 1);

        // Competing provider selection for the same (target, schema_declaration, schema_application) is rejected.
        let mut competing = module.clone();
        let duplicate = competing.interfaces.provider_selections[0].clone();
        competing.interfaces.provider_selections.push(duplicate);
        let error =
            ClosedLogicalProviders::select(&competing, program, "x86_64-linux", &[boundary])
                .unwrap_err()
                .diagnostic(&competing);
        assert!(error.contains("no unique selected provider"), "{error}");

        // Candidate with absent `candidate_identity` matching absent `declared.callable` is rejected.
        let (absent_cand, boundary) =
            base_module(TerminalIdentityIndex::ABSENT, TerminalIdentityIndex(2));
        let error =
            ClosedLogicalProviders::select(&absent_cand, program, "x86_64-linux", &[boundary])
                .unwrap_err()
                .diagnostic(&absent_cand);
        assert!(
            error.contains("unresolved canonical declaration"),
            "{error}"
        );
    }
}
