//! Selects provider implementations and native bindings needed on a target.
//!
//! - [`validation`]: Build requirement roots, numeric checks, and unplanned checks.
//! - [`demand`]: target provider demand publication.
//! - [`package_review`]: package-review numeric-requirement publication.

mod demand;
mod package_review;
#[cfg(test)]
mod tests;
mod validation;

use crate::DeclaredBoundaryRequirement as ReachedBoundaryRequirement;
pub use demand::SourceProviderFacts;
use diagnostics::Diagnostic;
use provider_choice_inputs::{NativeBuildSupply, ProviderSelection, TargetProviderDefaults};
use psi_provider_selections::logical_reach::ClosedLogicalProviderReach;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
pub use source_provider_publication::{PublishedTargetProviders, SourceProviderDemand};
use source_provider_publication::{SourceNativeBinding, SourcePackageReviewRequirements};
use terminal_check_tables::program::SuppliedRequirement as JudgedProvider;
use terminal_psi::TerminalModule;
use validation::{
    explicit_build_requirements, locate_checked_float_machine, names_requirement, refuse,
    require_numeric_support, unplanned_boundary, unplanned_demands,
};
pub(crate) use validation::{generated_accessor_boundaries, is_direct_compiler_primitive};

impl crate::AcceptedTerminalSource {
    /// Completes logical body discovery without checking calling policies or
    /// native ABI plans.
    pub fn close_logical_provider_reach(
        &self,
        target: &str,
        entry: Option<MachineId>,
        selected_requirements: &[BoundaryMachineId],
    ) -> Result<ClosedLogicalProviderReach, Vec<Diagnostic>> {
        psi_provider_selections::logical_reach::close_providers(
            self.module(),
            target,
            entry,
            selected_requirements,
        )
    }
}

/// Precedence of supplies: Build selection > target-keyed native binding >
/// target package default.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SupplyAuthority {
    TargetDefault,
    NativeBinding,
    Build,
}

/// A declared supply for a requirement on this target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProviderSupply {
    pub authority: SupplyAuthority,
    pub selection: SupplySelection,
}

/// A checked provider has a body to walk; a native binding satisfies one
/// requirement directly and stops the walk there.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SupplySelection {
    Checked(ProviderSelection),
    Native(NativeBuildSupply),
}

impl ProviderSupply {
    pub fn checked(&self) -> Option<&ProviderSelection> {
        match &self.selection {
            SupplySelection::Checked(selection) => Some(selection),
            SupplySelection::Native(_) => None,
        }
    }

    /// Formats this supply for diagnostics (provider path or native producer).
    pub fn description(&self) -> String {
        match &self.selection {
            SupplySelection::Checked(selection) => {
                format!("`{}`", selection.provider_type.authored_path)
            }
            SupplySelection::Native(supply) => format!(
                "native binding from `{}`",
                supply.selection.producer.declaration_path
            ),
        }
    }
}

/// A reachable boundary requirement and all supplies declared for it on this
/// target, in declaration order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DemandedRequirement {
    pub reached: ReachedBoundaryRequirement,
    pub supplies: Vec<ProviderSupply>,
    /// Machine implementing the chosen supply, or `None` for native leaves,
    /// rejected selections, or providers not yet checked as module roots.
    pub realization: Option<MachineId>,
}

/// A checked Omega machine implementing a canonical float operation on this target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DemandedNumericMachine {
    pub boundary: BoundaryMachineId,
    pub requirement: symbols::SymbolHandle,
    pub machine: symbols::SymbolHandle,
    pub realization: Option<MachineId>,
}

/// Provider demand for an accepted module on one target (or targetless,
/// which succeeds only when no boundary requirements are reached).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedTargetSupply {
    target: Option<String>,
    requirements: Vec<DemandedRequirement>,
    numeric_machines: Vec<DemandedNumericMachine>,
}

/// Product builds also resolve explicit Build requirements and native primitives.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SupplyPurpose {
    Product,
    CompilerInvocation,
}

pub struct TargetSupplyRequest<'a> {
    pub purpose: SupplyPurpose,
    pub source: &'a crate::source_state::TypedTrees,
    /// Accepted module and its declared boundary requirements
    /// (`AcceptedTerminalSource::{module, boundary_requirements_declared}`).
    pub module: &'a TerminalModule,
    pub declared: &'a [ReachedBoundaryRequirement],
    /// Source symbols for all boundary rows, including checked float machines.
    pub boundary_symbols: Option<&'a arena::IdTable<BoundaryMachineId, symbols::SymbolHandle>>,
    /// Entry machines the walk starts from.
    pub roots: &'a [MachineId],
    /// Checked provider machines already present in the module.
    pub judged: &'a [JudgedProvider],
    /// Provider selections from the evaluated Build.
    pub build: &'a [ProviderSelection],
    /// Native requirements and their evaluated target-specific bindings.
    pub native_bindings: &'a [NativeBuildSupply],
    /// Default providers declared by target packages.
    pub defaults: &'a [TargetProviderDefaults],
    /// Selected deployment target, or `None` for targetless checking.
    pub target: Option<&'a str>,
    pub numeric_support: Option<&'a language_core::float_operations::NumericTargetCapabilities>,
}

impl PreparedTargetSupply {
    /// Computes target supply demand on an accepted module using checked provider candidates.
    pub fn prepare(request: TargetSupplyRequest<'_>) -> Result<Self, Vec<Diagnostic>> {
        let module = request.module;
        Self::prepare_with_applications(request, |boundary, machine, identity| {
            module
                .interfaces
                .provider_candidates
                .iter()
                .any(|candidate| {
                    candidate.boundary == boundary
                        && candidate.candidate == machine
                        && module.identities.text(candidate.provider_identity) == Some(identity)
                })
        })
    }

    /// Computes demand during discovery before provider bodies are checked,
    /// following the lowered bodies submitted for conformance checking.
    pub fn prepare_from_lowered(
        request: TargetSupplyRequest<'_>,
        questions: &[terminal_check_tables::contracts::StaticConformanceQuestion],
    ) -> Result<Self, Vec<Diagnostic>> {
        use terminal_check_tables::contracts::StaticImplementation;

        Self::prepare_with_applications(request, |boundary, machine, identity| {
            questions.iter().any(|question| {
                question.implementation == StaticImplementation::Machine(machine)
                    && question.provider.as_ref().is_some_and(|candidate| {
                        candidate.boundary == boundary && candidate.provider_identity == identity
                    })
            })
        })
    }

    fn prepare_with_applications(
        request: TargetSupplyRequest<'_>,
        matches_application: impl Fn(BoundaryMachineId, MachineId, &str) -> bool,
    ) -> Result<Self, Vec<Diagnostic>> {
        let TargetSupplyRequest {
            purpose,
            source,
            module,
            declared,
            boundary_symbols,
            roots,
            judged,
            build,
            native_bindings,
            defaults,
            target,
            numeric_support,
        } = request;
        let scope = target.unwrap_or("<unscoped>");
        let mut refusals = (purpose == SupplyPurpose::Product)
            .then(|| unplanned_demands(module))
            .into_iter()
            .flatten()
            .map(|demand| refuse(scope, demand))
            .collect::<Vec<_>>();
        // Direct compiler primitives keep boundary rows but are not provider
        // selection slots; consumers link them directly.
        let generated_accessors = generated_accessor_boundaries(module);
        let provider_declarations = module
            .interfaces
            .boundary_machines
            .iter()
            .filter(|boundary| {
                !is_direct_compiler_primitive(boundary)
                    && !generated_accessors.contains(boundary.id)
            })
            .count();
        if provider_declarations != declared.len() {
            refusals.push(refuse(
                scope,
                "boundary declarations that differ from the requirements it was lowered from",
            ));
        }
        let defect = |reason: String| vec![refuse(scope, &format!("a call graph ({reason})"))];
        let selected_requirements = match purpose {
            SupplyPurpose::Product => explicit_build_requirements(declared, build, target),
            SupplyPurpose::CompilerInvocation => Vec::new(),
        };
        let mut roots = roots.to_vec();
        let mut root_machines = arena::IdSet::new();
        for &machine in &roots {
            root_machines.insert(machine);
        }
        for callback in &module.interfaces.callback_applications {
            if callback.entry_admitted
                && let Some(machine) = module
                    .machines
                    .iter()
                    .find(|machine| machine.declaration.as_ref() == Some(&callback.body))
                && root_machines.insert(machine.id)
            {
                roots.push(machine.id);
            }
        }
        let mut declared_by_boundary: Vec<(BoundaryMachineId, usize)> = declared
            .iter()
            .enumerate()
            .map(|(requirement_index, row)| (row.boundary, requirement_index))
            .collect();
        if declared_by_boundary.len() > 1 && !declared_by_boundary.is_sorted() {
            declared_by_boundary.sort_unstable();
        }
        let (applicable_checked_selections, applicable_native_bindings) = match target {
            Some(target_name) => {
                let checked = build
                    .iter()
                    .map(|selection| (SupplyAuthority::Build, selection))
                    .chain(
                        defaults
                            .iter()
                            .filter(|row| {
                                row.target.as_deref().is_none_or(|row| row == target_name)
                            })
                            .flat_map(|row| &row.selections)
                            .map(|selection| (SupplyAuthority::TargetDefault, selection)),
                    )
                    .filter(|(_, selection)| {
                        selection
                            .target
                            .is_none_or(|selected| selected.canonical_name() == target_name)
                    })
                    .collect::<Vec<_>>();
                let native = native_bindings
                    .iter()
                    .filter(|supply| supply.selection.target.canonical_name() == target_name)
                    .collect::<Vec<_>>();
                (checked, native)
            }
            None => (Vec::new(), Vec::new()),
        };
        // Track visited boundaries so each is decided once; `resolved` holds
        // boundaries whose provider bodies the walk continues into.
        let mut visited_boundaries = arena::IdSet::new();
        let mut resolved = Vec::<(BoundaryMachineId, MachineId)>::new();
        let mut requirements = Vec::<DemandedRequirement>::new();
        let mut numeric_machines = Vec::<DemandedNumericMachine>::new();
        // Build call analyses once since the module stays immutable during the
        // walk, adding newly resolved boundary calls each round.
        let analyses =
            terminal_semantics::synchronous_calls::call_analyses(module).map_err(defect)?;
        let mut graph = analyses.calls();
        loop {
            let scalar_roots = graph
                .scalar_evaluation_roots(&roots, target)
                .map_err(defect)?;
            let mut reached = graph
                .from_callables(
                    roots
                        .iter()
                        .copied()
                        .map(terminal_psi::TargetMachineCallable::Machine)
                        .chain(scalar_roots),
                )
                .map_err(defect)?
                .boundaries;
            reached.extend(selected_requirements.iter().copied());
            let before = resolved.len();
            for boundary in reached {
                if !visited_boundaries.insert(boundary) {
                    continue;
                }
                if let Some(declaration) = module.boundary_machine(boundary)
                    && (is_direct_compiler_primitive(declaration)
                        || generated_accessors.contains(boundary))
                {
                    if purpose == SupplyPurpose::Product
                        && declaration.numeric_intrinsic.is_some()
                        && let Some(target) = target
                    {
                        match require_numeric_support(module, declaration, target, numeric_support)
                        {
                            Ok(language_core::float_operations::NumericOperationSupport::CatalogIntrinsic) => {}
                            Ok(language_core::float_operations::NumericOperationSupport::CheckedMachine(expected)) => {
                                match locate_checked_float_machine(source, expected) {
                                    Ok(machine_symbol) => {
                                        let Some(requirement_symbol) = boundary_symbols
                                            .and_then(|table| table.get(boundary).copied())
                                        else {
                                            refusals.push(refuse(
                                                target,
                                                "a checked float operation without its source declaration",
                                            ));
                                            continue;
                                        };
                                        let realization = judged
                                            .iter()
                                            .find(|row| {
                                                row.provider == machine_symbol
                                                    && row.requirement == requirement_symbol
                                                    && matches_application(
                                                        boundary,
                                                        row.machine,
                                                        expected.machine,
                                                    )
                                            })
                                            .map(|row| row.machine);
                                        if let Some(machine) = realization {
                                            resolved.push((boundary, machine));
                                        }
                                        numeric_machines.push(DemandedNumericMachine {
                                            boundary,
                                            requirement: requirement_symbol,
                                            machine: machine_symbol,
                                            realization,
                                        });
                                    }
                                    Err(reason) => {
                                        let operation = module
                                            .identities
                                            .text(declaration.identity)
                                            .unwrap_or("<unnamed>");
                                        refusals.push(
                                            Diagnostic::error(format!(
                                                "canonical float operation `{operation}` on target `{target}`: {reason}"
                                            ))
                                            .with_refusal_kind(
                                                diagnostics::PublicationRefusalKind::UnsupportedTargetNumericOperation,
                                            ),
                                        );
                                    }
                                }
                            }
                            Ok(language_core::float_operations::NumericOperationSupport::Unsupported(_)) => {
                                unreachable!("require_numeric_support rejects unsupported operations")
                            }
                            Err(diagnostics) => refusals.extend(diagnostics),
                        }
                    }
                    continue;
                }
                let declared_position = declared_by_boundary
                    .partition_point(|(entry_boundary, _)| *entry_boundary < boundary);
                let Some(&(_, requirement_index)) = declared_by_boundary
                    .get(declared_position)
                    .filter(|(entry_boundary, _)| *entry_boundary == boundary)
                else {
                    refusals.push(refuse(
                        scope,
                        "a boundary call with no requirement declaration",
                    ));
                    continue;
                };
                let requirement = &declared[requirement_index];
                // Without a target, boundary requirements cannot pick a supply.
                let Some(target) = target else {
                    refusals.push(
                        Diagnostic::error(format!(
                            "boundary requirement `{}` requires an explicit deployment target",
                            requirement.name
                        ))
                        .with_refusal_kind(
                            diagnostics::PublicationRefusalKind::BoundaryRequiresExplicitTarget,
                        ),
                    );
                    continue;
                };
                let mut supplies = applicable_checked_selections
                    .iter()
                    .filter(|(_, selection)| names_requirement(&selection.subject, requirement))
                    .map(|&(authority, selection)| ProviderSupply {
                        authority,
                        selection: SupplySelection::Checked(selection.clone()),
                    })
                    .collect::<Vec<_>>();
                for &supply in applicable_native_bindings
                    .iter()
                    .filter(|supply| supply.selection.subject == requirement.slot)
                {
                    match supply
                        .selection
                        .requirement_identity_for(source, requirement.requirement)
                    {
                        Ok(Some(_)) => supplies.push(ProviderSupply {
                            authority: SupplyAuthority::NativeBinding,
                            selection: SupplySelection::Native(supply.clone()),
                        }),
                        Ok(None) => {}
                        Err(reason) => refusals.push(refuse(target, &reason)),
                    }
                }
                if let Err(demand) = unplanned_boundary(module, requirement) {
                    refusals.push(refuse(target, &format!("{demand} `{}`", requirement.name)));
                    continue;
                }
                let realization = choose_supply(&supplies).ok().and_then(|supply| {
                    let provider = &supply.checked()?.provider_type;
                    judged
                        .iter()
                        .find(|row| {
                            row.provider == provider.symbol
                                && row.requirement == requirement.requirement
                                && provider
                                    .application_identity
                                    .as_ref()
                                    .is_none_or(|identity| {
                                        matches_application(boundary, row.machine, identity)
                                    })
                        })
                        .map(|row| row.machine)
                });
                if let Some(machine) = realization {
                    resolved.push((boundary, machine));
                    if selected_requirements.binary_search(&boundary).is_ok()
                        && root_machines.insert(machine)
                    {
                        roots.push(machine);
                    }
                }
                requirements.push(DemandedRequirement {
                    reached: requirement.clone(),
                    supplies,
                    realization,
                });
            }
            if resolved.len() == before {
                break;
            }
            graph = graph
                .with_boundary_calls(resolved[before..].iter().copied())
                .map_err(defect)?;
        }
        if !refusals.is_empty() {
            return Err(refusals);
        }
        // Sort into module declaration order regardless of walk order.
        if requirements.len() > 1
            && !requirements.is_sorted_by_key(|requirement| requirement.reached.boundary)
        {
            requirements.sort_by_key(|requirement| requirement.reached.boundary);
        }
        if numeric_machines.len() > 1 && !numeric_machines.is_sorted_by_key(|row| row.boundary) {
            numeric_machines.sort_by_key(|row| row.boundary);
        }
        Ok(Self {
            target: target.map(str::to_owned),
            requirements,
            numeric_machines,
        })
    }

    pub fn requirements(&self) -> &[DemandedRequirement] {
        &self.requirements
    }

    pub fn numeric_machines(&self) -> &[DemandedNumericMachine] {
        &self.numeric_machines
    }
}

/// Reason a demanded requirement has no single chosen supply.
#[derive(Debug)]
pub enum UnchosenSupply<'a> {
    Unsupplied,
    Competing(Vec<&'a ProviderSupply>),
}

/// Returns the unique supply at the highest precedence level.
pub fn choose_supply(supplies: &[ProviderSupply]) -> Result<&ProviderSupply, UnchosenSupply<'_>> {
    match supplies {
        [] => return Err(UnchosenSupply::Unsupplied),
        [single] => return Ok(single),
        _ => {}
    }
    let mut best: Option<&ProviderSupply> = None;
    let mut competing = Vec::new();
    for supply in supplies {
        match best {
            None => best = Some(supply),
            Some(current) if supply.authority > current.authority => {
                best = Some(supply);
                competing.clear();
            }
            Some(current) if supply.authority == current.authority => {
                if competing.is_empty() {
                    competing.push(current);
                }
                competing.push(supply);
            }
            Some(_) => {}
        }
    }
    if !competing.is_empty() {
        return Err(UnchosenSupply::Competing(competing));
    }
    best.ok_or(UnchosenSupply::Unsupplied)
}

impl DemandedRequirement {
    /// Returns the supply that resolution chooses, if unique.
    pub fn chosen(&self) -> Option<&ProviderSupply> {
        choose_supply(&self.supplies).ok()
    }
}
