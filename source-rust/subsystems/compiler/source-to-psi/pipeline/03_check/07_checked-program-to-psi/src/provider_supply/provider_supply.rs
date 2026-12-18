// Resolves the provider implementations, native bindings, and checked float
// machines demanded by an accepted `TerminalModule` on a given deployment
// target.
//
// `PreparedTargetSupply::prepare` (post-check) and `prepare_from_lowered`
// (during discovery) run a fixed-point reachability walk over the module's
// synchronous call graph starting from `roots`, admitted callback entries, and
// explicit Build requirement selections. For each newly reached boundary:
// 1. Direct compiler primitives and generated accessor boundaries are skipped
//    as provider slots; on `SupplyPurpose::Product`, numeric intrinsics are
//    checked against `NumericTargetCapabilities` and, if realized by a checked
//    Omega float machine, linked to that machine's body.
// 2. Ordinary boundary requirements gather all applicable supplies on `target`
//    and pick a unique winner by `SupplyAuthority` precedence:
//    `Build > NativeBinding > TargetDefault`.
// 3. When the winner is a checked provider already present in `judged`, we add
//    `(boundary, machine)` to the call graph and repeat the walk so transitive
//    requirements inside the chosen provider body are discovered too. A native
//    binding satisfies its requirement as a leaf and stops the walk there.
//
// Submodules:
// - `validation`: explicit Build requirement roots, unplanned demand checks,
//   numeric support validation, and `SideTableTargetSupplyContext`.
// - `demand`: seals `SourceProviderDemand` onto a published
//   `CanonicalTerminalArtifact` after verifying canonical module identity.

// Scope boundary: this module decides *which* checked provider or native leaf
// satisfies each reached boundary requirement and verifies target numeric
// support. It never chooses registers, calling conventions, or native link
// plans. Targetless checking (`target: None`) succeeds only when zero boundary
// requirements are reached.

mod validation;

use crate::DeclaredBoundaryRequirement as ReachedBoundaryRequirement;
use diagnostics::Diagnostic;
use provider_choice_inputs::{NativeBuildSupply, ProviderSelection, TargetProviderDefaults};
use semantic_vocabulary::{BoundaryMachineId, MachineId};
mod demand;

pub use source_provider_publication::{PublishedTargetProviders, SourceProviderDemand};
use terminal_check_tables::program::SuppliedRequirement as JudgedProvider;
use terminal_psi::TerminalModule;
pub use validation::{SideTableMachineProvenance, SideTableTargetSupplyContext};
use validation::{
    explicit_build_requirements, names_requirement, refuse, require_numeric_support,
    unplanned_boundary, unplanned_demands,
};
pub(crate) use validation::{generated_accessor_boundaries, is_direct_compiler_primitive};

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
    requirements: Vec<DemandedRequirement>, // Sorted by `reached.boundary` regardless of walk discovery order.
    numeric_machines: Vec<DemandedNumericMachine>, // Sorted by `boundary`.
}

/// Product builds also resolve explicit Build requirements and native primitives.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SupplyPurpose {
    Product,
    CompilerInvocation,
}

/// Narrow source-lookup seam used by `TargetSupplyRequest` so provider supply
/// resolution does not depend directly on cloned `TypedTrees` AST tables.
pub trait TargetSupplySourceContext {
    fn locate_checked_float_machine(
        &self,
        expected: language_core::float_operations::CheckedFloatMachine,
    ) -> Result<symbols::SymbolHandle, &'static str>;

    fn native_requirement_identity(
        &self,
        selection: &provider_choice_inputs::NativeBindingSelection,
        requirement: symbols::SymbolHandle,
    ) -> Result<Option<String>, String>;
}

impl<T: TargetSupplySourceContext + ?Sized> TargetSupplySourceContext for std::sync::Arc<T> {
    fn locate_checked_float_machine(
        &self,
        expected: language_core::float_operations::CheckedFloatMachine,
    ) -> Result<symbols::SymbolHandle, &'static str> {
        (**self).locate_checked_float_machine(expected)
    }

    fn native_requirement_identity(
        &self,
        selection: &provider_choice_inputs::NativeBindingSelection,
        requirement: symbols::SymbolHandle,
    ) -> Result<Option<String>, String> {
        (**self).native_requirement_identity(selection, requirement)
    }
}

/// Source-free provider supply context for compilations without `TypedTrees`.
/// Fails closed if a checked float realization or native binding lookup is demanded.
#[derive(Debug, Clone, Copy, Default)]
pub struct SourceFreeTargetSupplyContext;

impl TargetSupplySourceContext for SourceFreeTargetSupplyContext {
    fn locate_checked_float_machine(
        &self,
        _expected: language_core::float_operations::CheckedFloatMachine,
    ) -> Result<symbols::SymbolHandle, &'static str> {
        Err("checked float realization lookup requires source declaration metadata")
    }

    fn native_requirement_identity(
        &self,
        _selection: &provider_choice_inputs::NativeBindingSelection,
        _requirement: symbols::SymbolHandle,
    ) -> Result<Option<String>, String> {
        Err("native binding requirement lookup requires source declaration metadata".into())
    }
}

pub struct TargetSupplyRequest<'a> {
    pub purpose: SupplyPurpose,
    pub source: &'a dyn TargetSupplySourceContext,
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
        let candidates = &module.interfaces.provider_candidates;
        // :SmallCandidateLinearScan
        // Most modules have <= 4 provider candidates or conformance questions;
        // scanning them inline avoids allocating and sorting a temporary key Vec.
        if candidates.len() <= 4 {
            return Self::prepare_with_applications(request, |boundary, machine, identity| {
                candidates.iter().any(|candidate| {
                    candidate.boundary == boundary
                        && candidate.candidate == machine
                        && module.identities.text(candidate.provider_identity) == Some(identity)
                })
            });
        }
        let mut application_keys: Vec<(BoundaryMachineId, MachineId, &str)> = candidates
            .iter()
            .filter_map(|candidate| {
                module
                    .identities
                    .text(candidate.provider_identity)
                    .map(|identity| (candidate.boundary, candidate.candidate, identity))
            })
            .collect();
        if application_keys.len() > 1 {
            if !application_keys.is_sorted() {
                application_keys.sort_unstable();
            }
            application_keys.dedup();
        }
        Self::prepare_with_applications(request, |boundary, machine, identity| {
            application_keys
                .binary_search(&(boundary, machine, identity))
                .is_ok()
        })
    }

    /// Computes demand during discovery before provider bodies are checked,
    /// following the lowered bodies submitted for conformance checking.
    pub fn prepare_from_lowered(
        request: TargetSupplyRequest<'_>,
        questions: &[terminal_check_tables::contracts::StaticConformanceQuestion],
    ) -> Result<Self, Vec<Diagnostic>> {
        use terminal_check_tables::contracts::StaticImplementation;

        // :SmallCandidateLinearScan
        if questions.len() <= 4 {
            return Self::prepare_with_applications(request, |boundary, machine, identity| {
                questions.iter().any(|question| {
                    question.implementation == StaticImplementation::Machine(machine)
                        && question.provider.as_ref().is_some_and(|candidate| {
                            candidate.boundary == boundary
                                && candidate.provider_identity == identity
                        })
                })
            });
        }
        let mut application_keys: Vec<(BoundaryMachineId, MachineId, &str)> = questions
            .iter()
            .filter_map(|question| {
                let StaticImplementation::Machine(machine) = question.implementation else {
                    return None;
                };
                let candidate = question.provider.as_ref()?;
                Some((
                    candidate.boundary,
                    machine,
                    candidate.provider_identity.as_str(),
                ))
            })
            .collect();
        if application_keys.len() > 1 {
            if !application_keys.is_sorted() {
                application_keys.sort_unstable();
            }
            application_keys.dedup();
        }
        Self::prepare_with_applications(request, |boundary, machine, identity| {
            application_keys
                .binary_search(&(boundary, machine, identity))
                .is_ok()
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
        let (applicable_checked_selections, mut applicable_native_bindings) = match target {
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
        if applicable_native_bindings.len() > 1 {
            let slot_key = |supply: &&NativeBuildSupply| {
                (
                    supply.selection.subject.arena_index(),
                    supply.selection.subject.generation(),
                )
            };
            if !applicable_native_bindings.is_sorted_by_key(slot_key) {
                applicable_native_bindings.sort_by_key(slot_key);
            }
        }
        // Sort `judged` by `(provider.index, provider.gen, req.index, req.gen)`
        // once before the fixed-point loop so each reached boundary probes via
        // `partition_point` instead of scanning every judged provider per round.
        let mut judged_by_pair: Vec<((u32, u32, u32, u32), usize)> = judged
            .iter()
            .enumerate()
            .map(|(judged_index, row)| {
                (
                    (
                        row.provider.arena_index(),
                        row.provider.generation(),
                        row.requirement.arena_index(),
                        row.requirement.generation(),
                    ),
                    judged_index,
                )
            })
            .collect();
        if judged_by_pair.len() > 1 && !judged_by_pair.is_sorted_by_key(|(pair_key, _)| *pair_key) {
            judged_by_pair.sort_by_key(|(pair_key, _)| *pair_key);
        }
        let find_judged_machine = |provider_symbol: symbols::SymbolHandle,
                                   requirement_symbol: symbols::SymbolHandle,
                                   boundary: BoundaryMachineId,
                                   application_identity: Option<&str>|
         -> Option<MachineId> {
            let lookup_key = (
                provider_symbol.arena_index(),
                provider_symbol.generation(),
                requirement_symbol.arena_index(),
                requirement_symbol.generation(),
            );
            let start_index =
                judged_by_pair.partition_point(|(pair_key, _)| *pair_key < lookup_key);
            judged_by_pair[start_index..]
                .iter()
                .take_while(|(pair_key, _)| *pair_key == lookup_key)
                .find_map(|&(_, judged_index)| {
                    let row = &judged[judged_index];
                    application_identity
                        .is_none_or(|identity| matches_application(boundary, row.machine, identity))
                        .then_some(row.machine)
                })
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
                                match source.locate_checked_float_machine(expected) {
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
                                        let realization = find_judged_machine(
                                            machine_symbol,
                                            requirement_symbol,
                                            boundary,
                                            Some(expected.machine),
                                        );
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
                let slot_key = (
                    requirement.slot.arena_index(),
                    requirement.slot.generation(),
                );
                let native_start = applicable_native_bindings.partition_point(|supply| {
                    (
                        supply.selection.subject.arena_index(),
                        supply.selection.subject.generation(),
                    ) < slot_key
                });
                for &supply in applicable_native_bindings[native_start..]
                    .iter()
                    .take_while(|supply| supply.selection.subject == requirement.slot)
                {
                    match source
                        .native_requirement_identity(&supply.selection, requirement.requirement)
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
                    find_judged_machine(
                        provider.symbol,
                        requirement.requirement,
                        boundary,
                        provider.application_identity.as_deref(),
                    )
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

/// Returns the unique supply at the highest precedence level without heap
/// allocation when a single winner exists.
pub fn choose_supply(supplies: &[ProviderSupply]) -> Result<&ProviderSupply, UnchosenSupply<'_>> {
    match supplies {
        [] => return Err(UnchosenSupply::Unsupplied),
        [single] => return Ok(single),
        _ => {}
    }
    // Track the single highest-precedence winner in one pass; only allocate
    // the `competing` Vec on the error path when two or more supplies tie at
    // the winning authority level.
    let mut best_supply = &supplies[0];
    let mut best_count = 1usize;
    for supply in &supplies[1..] {
        if supply.authority > best_supply.authority {
            best_supply = supply;
            best_count = 1;
        } else if supply.authority == best_supply.authority {
            best_count += 1;
        }
    }
    if best_count == 1 {
        return Ok(best_supply);
    }
    let winning_authority = best_supply.authority;
    let mut competing = Vec::with_capacity(best_count);
    for supply in supplies {
        if supply.authority == winning_authority {
            competing.push(supply);
        }
    }
    Err(UnchosenSupply::Competing(competing))
}

impl DemandedRequirement {
    /// Returns the supply that resolution chooses, if unique.
    pub fn chosen(&self) -> Option<&ProviderSupply> {
        choose_supply(&self.supplies).ok()
    }
}

#[cfg(test)]
mod supply_selection_tests {
    use super::*;
    use provider_choice_inputs::{
        ProviderApplicationId, ProviderSelectionIdentity, ProviderSelectionSubject,
    };
    use symbols::SymbolHandle;

    fn dummy_checked_supply(authority: SupplyAuthority, provider_index: u32) -> ProviderSupply {
        let identity = ProviderSelectionIdentity {
            symbol: SymbolHandle::from_parts(provider_index, 1),
            application: ProviderApplicationId::from_parts(1, 1),
            applied: false,
            application_identity: None,
            package: None,
            canonical_path: String::new(),
            authored_path: format!("Provider{provider_index}"),
        };
        let file = source_admission::SourceFile {
            source_id: source_text::SourceId(0),
            path: "/pkg/build.omg".into(),
            package_root: "/pkg".into(),
            package_identity: None,
            dependency_scope: source_provenance::DependencyScope::Product,
            origin: source_admission::SourceOrigin::User,
            resolution_stratum: source_admission::SourceResolutionStratum::Base,
            source: "machine build() {}".into(),
        };
        let activation = source_admission::RetainedDeclaration::from_retained_parts(
            file,
            source_text::Span::new(0, 7),
            symbols::SymbolKind::Machine,
        )
        .expect("retained activation");
        let origin =
            source_declarations::declaration_selection::BuildSelectionOrigin::from_retained_parts(
                activation.clone(),
                activation,
                source_text::Span::new(0, 7),
                None,
            )
            .expect("selection origin");
        ProviderSupply {
            authority,
            selection: SupplySelection::Checked(ProviderSelection {
                subject: ProviderSelectionSubject::BoundaryTrait(identity.clone()),
                provider_type: identity,
                target: None,
                record_constants: Vec::new(),
                composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
                origin,
            }),
        }
    }

    #[test]
    fn choose_supply_prefers_unique_highest_authority_over_lower_tie() {
        let supplies = [
            dummy_checked_supply(SupplyAuthority::TargetDefault, 1),
            dummy_checked_supply(SupplyAuthority::TargetDefault, 2),
            dummy_checked_supply(SupplyAuthority::Build, 3),
        ];
        let chosen = choose_supply(&supplies).expect("unique Build supply wins over default tie");
        assert_eq!(chosen.authority, SupplyAuthority::Build);
        assert_eq!(
            chosen.checked().expect("checked").provider_type.symbol,
            SymbolHandle::from_parts(3, 1)
        );
    }

    #[test]
    fn choose_supply_reports_only_highest_authority_competitors() {
        let supplies = [
            dummy_checked_supply(SupplyAuthority::TargetDefault, 1),
            dummy_checked_supply(SupplyAuthority::Build, 2),
            dummy_checked_supply(SupplyAuthority::NativeBinding, 3),
            dummy_checked_supply(SupplyAuthority::Build, 4),
        ];
        match choose_supply(&supplies) {
            Err(UnchosenSupply::Competing(competitors)) => {
                assert_eq!(competitors.len(), 2);
                assert_eq!(
                    competitors[0]
                        .checked()
                        .expect("checked")
                        .provider_type
                        .symbol,
                    SymbolHandle::from_parts(2, 1)
                );
                assert_eq!(
                    competitors[1]
                        .checked()
                        .expect("checked")
                        .provider_type
                        .symbol,
                    SymbolHandle::from_parts(4, 1)
                );
            }
            other => panic!("expected Competing Build supplies, got {other:?}"),
        }
    }
}
