//! Select the implementations and native bindings this program needs on one target.
//!
//! - [`validation`]: explicit Build requirement roots, numeric requirements and unplanned checks.
//! - [`demand`]: checked target provider demand publication.
//! - [`package_review`]: package review numeric-requirement publication.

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
pub(crate) use validation::{is_direct_compiler_primitive, is_generated_accessor_boundary};

impl crate::AcceptedTerminalSource {
    /// Finish logical body discovery without invoking a calling policy or
    /// inspecting a native plan. ABI failure cannot reopen this worklist.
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

/// An explicit checked selection outranks a target-keyed native binding;
/// either outranks the target package's default.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SupplyAuthority {
    TargetDefault,
    NativeBinding,
    Build,
}

/// One declared supply for a requirement on this target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProviderSupply {
    pub authority: SupplyAuthority,
    pub selection: SupplySelection,
}

/// A checked implementation has a body to walk; an evaluated native binding
/// supplies exactly one requirement and ends that demand path.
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

    /// How a diagnostic names this supply: its provider, or the native binding's producer.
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

/// One boundary requirement the target's entries reach and every supply
/// declared for it on this target, in declaration order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DemandedRequirement {
    pub reached: ReachedBoundaryRequirement,
    pub supplies: Vec<ProviderSupply>,
    /// The machine the module holds for the one supply settlement would
    /// choose. `None` for a native leaf, when settlement would reject, and
    /// when the chosen provider has not been judged as a root of the
    /// module yet; the walk did not continue past this requirement then.
    pub realization: Option<MachineId>,
}

/// One checked Omega machine that realizes a canonical float operation on this target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DemandedNumericMachine {
    pub boundary: BoundaryMachineId,
    pub requirement: symbols::SymbolHandle,
    pub machine: symbols::SymbolHandle,
    pub realization: Option<MachineId>,
}

/// The demand of one accepted module on one target, or with no deployment
/// selected: a targetless check has a demand only when it reaches nothing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedTargetSupply {
    target: Option<String>,
    requirements: Vec<DemandedRequirement>,
    numeric_machines: Vec<DemandedNumericMachine>,
}

/// A product must also realize explicit Build obligations and native primitives.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SupplyPurpose {
    Product,
    CompilerInvocation,
}

pub struct TargetSupplyRequest<'a> {
    pub purpose: SupplyPurpose,
    pub source: &'a crate::source_state::TypedTrees,
    /// The accepted module and the requirements it declares
    /// (`AcceptedTerminalSource::{module, boundary_requirements_declared}`).
    pub module: &'a TerminalModule,
    pub declared: &'a [ReachedBoundaryRequirement],
    /// Source declarations for all boundary rows, including direct numeric
    /// primitives realized by checked Omega machines.
    pub boundary_symbols: Option<&'a arena::IdTable<BoundaryMachineId, symbols::SymbolHandle>>,
    /// The machines of the module the Product enters: the walk's roots.
    pub roots: &'a [MachineId],
    /// The machine the module holds for each requirement of each chosen
    /// provider it judged.
    pub judged: &'a [JudgedProvider],
    /// The evaluated Build's provider selections.
    pub build: &'a [ProviderSelection],
    /// Exact native requirements and the completed Build evaluations that
    /// produced their target-specific locators.
    pub native_bindings: &'a [NativeBuildSupply],
    /// The defaults target packages retain.
    pub defaults: &'a [TargetProviderDefaults],
    /// The selected deployment, or no deployment for targetless checking.
    pub target: Option<&'a str>,
    pub numeric_support: Option<&'a language_core::float_operations::NumericTargetCapabilities>,
}

impl PreparedTargetSupply {
    /// Reach on an accepted publication uses the checked provider candidates.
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

    /// During discovery the selected provider bodies still owe their refinement
    /// judgments. Follow the exact body and application that lowering submitted
    /// for that judgment so its dependencies can enter the same source roster.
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
        // Sealed direct primitives retain their own boundary declarations,
        // but never become provider-selection slots. Their consumer joins the
        // explicit canonical requirement link when it realizes the operation.
        let provider_declarations = module
            .interfaces
            .boundary_machines
            .iter()
            .filter(|boundary| {
                !is_direct_compiler_primitive(boundary)
                    && !is_generated_accessor_boundary(module, boundary.id)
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
        for callback in &module.interfaces.callback_applications {
            if callback.entry_admitted
                && let Some(machine) = module
                    .machines
                    .iter()
                    .find(|machine| machine.declaration.as_ref() == Some(&callback.body))
                && !roots.contains(&machine.id)
            {
                roots.push(machine.id);
            }
        }
        // Every boundary the walk has met, demanded or refused, so each is
        // decided once; `resolved` holds the ones the walk continues through.
        let mut met = Vec::<BoundaryMachineId>::new();
        let mut resolved = Vec::<(BoundaryMachineId, MachineId)>::new();
        let mut requirements = Vec::<DemandedRequirement>::new();
        let mut numeric_machines = Vec::<DemandedNumericMachine>::new();
        // The module does not change while the walk runs, so its machine
        // catalog and callable values are built once in these analyses; each
        // round only applies the boundaries it resolved to the shared values.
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
                if met.contains(&boundary) {
                    continue;
                }
                met.push(boundary);
                if let Some(declaration) = module.boundary_machine(boundary)
                    && (is_direct_compiler_primitive(declaration)
                        || is_generated_accessor_boundary(module, boundary))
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
                let Some(requirement) = declared.iter().find(|row| row.boundary == boundary) else {
                    refusals.push(refuse(
                        scope,
                        "a boundary call with no requirement declaration",
                    ));
                    continue;
                };
                // No deployment is selected, so nothing says whose supply
                // this requirement would take.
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
                let mut supplies = build
                    .iter()
                    .map(|selection| (SupplyAuthority::Build, selection))
                    .chain(
                        defaults
                            .iter()
                            .filter(|row| row.target.as_deref().is_none_or(|row| row == target))
                            .flat_map(|row| &row.selections)
                            .map(|selection| (SupplyAuthority::TargetDefault, selection)),
                    )
                    .filter(|(_, selection)| {
                        selection
                            .target
                            .is_none_or(|selected| selected.canonical_name() == target)
                            && names_requirement(&selection.subject, requirement)
                    })
                    .map(|(authority, selection)| ProviderSupply {
                        authority,
                        selection: SupplySelection::Checked(selection.clone()),
                    })
                    .collect::<Vec<_>>();
                for supply in native_bindings.iter().filter(|supply| {
                    supply.selection.target.canonical_name() == target
                        && supply.selection.subject == requirement.slot
                }) {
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
                        && !roots.contains(&machine)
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
        // The module's declaration order, whatever order the walk met them in.
        requirements.sort_by_key(|requirement| requirement.reached.boundary);
        numeric_machines.sort_by_key(|row| row.boundary);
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

/// Why a demanded requirement has no chosen supply.
#[derive(Debug)]
pub enum UnchosenSupply<'a> {
    Unsupplied,
    Competing(Vec<&'a ProviderSupply>),
}

/// The one supply at the highest authority that declared any.
pub fn choose_supply(supplies: &[ProviderSupply]) -> Result<&ProviderSupply, UnchosenSupply<'_>> {
    let authority = supplies
        .iter()
        .map(|supply| supply.authority)
        .max()
        .ok_or(UnchosenSupply::Unsupplied)?;
    let mut ranked = supplies
        .iter()
        .filter(|supply| supply.authority == authority);
    let first = ranked
        .next()
        .expect("the maximum authority belongs to a supply");
    match ranked.next() {
        None => Ok(first),
        Some(second) => Err(UnchosenSupply::Competing(
            [first, second].into_iter().chain(ranked).collect(),
        )),
    }
}

impl DemandedRequirement {
    /// The supply settlement would choose, when it would choose one.
    pub fn chosen(&self) -> Option<&ProviderSupply> {
        choose_supply(&self.supplies).ok()
    }
}
