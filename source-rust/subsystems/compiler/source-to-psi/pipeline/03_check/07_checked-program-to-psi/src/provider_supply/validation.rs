//! Explicit Build requirement roots, unplanned boundary checks and numeric machine matching.

use diagnostics::Diagnostic;
use provider_choice_inputs::{ProviderSelection, ProviderSelectionSubject};
use semantic_vocabulary::BoundaryMachineId;
use terminal_psi::TerminalModule;

use super::ReachedBoundaryRequirement;

pub(super) fn refuse(target: &str, demand: &str) -> Diagnostic {
    Diagnostic::error(format!(
        "no product route yet: target preparation for `{target}`: the accepted module demands {demand}, which has no provider or calling plan on this route"
    ))
    .with_refusal_kind(diagnostics::PublicationRefusalKind::TargetProviderValidationFailed)
}

/// Exact explicit Build obligations for one deployment. Defaults and unselected
/// declarations contribute no roots. Applied selections cannot name an unapplied
/// declaration; indexed identities retain both arena coordinates and generations.
pub fn explicit_build_requirements(
    declared: &[ReachedBoundaryRequirement],
    build: &[ProviderSelection],
    target: Option<&str>,
) -> Vec<BoundaryMachineId> {
    if declared.is_empty() || build.is_empty() {
        return Vec::new();
    }
    let mut selections = build
        .iter()
        .filter(|selection| {
            selection
                .target
                .is_none_or(|selected| Some(selected.canonical_name()) == target)
        })
        .flat_map(|selection| selection_declarations(&selection.subject))
        .collect::<Vec<_>>();
    if selections.is_empty() {
        return Vec::new();
    }
    if selections.len() > 1 {
        if !selections.is_sorted() {
            selections.sort_unstable();
        }
        selections.dedup();
    }
    let mut requirements = declared
        .iter()
        .filter(|requirement| {
            requirement
                .selection_declarations()
                .any(|key| selections.binary_search(&key).is_ok())
        })
        .map(|requirement| requirement.boundary)
        .collect::<Vec<_>>();
    if requirements.len() > 1 {
        if !requirements.is_sorted() {
            requirements.sort_unstable();
        }
        requirements.dedup();
    }
    requirements
}

/// A selection names a requirement through the boundary trait that owns it,
/// through the requirement itself, or through an operator family holding it.
/// Declarations are compared by identity, never by spelling.
pub(super) fn names_requirement(
    subject: &ProviderSelectionSubject,
    requirement: &ReachedBoundaryRequirement,
) -> bool {
    selection_declarations(subject).any(|selected| {
        requirement
            .selection_declarations()
            .any(|declared| declared == selected)
    })
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum SelectionDeclarationKey<'a> {
    Slot(u32, u32, Option<&'a str>),
    Requirement(u32, u32, Option<&'a str>),
}

impl<'a> SelectionDeclarationKey<'a> {
    fn slot(symbol: symbols::SymbolHandle, application: Option<&'a str>) -> Self {
        Self::Slot(symbol.arena_index(), symbol.generation(), application)
    }

    fn requirement(symbol: symbols::SymbolHandle, application: Option<&'a str>) -> Self {
        Self::Requirement(symbol.arena_index(), symbol.generation(), application)
    }
}

impl ReachedBoundaryRequirement {
    fn selection_declarations(&self) -> impl Iterator<Item = SelectionDeclarationKey<'_>> {
        // A whole-trait choice covers its members. A choice for Reading<17>
        // covers only the members whose receiver has that same application.
        let declared = [
            SelectionDeclarationKey::slot(self.slot, None),
            SelectionDeclarationKey::requirement(self.requirement, None),
        ];
        let applied = self.application.as_ref().map(|application| {
            [
                SelectionDeclarationKey::slot(self.slot, Some(&application.receiving_trait)),
                SelectionDeclarationKey::requirement(
                    application.template,
                    Some(&application.callable),
                ),
            ]
        });
        declared.into_iter().chain(applied.into_iter().flatten())
    }
}

fn selection_declarations(
    subject: &ProviderSelectionSubject,
) -> impl Iterator<Item = SelectionDeclarationKey<'_>> {
    let (single, family) = match subject {
        ProviderSelectionSubject::BoundaryTrait(identity) => (
            Some(SelectionDeclarationKey::slot(
                identity.symbol,
                identity.application_identity.as_deref(),
            )),
            &[] as &[_],
        ),
        ProviderSelectionSubject::BoundaryRequirement(identity) => (
            Some(SelectionDeclarationKey::requirement(
                identity.symbol,
                identity.application_identity.as_deref(),
            )),
            &[] as &[_],
        ),
        ProviderSelectionSubject::BoundaryOperatorFamily(family) => (None, family.coordinates()),
    };
    single.into_iter().chain(
        family
            .iter()
            .map(|coordinate| SelectionDeclarationKey::requirement(coordinate.symbol, None)),
    )
}

/// The module-level demand tables whose rows need a plan this route cannot
/// form yet. Each is named for what a program asked for, and an empty table
/// asks for nothing. Checked candidate declarations are inventory: reached
/// choices join them through canonical realization and its actual execution
/// inputs. They introduce no instance demand of their own. Calling requests
/// record checked policy declarations; their presence creates no provider
/// demand. For an activated schema, execution preparation evaluates its policy
/// for the exact application and target before realization uses the plan.
pub(super) fn unplanned_demands(module: &TerminalModule) -> Vec<&'static str> {
    [
        (
            !module.interfaces.provider_instance_requirements.is_empty(),
            "a provider instance",
        ),
        (
            !module.interfaces.boundary_application_candidates.is_empty()
                || !module.interfaces.boundary_application_demands.is_empty(),
            "an applied boundary requirement",
        ),
        (
            module
                .interfaces
                .callback_applications
                .iter()
                .any(|cb| !cb.entry_admitted || cb.boundary.is_none())
                || !module
                    .interfaces
                    .installed_interrupt_registrations
                    .is_empty(),
            "a callback",
        ),
        (
            module
                .execution
                .task_activation_demands
                .iter()
                .any(|demand| match demand.origin {
                    terminal_psi::TerminalActivationOrigin::TaskRuntime(_) => true,
                    terminal_psi::TerminalActivationOrigin::Caller(_) => false,
                }),
            "a task activation",
        ),
    ]
    .into_iter()
    .filter_map(|(demanded, name)| demanded.then_some(name))
    .collect()
}

/// A reached requirement is plannable as a provider slot only when the
/// module declares it as an ordinary provider-executed requirement that
/// returns normally.
pub(super) fn unplanned_boundary(
    module: &TerminalModule,
    requirement: &ReachedBoundaryRequirement,
) -> Result<(), &'static str> {
    let declaration = module
        .boundary_machine(requirement.boundary)
        .ok_or("the undeclared boundary")?;
    if declaration.numeric_intrinsic.is_some() {
        return Err("the compiler numeric intrinsic");
    }
    if declaration.role != terminal_psi::BoundaryDeclarationRole::Callable {
        return Err("the contract-evidence boundary");
    }
    if declaration.declaration.as_ref().is_some_and(|callable| {
        callable.execution != terminal_psi::CheckedBoundaryExecution::Provider
    }) {
        return Err("the compiler-executed boundary");
    }
    Ok(())
}

/// This classification consumes an already checked declaration; it grants no
/// native execution. Target realization independently rejoins its core link.
pub(crate) fn is_direct_compiler_primitive(
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> bool {
    boundary.declaration.as_ref().is_some_and(|declaration| {
        matches!(
            declaration.execution,
            terminal_psi::CheckedBoundaryExecution::HostedPrimitive { .. }
                | terminal_psi::CheckedBoundaryExecution::NumericPrimitive
                | terminal_psi::CheckedBoundaryExecution::LayoutTargetFacts
                | terminal_psi::CheckedBoundaryExecution::AccessInitialize
                | terminal_psi::CheckedBoundaryExecution::AccessMoveOut
                | terminal_psi::CheckedBoundaryExecution::AccessRelocate
                | terminal_psi::CheckedBoundaryExecution::AccessView
                | terminal_psi::CheckedBoundaryExecution::EmptyRunRelease
                | terminal_psi::CheckedBoundaryExecution::RunPartition(_)
                | terminal_psi::CheckedBoundaryExecution::RunSlice(_)
                | terminal_psi::CheckedBoundaryExecution::ByteRun(_)
                | terminal_psi::CheckedBoundaryExecution::ZeroedRun { .. }
                | terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptInstall
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptContext
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptBeginCompletion
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptFinishCompletion
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptArrivalFrame
        )
    })
}

/// Collect all compiler-generated accessor boundaries from `access_view_plans`
/// once into a dense bitset so loops over boundary declarations check membership
/// in O(1) instead of rescanning every plan, field, and operation.
pub(crate) fn generated_accessor_boundaries(
    module: &TerminalModule,
) -> arena::IdSet<semantic_vocabulary::BoundaryMachineId> {
    let mut accessor_boundaries = arena::IdSet::new();
    for plan in &module.access.access_view_plans {
        for field in &plan.fields {
            for operation in &field.operations {
                accessor_boundaries.insert(operation.boundary);
            }
        }
    }
    accessor_boundaries
}

// Source closure observes the target's declared support only. It never obtains
// a register, calling convention or native plan from this observation.
pub(super) fn require_numeric_support(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    target: &str,
    support: Option<&language_core::float_operations::NumericTargetCapabilities>,
) -> Result<language_core::float_operations::NumericOperationSupport, Vec<Diagnostic>> {
    use language_core::float_operations::NumericOperationSupport;

    let fail =
        |reason: &str| {
            vec![Diagnostic::error(reason).with_refusal_kind(
                diagnostics::PublicationRefusalKind::TargetProviderValidationFailed,
            )]
        };
    if boundary.numeric_intrinsic.is_none() {
        return Err(fail("numeric primitive lost its semantic meaning"));
    }
    let support = support
        .filter(|support| support.target == target)
        .ok_or_else(|| fail("numeric primitive has no recognized target"))?;
    let requirement = module
        .identities
        .text(boundary.identity)
        .filter(|identity| !identity.is_empty())
        .ok_or_else(|| fail("numeric primitive lost its exact declaration identity"))?;
    let support = support
        .support_for(requirement)
        .ok_or_else(|| fail("numeric primitive has no canonical target realization entry"))?;
    match support {
        NumericOperationSupport::Unsupported(constraint) => Err(vec![
            Diagnostic::error(format!(
                "canonical float operation `{requirement}` has no realization on target `{target}`: {constraint}"
            ))
            .with_refusal_kind(
                diagnostics::PublicationRefusalKind::UnsupportedTargetNumericOperation,
            ),
        ]),
        supported => Ok(supported),
    }
}

impl super::TargetSupplySourceContext for crate::source_state::FrozenTypedTrees {
    fn locate_checked_float_machine(
        &self,
        expected: language_core::float_operations::CheckedFloatMachine,
    ) -> Result<symbols::SymbolHandle, &'static str> {
        locate_checked_float_machine(self, expected)
    }

    fn native_requirement_identity(
        &self,
        selection: &provider_choice_inputs::NativeBindingSelection,
        requirement: symbols::SymbolHandle,
    ) -> Result<Option<String>, String> {
        selection.requirement_identity_for(self, requirement)
    }
}

impl super::TargetSupplySourceContext for crate::source_state::TypedTrees {
    fn locate_checked_float_machine(
        &self,
        expected: language_core::float_operations::CheckedFloatMachine,
    ) -> Result<symbols::SymbolHandle, &'static str> {
        locate_checked_float_machine(self, expected)
    }

    fn native_requirement_identity(
        &self,
        selection: &provider_choice_inputs::NativeBindingSelection,
        requirement: symbols::SymbolHandle,
    ) -> Result<Option<String>, String> {
        selection.requirement_identity_for(self, requirement)
    }
}

pub(super) fn locate_checked_float_machine(
    source: &crate::source_state::TypedTrees,
    expected: language_core::float_operations::CheckedFloatMachine,
) -> Result<symbols::SymbolHandle, &'static str> {
    let expected_digest = expected
        .file
        .core_revision_digest()
        .ok_or("checked float machine file has no canonical core revision digest")?;
    let mut matches = source.machines().iter().filter(|machine| {
        if !machine.body_is_present {
            return false;
        }
        let Some(span) = source.symbols.symbol_provenance_source_span(machine.symbol) else {
            return false;
        };
        let Some(file) = source.symbols.source_file(span) else {
            return false;
        };
        if !file.origin.is_toolchain()
            || !source
                .symbols
                .toolchain_source_identity_digest(file.source_id)
                .is_ok_and(|digest| digest == *expected_digest)
        {
            return false;
        }
        source.symbols.display_path(machine.symbol, "::") == expected.machine
    });
    match (matches.next(), matches.next()) {
        (Some(machine), None) => Ok(machine.symbol),
        _ => Err("checked float realization machine is missing or ambiguous in bundled core"),
    }
}
