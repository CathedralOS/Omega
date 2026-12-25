// Joins checked external provider declarations from canonical Terminal Psi with
// selected provider plans without consulting source declarations, using exact
// overload identities, package ownership, binding kinds, and deployment targets
// to reconcile portable numeric and sealed native intrinsic meanings.

use build_providers::plans::{ProviderBinding, ProviderPlan, ProviderPlanRow};
use native_intrinsics::CompilerIntrinsicExecutionIdentity;
use terminal_psi::{ExternalProviderConformance, TerminalIdentityTable};

struct RequirementPlanIdentity<'a> {
    pub overload: &'a str,
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub schema: &'a str,
    pub method: &'a str,
    pub owner: &'a str,
}

impl RequirementPlanIdentity<'_> {
    fn matches(
        &self,
        plan: &ProviderPlan,
        method: &build_providers::plans::ServiceMethod,
        row: &ProviderPlanRow,
    ) -> bool {
        plan.schema.declaration.trait_package_identity == self.package
            && method.requirement_owner_package_identity == self.package
            && plan.schema.identity_text(method.requirement_identity) == self.overload
            && plan.identities.text(row.requirement_identity) == self.overload
            && plan.schema.row_binds_method(row, method, &plan.identities)
            && plan
                .schema
                .identity_text(plan.schema.declaration.trait_name)
                == self.schema
            && &*method.name == self.method
            && &*method.requirement_owner == self.owner
    }
}

fn matches_requirement_schema(
    candidate: &ExternalProviderConformance,
    identities: &TerminalIdentityTable,
    plan: &ProviderPlan,
    row: &ProviderPlanRow,
) -> bool {
    let Some(schema) = &candidate.requirement_schema else {
        return false;
    };
    let ([method], [selected_row]) = (
        plan.schema.declaration.methods.as_slice(),
        plan.rows.as_slice(),
    ) else {
        return false;
    };
    let (Some(overload), Some(schema), Some(name), Some(owner)) = (
        identities.text(candidate.requirement_identity),
        identities.text(schema.identity),
        identities.text(schema.method),
        identities.text(schema.owner),
    ) else {
        return false;
    };
    selected_row == row
        && RequirementPlanIdentity {
            overload,
            package: candidate.requirement_package,
            schema,
            method: name,
            owner,
        }
        .matches(plan, method, row)
}

// Pre-indexes `CompilerIntrinsic` conformances by callable and
// `(requirement, callable)` so multi-demand selection binary-searches a narrow
// slice instead of scanning the full provider table.
pub(crate) struct ExternalProviderIndex<'a> {
    sealed_by_callable: Vec<(&'a str, usize, &'a ExternalProviderConformance)>,
    numeric_by_req_callable: Vec<((&'a str, &'a str), usize, &'a ExternalProviderConformance)>,
}

impl<'a> ExternalProviderIndex<'a> {
    pub(crate) fn build(
        providers: &'a [ExternalProviderConformance],
        identities: &'a TerminalIdentityTable,
    ) -> Self {
        let mut sealed_by_callable = Vec::new();
        let mut numeric_by_req_callable = Vec::new();
        for (candidate_position, candidate) in providers.iter().enumerate() {
            if candidate.binding != semantic_vocabulary::ExternalBindingIdentity::CompilerIntrinsic
            {
                continue;
            }
            let Some(callable) = identities.text(candidate.realization.callable) else {
                continue;
            };
            if candidate.sealed_intrinsic.is_some() {
                sealed_by_callable.push((callable, candidate_position, candidate));
            }
            if candidate.numeric_intrinsic.is_some()
                && let Some(requirement) = identities.text(candidate.requirement.identity())
            {
                numeric_by_req_callable.push((
                    (requirement, callable),
                    candidate_position,
                    candidate,
                ));
            }
        }
        if sealed_by_callable.len() > 1
            && !sealed_by_callable.is_sorted_by_key(|&(callable, candidate_position, _)| {
                (callable, candidate_position)
            })
        {
            sealed_by_callable.sort_unstable_by_key(|&(callable, candidate_position, _)| {
                (callable, candidate_position)
            });
        }
        if numeric_by_req_callable.len() > 1
            && !numeric_by_req_callable
                .is_sorted_by_key(|&(key, candidate_position, _)| (key, candidate_position))
        {
            numeric_by_req_callable
                .sort_unstable_by_key(|&(key, candidate_position, _)| (key, candidate_position));
        }
        Self {
            sealed_by_callable,
            numeric_by_req_callable,
        }
    }

    fn sealed_candidates(
        &self,
        callable: &str,
    ) -> &[(&'a str, usize, &'a ExternalProviderConformance)] {
        let start = self
            .sealed_by_callable
            .partition_point(|&(key, _, _)| key < callable);
        let len = self.sealed_by_callable[start..].partition_point(|&(key, _, _)| key == callable);
        &self.sealed_by_callable[start..start + len]
    }

    fn numeric_candidates(
        &self,
        requirement: &str,
        callable: &str,
    ) -> &[((&'a str, &'a str), usize, &'a ExternalProviderConformance)] {
        let target = (requirement, callable);
        let start = self
            .numeric_by_req_callable
            .partition_point(|&(key, _, _)| key < target);
        let len =
            self.numeric_by_req_callable[start..].partition_point(|&(key, _, _)| key == target);
        &self.numeric_by_req_callable[start..start + len]
    }
}

fn finish_numeric_selection<'a>(
    mut candidates: impl Iterator<Item = &'a ExternalProviderConformance>,
    identities: &TerminalIdentityTable,
    requirement: &str,
    realization: Option<&str>,
    plan: &ProviderPlan,
) -> Result<Option<&'a ExternalProviderConformance>, String> {
    let candidate = candidates.next();
    if let (Some(first), Some(second)) = (candidate, candidates.next()) {
        return Err(format!(
            "selected numeric provider does not rejoin one canonical external satisfaction: \
             plan `{}`, target `{}`, requirement `{requirement}`, selected realization {realization:?}; \
             first realization {:?}, semantic declaration {:?}, target {:?}, provider {:?}, record {first:?}; \
             second realization {:?}, semantic declaration {:?}, target {:?}, provider {:?}, record {second:?}",
            plan.name,
            plan.target,
            identities.text(first.realization.machine.identity()),
            identities.text(first.realization.semantic_declaration),
            first.target,
            first
                .provider
                .as_ref()
                .and_then(|provider| identities.text(provider.declaration.identity())),
            identities.text(second.realization.machine.identity()),
            identities.text(second.realization.semantic_declaration),
            second.target,
            second
                .provider
                .as_ref()
                .and_then(|provider| identities.text(provider.declaration.identity())),
        ));
    }
    if let Some(candidate) = candidate {
        candidate.validate(identities)?;
    }
    Ok(candidate)
}

pub(super) fn selected_numeric_provider<'a>(
    providers: &'a [ExternalProviderConformance],
    identities: &TerminalIdentityTable,
    requirement: &str,
    realization: Option<&str>,
    plan: &ProviderPlan,
    row: &ProviderPlanRow,
) -> Result<Option<&'a ExternalProviderConformance>, String> {
    let ProviderBinding::CompilerIntrinsic { machine } = &row.binding else {
        return Err("numeric provider does not select an external compiler intrinsic".into());
    };
    let candidates = providers.iter().filter(|candidate| {
        identities.text(candidate.requirement.identity()) == Some(requirement)
            && realization.is_none_or(|realization| {
                identities.text(candidate.realization.machine.identity()) == Some(realization)
            })
            && matches_external_selection(candidate, identities, plan, row, machine)
    });
    finish_numeric_selection(candidates, identities, requirement, realization, plan)
}

pub(super) fn selected_numeric_provider_indexed<'a>(
    index: &ExternalProviderIndex<'a>,
    identities: &TerminalIdentityTable,
    requirement: &str,
    realization: Option<&str>,
    plan: &ProviderPlan,
    row: &ProviderPlanRow,
) -> Result<Option<&'a ExternalProviderConformance>, String> {
    let ProviderBinding::CompilerIntrinsic { machine } = &row.binding else {
        return Err("numeric provider does not select an external compiler intrinsic".into());
    };
    let candidates = index
        .numeric_candidates(requirement, machine)
        .iter()
        .map(|&(_, _, candidate)| candidate)
        .filter(|candidate| {
            realization.is_none_or(|realization| {
                identities.text(candidate.realization.machine.identity()) == Some(realization)
            }) && matches_external_selection(candidate, identities, plan, row, machine)
        });
    finish_numeric_selection(candidates, identities, requirement, realization, plan)
}

pub fn matches_external_selection(
    candidate: &ExternalProviderConformance,
    identities: &TerminalIdentityTable,
    plan: &ProviderPlan,
    row: &ProviderPlanRow,
    machine: &str,
) -> bool {
    candidate.numeric_intrinsic.is_some()
        && candidate.binding == semantic_vocabulary::ExternalBindingIdentity::CompilerIntrinsic
        && candidate.requirement_package == plan.schema.declaration.trait_package_identity
        && candidate.realization_package == plan.origin_package_identity
        && candidate
            .target
            .as_ref()
            .is_none_or(|target| target.as_ref() == plan.target.as_ref())
        && match &candidate.provider {
            Some(provider) => {
                provider.package == plan.provider_type_package_identity
                    && identities.text(provider.identity) == Some(plan.provider_type.as_ref())
            }
            None => plan.provider_type.is_empty() && plan.provider_type_package_identity.is_none(),
        }
        && identities.text(candidate.realization.callable) == Some(machine)
        && identities.text(candidate.requirement_identity)
            == Some(plan.identities.text(row.requirement_identity))
        && matches_requirement_schema(candidate, identities, plan, row)
}

pub fn reconcile_numeric_meaning(
    meaning: Option<numerics::intrinsics::NumericIntrinsic>,
    selected: Option<CompilerIntrinsicExecutionIdentity>,
) -> Result<(), &'static str> {
    use CompilerIntrinsicExecutionIdentity as Execution;
    match (
        meaning,
        selected,
        selected.is_some_and(Execution::is_numeric),
    ) {
        (Some(meaning), Some(execution), _)
            if meaning.signature().is_some() && Execution::from(meaning) == execution =>
        {
            Ok(())
        }
        (None, _, false) => Ok(()),
        _ => Err("numeric meaning disagrees with selected provider custody"),
    }
}

/// Project an admitted native declaration's meaning without reopening source.
/// Unsupported targets refuse here; the numeric declaration path is unchanged.
pub fn canonical_external_execution(
    declaration: &ExternalProviderConformance,
    target: &str,
) -> Result<Option<CompilerIntrinsicExecutionIdentity>, String> {
    if declaration
        .target
        .as_deref()
        .is_some_and(|declared| declared != target)
    {
        return Err("native intrinsic declaration belongs to another target".into());
    }
    if (declaration.sealed_intrinsic.is_some() || declaration.numeric_intrinsic.is_some())
        && declaration.binding != semantic_vocabulary::ExternalBindingIdentity::CompilerIntrinsic
    {
        return Err("canonical intrinsic meaning has another native binding mechanism".into());
    }
    if declaration.sealed_intrinsic.is_some() && declaration.numeric_intrinsic.is_some() {
        return Err("native intrinsic has two different canonical meanings".into());
    }
    if let Some(numeric) = declaration.numeric_intrinsic {
        return Ok(Some(numeric.into()));
    }
    declaration
        .sealed_intrinsic
        .map(|meaning| sealed_native_execution(meaning, target))
        .transpose()
}

fn sealed_native_execution(
    meaning: terminal_psi::TerminalSealedNativeIntrinsic,
    target: &str,
) -> Result<CompilerIntrinsicExecutionIdentity, String> {
    use CompilerIntrinsicExecutionIdentity as Execution;
    use language_core::sealed_intrinsics::{FixedImageOperation, HostedOperation, WasmOperation};
    use terminal_psi::TerminalSealedNativeIntrinsic;
    Ok(match meaning {
        TerminalSealedNativeIntrinsic::Hosted(operation) => {
            if target::HostedIntrinsicBundle::from_target_name(target).is_none() {
                return Err("hosted intrinsic has no closed realization for this target".into());
            }
            match operation {
                HostedOperation::ProcessExit => Execution::HostedExitProcessI32,
                HostedOperation::ConsoleReadByte => {
                    return Err(
                        "sealed byte-read intrinsic is retired; use a checked byte-input provider"
                            .into(),
                    );
                }
                HostedOperation::ConsoleWriteByte => Execution::HostedWriteByteI32,
            }
        }
        TerminalSealedNativeIntrinsic::FixedImage(operation) => {
            if target != FixedImageOperation::TARGET {
                return Err("fixed-image intrinsic belongs to another target".into());
            }
            match operation {
                FixedImageOperation::ProgramImageRetainedSuffixStart => {
                    Execution::ProgramImageRetainedSuffixStart
                }
            }
        }
        TerminalSealedNativeIntrinsic::Wasm(operation) => {
            if !WasmOperation::is_wasm_target(target) {
                return Err("Wasm intrinsic belongs to WebAssembly targets".into());
            }
            match operation {
                WasmOperation::MemoryGrow => Execution::WasmMemoryGrow,
                WasmOperation::AtomicWait32 => Execution::WasmAtomicWait32,
                WasmOperation::AtomicWait64 | WasmOperation::AtomicCellWait64 => {
                    Execution::WasmAtomicWait64
                }
                WasmOperation::AtomicNotify | WasmOperation::AtomicCellNotify => {
                    Execution::WasmAtomicNotify
                }
            }
        }
    })
}

/// A physical selection must keep the meaning carried by its exact checked row.
pub(super) fn reconcile_sealed_execution(
    expected: CompilerIntrinsicExecutionIdentity,
    retained: Option<CompilerIntrinsicExecutionIdentity>,
) -> Result<CompilerIntrinsicExecutionIdentity, &'static str> {
    if retained.is_some_and(|retained| retained != expected) {
        return Err("retained compiler execution differs from the admitted sealed native meaning");
    }
    Ok(expected)
}

fn matches_sealed_native_candidate(
    candidate: &ExternalProviderConformance,
    identities: &TerminalIdentityTable,
    required_or_realized_declaration: &str,
    realization: Option<&str>,
    plan: &ProviderPlan,
    machine: &str,
) -> bool {
    candidate.sealed_intrinsic.is_some()
        && candidate.binding == semantic_vocabulary::ExternalBindingIdentity::CompilerIntrinsic
        && candidate.realization_package == plan.origin_package_identity
        && candidate
            .target
            .as_deref()
            .is_none_or(|target| target == plan.target.as_ref())
        && match &candidate.provider {
            Some(provider) => {
                provider.package == plan.provider_type_package_identity
                    && identities.text(provider.identity) == Some(plan.provider_type.as_ref())
            }
            None => plan.provider_type.is_empty() && plan.provider_type_package_identity.is_none(),
        }
        && identities.text(candidate.realization.callable) == Some(machine)
        && (identities.text(candidate.requirement.identity())
            == Some(required_or_realized_declaration)
            || identities.text(candidate.realization.machine.identity())
                == Some(required_or_realized_declaration))
        && realization.is_none_or(|realization| {
            identities.text(candidate.realization.machine.identity()) == Some(realization)
        })
}

fn finish_sealed_selection<'a>(
    mut rows: impl Iterator<Item = &'a ExternalProviderConformance>,
    identities: &TerminalIdentityTable,
) -> Result<Option<&'a ExternalProviderConformance>, String> {
    let row = rows.next();
    if rows.next().is_some() {
        return Err("selected sealed intrinsic has competing checked external declarations".into());
    }
    if let Some(row) = row {
        row.validate(identities)?;
    }
    Ok(row)
}

pub fn selected_sealed_native_provider<'a>(
    providers: &'a [ExternalProviderConformance],
    identities: &TerminalIdentityTable,
    required_or_realized_declaration: &str,
    realization: Option<&str>,
    plan: &ProviderPlan,
    row: &ProviderPlanRow,
) -> Result<Option<&'a ExternalProviderConformance>, String> {
    let ProviderBinding::CompilerIntrinsic { machine } = &row.binding else {
        return Err("selected intrinsic row has another binding mechanism".into());
    };
    let rows = providers.iter().filter(|candidate| {
        matches_sealed_native_candidate(
            candidate,
            identities,
            required_or_realized_declaration,
            realization,
            plan,
            machine.as_ref(),
        )
    });
    finish_sealed_selection(rows, identities)
}

pub(super) fn selected_sealed_native_provider_indexed<'a>(
    index: &ExternalProviderIndex<'a>,
    identities: &TerminalIdentityTable,
    required_or_realized_declaration: &str,
    realization: Option<&str>,
    plan: &ProviderPlan,
    row: &ProviderPlanRow,
) -> Result<Option<&'a ExternalProviderConformance>, String> {
    let ProviderBinding::CompilerIntrinsic { machine } = &row.binding else {
        return Err("selected intrinsic row has another binding mechanism".into());
    };
    let rows = index
        .sealed_candidates(machine.as_ref())
        .iter()
        .map(|&(_, _, candidate)| candidate)
        .filter(|candidate| {
            matches_sealed_native_candidate(
                candidate,
                identities,
                required_or_realized_declaration,
                realization,
                plan,
                machine.as_ref(),
            )
        });
    finish_sealed_selection(rows, identities)
}

#[cfg(test)]
mod sealed_execution_tests {
    use super::{reconcile_sealed_execution, sealed_native_execution};
    use language_core::sealed_intrinsics::{FixedImageOperation, HostedOperation, WasmOperation};
    use native_intrinsics::CompilerIntrinsicExecutionIdentity as Execution;
    use terminal_psi::TerminalSealedNativeIntrinsic as Meaning;

    #[test]
    fn obsolete_two_case_read_intrinsic_has_no_hosted_execution() {
        for target in ["linux_x86_64", "linux_arm64", "macos_x86_64", "macos_arm64"] {
            let error =
                sealed_native_execution(Meaning::Hosted(HostedOperation::ConsoleReadByte), target)
                    .unwrap_err();
            assert!(
                error.contains("sealed byte-read intrinsic is retired"),
                "{target}: {error}"
            );
        }
    }

    #[test]
    fn selected_sealed_execution_preserves_exact_meaning_and_target() {
        let exit =
            sealed_native_execution(Meaning::Hosted(HostedOperation::ProcessExit), "macos_arm64")
                .unwrap();
        assert_eq!(exit, Execution::HostedExitProcessI32);
        assert_eq!(reconcile_sealed_execution(exit, Some(exit)).unwrap(), exit);
        assert!(reconcile_sealed_execution(exit, Some(Execution::HostedWriteByteI32)).is_err());
        assert_eq!(reconcile_sealed_execution(exit, None).unwrap(), exit);
        assert!(
            sealed_native_execution(Meaning::Hosted(HostedOperation::ProcessExit), "uefi_x86_64")
                .is_err()
        );
        for (operation, execution) in [(
            FixedImageOperation::ProgramImageRetainedSuffixStart,
            Execution::ProgramImageRetainedSuffixStart,
        )] {
            let meaning = Meaning::FixedImage(operation);
            assert_eq!(
                sealed_native_execution(meaning, "uefi_x86_64").unwrap(),
                execution
            );
            for hosted in [
                "linux_x86_64",
                "linux_arm64",
                "macos_arm64",
                "windows_x86_64",
            ] {
                assert!(
                    sealed_native_execution(meaning, hosted).is_err(),
                    "{hosted}"
                );
            }
        }
        for (operation, execution) in [
            (WasmOperation::MemoryGrow, Execution::WasmMemoryGrow),
            (WasmOperation::AtomicWait32, Execution::WasmAtomicWait32),
            (WasmOperation::AtomicWait64, Execution::WasmAtomicWait64),
            (WasmOperation::AtomicNotify, Execution::WasmAtomicNotify),
            (WasmOperation::AtomicCellWait64, Execution::WasmAtomicWait64),
            (WasmOperation::AtomicCellNotify, Execution::WasmAtomicNotify),
        ] {
            let meaning = Meaning::Wasm(operation);
            assert_eq!(
                sealed_native_execution(meaning, "wasm32_wasi").unwrap(),
                execution
            );
            assert_eq!(
                sealed_native_execution(meaning, "wasm64_freestanding").unwrap(),
                execution
            );
            assert!(sealed_native_execution(meaning, "linux_x86_64").is_err());
        }
    }
}
