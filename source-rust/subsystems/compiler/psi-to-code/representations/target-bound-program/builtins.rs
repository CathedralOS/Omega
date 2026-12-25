//! Builtins selected for reachable Psi boundaries, before native instruction selection.
// Role: reconciles selected compiler-builtin provider plans against direct boundary custody or external realizations before native instruction selection.
use build_providers::plans::{ProviderPlan, ServiceSchema};
use build_providers::selections::SelectedProviderPlanFacts;
use diagnostics::Diagnostic;
use native_intrinsics::CompilerIntrinsicExecutionIdentity;
use provider_correspondence::external_providers::reconcile_numeric_meaning;
use provider_correspondence::{CompilerIntrinsicPlanProvenance, selected_external_execution};
use semantic_vocabulary::{BoundaryMachineId, IeeeFloatFormat};
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedCompilerBuiltin {
    requirement: Arc<str>, // Terminal requirement identity satisfied by this builtin.
    plan_index: usize,     // Index into `selection.plans()`.
    selection: Arc<SelectedProviderPlanFacts>, // Owning provider selection; retained so `belongs_to` checks full provenance, not just ABI digest.
    artifact: terminal_psi::TerminalPsiIdentity, // Canonical artifact identity this boundary belongs to.
    boundary: BoundaryMachineId,                 // Reached boundary machine lowered as a builtin.
    // A selected row can lack a closed identity. The receiving callable refuses
    // it when its execution actually reaches this boundary.
    identity: Option<CompilerIntrinsicExecutionIdentity>,
    format: Option<IeeeFloatFormat>, // IEEE float format derived from `boundary.numeric_intrinsic`, if numeric.
    satisfied_schema: Option<ServiceSchema>, // Present only when the semantic schema differs from `plan().schema`.
}

impl SelectedCompilerBuiltin {
    pub fn select<'a, S: AsRef<str>>(
        selected: &'a Arc<SelectedProviderPlanFacts>,
        provenance: impl ExactSizeIterator<Item = CompilerIntrinsicPlanProvenance<'a>>,
        demanded_boundaries: &[S],
        artifact: terminal_codec::TerminalArtifactView<'_>,
        direct_leaves: &[direct_boundary_bindings::DirectBoundaryLeaf],
    ) -> Result<Vec<Self>, Vec<Diagnostic>> {
        let module = artifact.module();
        let plans = selected.plans();
        let mut direct_by_name: Vec<(&str, usize)> = direct_leaves
            .iter()
            .enumerate()
            .map(|(position, leaf)| (leaf.plan.name.as_ref(), position))
            .collect();
        if direct_by_name.len() > 1 && !direct_by_name.is_sorted_by_key(|&(name, _)| name) {
            direct_by_name.sort_unstable_by_key(|&(name, _)| name);
        }
        let mut builtins = Vec::new();
        provider_correspondence::intrinsic_selection::visit_selected_intrinsics(
            selected,
            provenance,
            demanded_boundaries,
            module,
            |requirement, selected_row, boundary, callable| {
                // The selected direct call already records its declaration and target
                // implementation. Validate that evidence here instead of asking an
                // external provider to supply it again.
                let plan = &plans[selected_row.plan_index];
                let start = direct_by_name.partition_point(|&(name, _)| name < plan.name.as_ref());
                let mut direct = direct_by_name[start..]
                    .iter()
                    .take_while(|&&(name, _)| name == plan.name.as_ref())
                    .map(|&(_, position)| &direct_leaves[position])
                    .filter(|leaf| &leaf.plan == plan);
                let direct = match (direct.next(), direct.next()) {
                    (leaf, None) => leaf,
                    _ => {
                        return Err(Diagnostic::error(
                            "compiler-builtin proposal has competing direct callable custody",
                        )
                        .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid));
                    }
                };
                let identity = if let Some(leaf) = direct {
                    leaf.validate_bound_calling_custody(module).and_then(|()| {
                        if &leaf.satisfied_schema != selected_row.semantic_schema
                            || leaf.execution
                                != direct_boundary_bindings::DirectBoundaryExecution::Intrinsic(
                                    selected_row.execution,
                                )
                        {
                            return Err("direct callable settlement changes its retained schema or execution".into());
                        }
                        Ok(selected_row.execution)
                    })
                } else {
                    selected_external_execution(
                        &module.interfaces.external_providers,
                        &module.identities,
                        &callable.source.machine,
                        plan,
                        selected_row.row,
                        selected_row.execution,
                        selected_row.external_realization,
                    )
                }
                .map_err(|reason| {
                    Diagnostic::error(format!("Terminal boundary `{requirement}` {reason}")).with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid)
                })?;
                reconcile_numeric_meaning(boundary.numeric_intrinsic, identity).map_err(
                    |reason| {
                        Diagnostic::error(format!("Terminal boundary `{requirement}` {reason}"))
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::NativeProposalInvalid,
                            )
                    },
                )?;
                let format = boundary
                    .numeric_intrinsic
                    .and_then(|meaning| meaning.builtin_format())
                    .map(Into::into);
                builtins.push(Self {
                    requirement: Arc::from(selected_row.requirement_identity),
                    plan_index: selected_row.plan_index,
                    selection: Arc::clone(selected),
                    artifact: artifact.identity(),
                    boundary: boundary.id,
                    identity,
                    format,
                    satisfied_schema: (selected_row.semantic_schema != &plan.schema)
                        .then(|| selected_row.semantic_schema.clone()),
                });
                Ok(())
            },
        )?;
        Ok(builtins)
    }

    pub const fn artifact(&self) -> terminal_psi::TerminalPsiIdentity {
        self.artifact
    }

    pub const fn boundary(&self) -> BoundaryMachineId {
        self.boundary
    }

    pub fn requirement(&self) -> &str {
        &self.requirement
    }
    pub const fn identity(&self) -> Option<CompilerIntrinsicExecutionIdentity> {
        self.identity
    }
    pub const fn format(&self) -> Option<IeeeFloatFormat> {
        self.format
    }
    pub fn plan(&self) -> &ProviderPlan {
        &self.selection.plans()[self.plan_index]
    }
    pub fn semantic_schema(&self) -> &ServiceSchema {
        self.satisfied_schema
            .as_ref()
            .unwrap_or(&self.plan().schema)
    }

    /// The ABI digest alone omits the declaring provider and its external realization.
    pub fn belongs_to(&self, selection: &SelectedProviderPlanFacts) -> bool {
        std::ptr::eq(self.selection.as_ref(), selection) || self.selection.as_ref() == selection
    }
}
