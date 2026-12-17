//! Resolve Build's native supplies in the same source arena that will judge the Product.

use super::native_binding_declarations::SideTableNativeBindingSelection;
use crate::declaration_selection::CapturedNativeIntent;
use build_model::receipts::NativeBuildEvaluation;
use diagnostics::{Diagnostic, DriverRefusalKind};
use provider_choice_inputs::{NativeBindingSelection, NativeBuildSupply};
use retained_product_selections::CapturedNativeDeclaration;
use std::sync::Arc;
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
#[cfg(feature = "legacy-typed-trees")]
use typed_trees::TypedTrees;

/// Side-table counterpart of [`NativeBuildSupply`] pairing a
/// [`SideTableNativeBindingSelection`] with its completed Build evaluation.
#[derive(Debug, Clone)]
pub struct SideTableNativeBuildSupply {
    pub selection: SideTableNativeBindingSelection,
    pub evaluation: Arc<NativeBuildEvaluation>,
}

/// One supplying dependency's source-admitted declarations and completed Build effects.
pub struct PackageNativeBindings<'a> {
    pub declarations: Vec<CapturedNativeDeclaration>,
    pub intents: &'a [CapturedNativeIntent],
    pub evaluation: Option<&'a Arc<NativeBuildEvaluation>>,
}

/// Evaluation of the local Build and source-admitted handoffs from Product dependencies.
#[derive(Clone, Default)]
pub struct NativeBindingInputs<'a> {
    pub evaluation: Option<&'a Arc<NativeBuildEvaluation>>,
    pub packages: &'a [PackageNativeBindings<'a>],
}

impl NativeBindingInputs<'_> {
    #[cfg(feature = "legacy-typed-trees")]
    pub(crate) fn resolve(
        &self,
        typed: &mut TypedTrees,
        local: Vec<NativeBindingSelection>,
    ) -> Result<Vec<NativeBuildSupply>, Vec<Diagnostic>> {
        let mut supplies = Vec::with_capacity(local.len());
        attach_with(
            &mut supplies,
            local,
            self.evaluation,
            |selection, evaluation| NativeBuildSupply {
                selection,
                evaluation,
            },
        )?;
        for package in self.packages {
            let selections = super::native_binding_declarations::collect_captured(
                typed,
                &package.declarations,
                package.intents,
            )?;
            attach_with(
                &mut supplies,
                selections,
                package.evaluation,
                |selection, evaluation| NativeBuildSupply {
                    selection,
                    evaluation,
                },
            )?;
        }
        Ok(supplies)
    }

    /// Side-table counterpart of [`Self::resolve`]: attaches local and
    /// dependency native supplies directly over frozen `SyntaxTrees` +
    /// `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees` dependency.
    pub fn resolve_from_side_tables(
        &self,
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        sources: &crate::source_inputs::SourceMap,
        local: Vec<SideTableNativeBindingSelection>,
    ) -> Result<Vec<SideTableNativeBuildSupply>, Vec<Diagnostic>> {
        let mut supplies = Vec::with_capacity(local.len());
        attach_with(
            &mut supplies,
            local,
            self.evaluation,
            |selection, evaluation| SideTableNativeBuildSupply {
                selection,
                evaluation,
            },
        )?;
        for package in self.packages {
            let selections = super::native_binding_declarations::collect_captured_from_side_tables(
                syntax,
                dense_index,
                resolved,
                sources,
                &package.declarations,
                package.intents,
            )?;
            attach_with(
                &mut supplies,
                selections,
                package.evaluation,
                |selection, evaluation| SideTableNativeBuildSupply {
                    selection,
                    evaluation,
                },
            )?;
        }
        Ok(supplies)
    }
}

fn attach_with<Selection, Supply>(
    supplies: &mut Vec<Supply>,
    selections: Vec<Selection>,
    evaluation: Option<&Arc<NativeBuildEvaluation>>,
    wrap: impl Fn(Selection, Arc<NativeBuildEvaluation>) -> Supply,
) -> Result<(), Vec<Diagnostic>> {
    if selections.is_empty() {
        return Ok(());
    }
    let evaluation = evaluation.ok_or_else(|| {
        vec![
            Diagnostic::error("native Build selection lost its completed evaluation")
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
        ]
    })?;
    supplies.reserve(selections.len());
    supplies.extend(
        selections
            .into_iter()
            .map(|selection| wrap(selection, Arc::clone(evaluation))),
    );
    Ok(())
}
