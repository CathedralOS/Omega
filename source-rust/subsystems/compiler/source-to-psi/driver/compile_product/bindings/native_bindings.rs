// Pairs local and dependency native binding selections with their completed `NativeBuildEvaluation` receipts.

use super::native_binding_declarations::{BoundaryServices, SideTableNativeBindingSelection};
use crate::declaration_selection::CapturedNativeIntent;
use build_model::receipts::NativeBuildEvaluation;
use diagnostics::{Diagnostic, DriverRefusalKind};
use retained_product_selections::CapturedNativeDeclaration;
use std::sync::Arc;

/// Native build supply pairing a [`SideTableNativeBindingSelection`] with its
/// completed Build evaluation.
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
    pub formations: &'a [crate::declaration_selection::NativeBindingFormation],
    pub evaluation: Option<&'a Arc<NativeBuildEvaluation>>,
    pub packages: &'a [PackageNativeBindings<'a>],
}

impl NativeBindingInputs<'_> {
    /// Attaches local and dependency native supplies over frozen `SyntaxTrees`,
    /// `ResolvedSideTable`, and `SourceMap` using a pre-built receiving file index.
    pub(in super::super) fn resolve_from_side_tables_with_index(
        &self,
        services: &mut BoundaryServices<'_>,
        receiving_index: &crate::compile_product::retained_application::ReceivingFileIndex<'_>,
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
            let selections =
                super::native_binding_declarations::collect_captured_from_side_tables_with_index(
                    services,
                    receiving_index,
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
    // Only require a completed `NativeBuildEvaluation` when there is at least
    // one native selection to back; packages with no native bindings omit it.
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
