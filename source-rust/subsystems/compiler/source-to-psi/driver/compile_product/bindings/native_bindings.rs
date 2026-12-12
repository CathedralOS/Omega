//! Resolve Build's native supplies in the same source arena that will judge the Product.

use crate::declaration_selection::CapturedNativeIntent;
use build_model::receipts::NativeBuildEvaluation;
use diagnostics::{Diagnostic, DriverRefusalKind};
use provider_choice_inputs::{NativeBindingSelection, NativeBuildSupply};
use retained_product_selections::CapturedNativeDeclaration;
use std::sync::Arc;
use typed_trees::TypedTrees;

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
    pub(crate) fn resolve(
        &self,
        typed: &mut TypedTrees,
        local: Vec<NativeBindingSelection>,
    ) -> Result<Vec<NativeBuildSupply>, Vec<Diagnostic>> {
        let mut supplies = Vec::with_capacity(local.len());
        attach(&mut supplies, local, self.evaluation)?;
        for package in self.packages {
            let selections = super::native_binding_declarations::collect_captured(
                typed,
                &package.declarations,
                package.intents,
            )?;
            attach(&mut supplies, selections, package.evaluation)?;
        }
        Ok(supplies)
    }
}

fn attach(
    supplies: &mut Vec<NativeBuildSupply>,
    selections: Vec<NativeBindingSelection>,
    evaluation: Option<&Arc<NativeBuildEvaluation>>,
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
    supplies.extend(selections.into_iter().map(|selection| NativeBuildSupply {
        selection,
        evaluation: Arc::clone(evaluation),
    }));
    Ok(())
}
