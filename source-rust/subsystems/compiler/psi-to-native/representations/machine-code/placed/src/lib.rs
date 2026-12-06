//! Issued placed text sections and retained frame applications produced by
//! stage 12 and consumed by stage 14.
#![forbid(unsafe_code)]

mod branches;

pub use branches::{
    CheckedBranchSpan, CheckedFunctionBranches, InstalledFunctionBranches, RelativeBranchError,
};
use machine_code::code_layout::{NativeCodeLayout, NativeCodeLayoutError};
use machine_code::{
    FunctionFragmentEmissionPlan, FunctionFragmentFrameApplication, OptimizedMachineLayout,
    RelocationFreeTextSectionPlacement, ResolvedMachineProgram, WholeFunctionExitContract,
};
use optimization_core::OptimizationSelectionIdentity;
use placed_body_issuer::PlacementIssuer;
use semantic_vocabulary::MachineId;
use std::sync::Arc;

/// Placement releases its working layout when it issues ordinary text. An audit
/// request retains the frame application separately for independent replay.
/// Only stage 12 holds the issuer capability needed to construct it.
///
/// ```compile_fail,E0308
/// fn bypass<C>(text: placed_body::PlacedFunctionText<C>) {
///     let _ = placed_body::FunctionPlacement::from_placement((), text, None);
/// }
/// ```
pub struct FunctionPlacement<Contracts> {
    text: PlacedFunctionText<Contracts>,
    frame_application: Option<RetainedFrameApplication>,
}

impl<Contracts> FunctionPlacement<Contracts> {
    pub fn from_placement(
        _issuer: PlacementIssuer,
        text: PlacedFunctionText<Contracts>,
        frame_application: Option<RetainedFrameApplication>,
    ) -> Self {
        Self {
            text,
            frame_application,
        }
    }

    pub fn text_byte_count(&self) -> u64 {
        self.text.text_section().byte_count
    }

    /// Independent replay verifies the retained physical inputs against this
    /// settled layout when audit retention is active.
    pub fn relaxed_layout_for_audit(&self) -> Option<&OptimizedMachineLayout> {
        self.frame_application
            .as_ref()
            .map(RetainedFrameApplication::relaxed_layout)
    }

    pub fn into_parts(
        self,
    ) -> (
        PlacedFunctionText<Contracts>,
        Option<RetainedFrameApplication>,
    ) {
        (self.text, self.frame_application)
    }
}

/// Placed text carries its code and selections. Only an audit can retain the working layout.
/// ```compile_fail,E0599
/// fn recover_layout<C>(text: &placed_body::PlacedFunctionText<C>) {
///     let _ = text.source();
/// }
/// ```
#[derive(Debug)]
#[must_use = "placed fixed-frame text owns its exact placement custody"]
pub struct PlacedFunctionText<Contracts> {
    contracts: Arc<Contracts>,
    encoded: machine_code::program_context::BoundEncodingSubject,
    body: Arc<PlacedBodyEvidence>,
    text_section: Arc<RelocationFreeTextSectionPlacement>,
    native_layouts: Result<Arc<[NativeCodeLayout]>, NativeCodeLayoutError>,
    fixed_activations: Arc<[encoded_body::entries::IssuedFixedActivationCall]>,
    selections: OptimizationSelectionIdentity,
}

impl<Contracts> PlacedFunctionText<Contracts> {
    #[allow(clippy::too_many_arguments)]
    pub fn from_placement(
        _issuer: PlacementIssuer,
        contracts: Arc<Contracts>,
        encoded: machine_code::program_context::BoundEncodingSubject,
        body: Arc<PlacedBodyEvidence>,
        text_section: Arc<RelocationFreeTextSectionPlacement>,
        native_layouts: Result<Arc<[NativeCodeLayout]>, NativeCodeLayoutError>,
        fixed_activations: Arc<[encoded_body::entries::IssuedFixedActivationCall]>,
        selections: OptimizationSelectionIdentity,
    ) -> Self {
        Self {
            contracts,
            encoded,
            body,
            text_section,
            native_layouts,
            fixed_activations,
            selections,
        }
    }

    pub fn text_section(&self) -> &RelocationFreeTextSectionPlacement {
        self.text_section.as_ref()
    }

    /// Placement transports a body's contracts without inspecting the semantic record.
    /// ```compile_fail,E0609
    /// fn read_earlier_facts<C>(text: &placed_body::PlacedFunctionText<C>) {
    ///     let _ = &text.contracts().facts;
    /// }
    /// ```
    pub fn contracts(&self) -> &Arc<Contracts> {
        &self.contracts
    }

    /// The settled layout preserved this encoding and frame through placement.
    pub fn encoding_subject(&self) -> machine_code::program_context::BoundEncodingSubject {
        self.encoded.clone()
    }

    pub fn placed_body(&self) -> &Arc<PlacedBodyEvidence> {
        &self.body
    }

    pub fn shared_text_section(&self) -> Arc<RelocationFreeTextSectionPlacement> {
        Arc::clone(&self.text_section)
    }

    /// Attributions in first-request order. A missing realization is reported when
    /// the image requests its layout, just as it is for an individual layout query.
    pub fn shared_native_code_layouts(
        &self,
    ) -> Result<Arc<[NativeCodeLayout]>, NativeCodeLayoutError> {
        self.native_layouts.clone()
    }

    pub fn fixed_activations(&self) -> &[encoded_body::entries::IssuedFixedActivationCall] {
        &self.fixed_activations
    }

    pub fn shared_fixed_activations(
        &self,
    ) -> Arc<[encoded_body::entries::IssuedFixedActivationCall]> {
        Arc::clone(&self.fixed_activations)
    }

    pub const fn selections(&self) -> OptimizationSelectionIdentity {
        self.selections
    }
}

/// Current layout output and obligations carried with the placed code. It contains
/// no compiler stage, original instruction graph or capability to run a producer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlacedBodyEvidence {
    pub bindings: machine_code::import_code::EncodedBodyBindings,
    code: Arc<machine_code::placed_body::NativeBodyReadback>,
    installed_branches: Option<Box<[InstalledFunctionBranches]>>,
}

impl PlacedBodyEvidence {
    pub fn from_placement(
        _issuer: PlacementIssuer,
        bindings: machine_code::import_code::EncodedBodyBindings,
        code: Arc<machine_code::placed_body::NativeBodyReadback>,
        installed_branches: Option<Box<[InstalledFunctionBranches]>>,
    ) -> Self {
        Self {
            bindings,
            code,
            installed_branches,
        }
    }

    pub fn code(&self) -> &machine_code::placed_body::NativeBodyReadback {
        &self.code
    }

    pub fn has_installed_branch_checks(&self) -> bool {
        self.installed_branches.is_some()
    }

    /// Compare the final object's actual branch bytes with the bytes decoded after frame insertion.
    pub fn check_installed_branches(
        &self,
        machine: MachineId,
        actual_bytes: &[u8],
    ) -> Result<&CheckedFunctionBranches, String> {
        let functions = self
            .installed_branches
            .as_deref()
            .ok_or("installed branch checks were not requested for this body")?;
        let index = functions
            .binary_search_by_key(&machine, |f| f.machine)
            .map_err(|_| "no installed branch check for this function")?;
        let checked = functions[index]
            .checked
            .as_ref()
            .map_err(|error| error.to_string())?;
        checked.verify_bytes(actual_bytes)?;
        Ok(checked)
    }
}

#[derive(Debug)]
#[must_use = "frame-applied fragments retain both selected-fragment and target-protocol custody"]
pub struct RetainedFrameApplication {
    layout: OptimizedMachineLayout,
    exits: WholeFunctionExitContract,
    unframed: FunctionFragmentEmissionPlan,
    placed_body: Arc<PlacedBodyEvidence>,
}

impl RetainedFrameApplication {
    pub fn from_placement(
        _issuer: PlacementIssuer,
        layout: OptimizedMachineLayout,
        exits: WholeFunctionExitContract,
        unframed: FunctionFragmentEmissionPlan,
        placed_body: Arc<PlacedBodyEvidence>,
    ) -> Self {
        Self {
            layout,
            exits,
            unframed,
            placed_body,
        }
    }

    pub fn relaxed_layout(&self) -> &OptimizedMachineLayout {
        &self.layout
    }

    pub fn exits(&self) -> &WholeFunctionExitContract {
        &self.exits
    }

    pub fn unframed(&self) -> &FunctionFragmentEmissionPlan {
        &self.unframed
    }

    pub fn placed_body(&self) -> &Arc<PlacedBodyEvidence> {
        &self.placed_body
    }

    pub fn program(&self) -> &ResolvedMachineProgram {
        &self.layout.program
    }

    pub fn application(&self) -> &FunctionFragmentFrameApplication {
        &self.placed_body.code.frame_application
    }

    pub fn fragments(&self) -> &FunctionFragmentEmissionPlan {
        &self.application().fragments
    }
}
