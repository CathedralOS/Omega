// Issued placed text sections, placement evidence, and retained frame applications.
//
// Stage 12 (`selected-form-encoding-to-resolved-layout`) mints `PlacedFunctionText`,
// `PlacedBodyEvidence`, and `RetainedFrameApplication` using the private
// `PlacementIssuer` capability token. Downstream object publication consumes
// `PlacedFunctionText` to emit text sections and fixed-activation wrappers, while
// independent verifiers query `PlacedBodyEvidence::check_installed_branches` to
// confirm that final object bytes match the branch encodings decoded after frame
// insertion. `PlacedFunctionText` transports `Arc<Contracts>` generically so
// placement never inspects earlier semantic facts.

// These types hold settled placement outputs and readback verification records
// only. They retain no compiler stage, original instruction graph, or producer
// capability — the `compile_fail` doc-tests below lock that boundary so callers
// cannot recover the working layout or peek inside semantic contracts.

#![forbid(unsafe_code)]

#[path = "../issuer/src/lib.rs"]
pub mod issuer;

mod branches;

use crate::placed_body::issuer::PlacementIssuer;
pub use branches::{
    CheckedBranchSpan, CheckedFunctionBranches, InstalledFunctionBranches, RelativeBranchError,
};
use machine_code::code_layout::{NativeCodeLayout, NativeCodeLayoutError};
use machine_code::{
    FunctionFragmentEmissionPlan, FunctionFragmentFrameApplication, OptimizedMachineLayout,
    RelocationFreeTextSectionPlacement, ResolvedMachineProgram, WholeFunctionExitContract,
};
use optimization_core::OptimizationSelectionIdentity;
use semantic_vocabulary::MachineId;
use std::sync::Arc;

/// Placed text carries its code and selections. Only an audit can retain the working layout.
/// ```compile_fail,E0599
/// fn recover_layout<C>(text: &published_object::placed_body::PlacedFunctionText<C>) {
///     let _ = text.source();
/// }
/// ```
#[derive(Debug)]
#[must_use = "placed fixed-frame text owns its exact placement custody"]
pub struct PlacedFunctionText<Contracts> {
    contracts: Arc<Contracts>, // Opaque semantic contracts transported through placement unread.
    encoded: machine_code::program_context::BoundEncodingSubject, // Encoding and frame identity preserved by this placement.
    body: Arc<PlacedBodyEvidence>, // Readback code, bindings, and optional installed-branch checks.
    text_section: Arc<RelocationFreeTextSectionPlacement>, // Settled relocation-free `.text` placement.
    native_layouts: Result<Arc<[NativeCodeLayout]>, NativeCodeLayoutError>, // Deferred error so missing realizations fail on layout query.
    fixed_activations: Arc<[encoded_body::entries::IssuedFixedActivationCall]>,
    selections: OptimizationSelectionIdentity,
}

impl<Contracts> PlacedFunctionText<Contracts> {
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
    /// fn read_earlier_facts<C>(text: &published_object::placed_body::PlacedFunctionText<C>) {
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
#[derive(Debug, Clone, Eq)]
pub struct PlacedBodyEvidence {
    pub bindings: machine_code::import_code::EncodedBodyBindings,
    code: Arc<machine_code::placed_body::NativeBodyReadback>,
    installed_branches: Option<Arc<[InstalledFunctionBranches]>>, // Sorted by `MachineId`; `None` when branch readback was not requested.
}

impl PartialEq for PlacedBodyEvidence {
    fn eq(&self, other: &Self) -> bool {
        // Check cheap presence flag and `Arc::ptr_eq` before deep-comparing the readback body.
        self.installed_branches.is_some() == other.installed_branches.is_some()
            && self.bindings == other.bindings
            && (Arc::ptr_eq(&self.code, &other.code) || self.code == other.code)
            && self.installed_branches == other.installed_branches
    }
}

impl PlacedBodyEvidence {
    pub fn from_placement(
        _issuer: PlacementIssuer,
        bindings: machine_code::import_code::EncodedBodyBindings,
        code: Arc<machine_code::placed_body::NativeBodyReadback>,
        installed_branches: Option<Arc<[InstalledFunctionBranches]>>,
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

    /// Unpacks the readback and binding payloads so callers with worker pools
    /// can drop large layout, frame, and instruction-effect tables in parallel.
    pub fn into_drop_parts(
        self,
    ) -> (
        machine_code::import_code::EncodedBodyBindings,
        Arc<machine_code::placed_body::NativeBodyReadback>,
        Option<Arc<[InstalledFunctionBranches]>>,
    ) {
        (self.bindings, self.code, self.installed_branches)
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
        // `MachineId` values are 1-based and usually dense, so try direct indexing
        // before falling back to binary search for sparse rosters.
        let probe = machine.get().saturating_sub(1) as usize;
        let index = if functions
            .get(probe)
            .is_some_and(|entry| entry.machine == machine)
        {
            probe
        } else {
            functions
                .binary_search_by_key(&machine, |function| function.machine)
                .map_err(|_| "no installed branch check for this function")?
        };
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
    layout: OptimizedMachineLayout, // Relaxed machine layout retained for audit/replay only.
    exits: WholeFunctionExitContract,
    unframed: FunctionFragmentEmissionPlan, // Pre-frame fragments paired against the framed readback.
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
