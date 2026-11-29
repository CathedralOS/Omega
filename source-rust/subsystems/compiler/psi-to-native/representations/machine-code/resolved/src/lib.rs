//! Issued resolved layouts and entry call fields produced by stage 12 and
//! consumed by stages 13 and 14.
#![forbid(unsafe_code)]

pub mod entries;

use resolved_layout_issuer::LayoutIssuer;

/// The final function-relative layout and contracts issued by layout resolution.
/// Only stage 12 holds the issuer capability needed to construct it.
///
/// ```compile_fail,E0308
/// fn bypass(
///     layout: machine_code::OptimizedMachineLayout,
///     contracts: machine_code::layout::EncodedBodyContracts<()>,
/// ) {
///     let _ = resolved_layout::ResolvedFunctionLayout::from_resolution((), layout, contracts);
/// }
/// ```
#[derive(Debug)]
pub struct ResolvedFunctionLayout<Contracts> {
    contracts: machine_code::layout::EncodedBodyContracts<Contracts>,
    layout: machine_code::OptimizedMachineLayout,
}

impl<Contracts> ResolvedFunctionLayout<Contracts> {
    pub fn from_resolution(
        _issuer: LayoutIssuer,
        layout: machine_code::OptimizedMachineLayout,
        contracts: machine_code::layout::EncodedBodyContracts<Contracts>,
    ) -> Self {
        Self { contracts, layout }
    }

    /// Independent replay compares this stage's output with the captured encoding.
    pub fn layout_for_audit(&self) -> &machine_code::OptimizedMachineLayout {
        &self.layout
    }

    pub fn into_placement(
        self,
    ) -> Option<(
        machine_code::OptimizedMachineLayout,
        machine_code::layout::FramePlacementContracts<Contracts>,
    )> {
        let contracts = self.contracts.into_placement(&self.layout.program)?;
        Some((self.layout, contracts))
    }
}
