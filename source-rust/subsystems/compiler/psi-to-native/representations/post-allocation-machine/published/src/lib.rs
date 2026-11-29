//! The admitted post-allocation machine handoff to frame planning.
//! Only post-allocation machine lowering (stage 08) may issue this product;
//! optional replay evidence stays with stage 08, the native driver, and
//! published-object verification.
#![forbid(unsafe_code)]

use post_allocation_machine::PostAllocationMachineProgram;
use std::sync::Arc;

/// Records assembled by post-allocation machine lowering before issuing a body.
/// Possessing these records alone does not issue the stage 08 handoff.
#[derive(Debug, Clone)]
pub struct MachineBodyParts {
    pub body: Arc<physical_program::NativeBodyFacts>,
    pub current: PostAllocationMachineProgram,
}

/// Only post-allocation machine lowering may issue this product. Later stages
/// cannot construct it from bare parts.
///
/// ```compile_fail,E0277
/// fn bypass(parts: machine_body::MachineBodyParts) -> machine_body::MachineBody {
///     parts.into()
/// }
/// ```
#[derive(Debug, Clone)]
pub struct MachineBody {
    parts: MachineBodyParts,
}

impl MachineBody {
    pub fn new(_issuer: machine_body_issuer::MachineBodyIssuer, parts: MachineBodyParts) -> Self {
        Self { parts }
    }

    pub fn body_facts(&self) -> &Arc<physical_program::NativeBodyFacts> {
        &self.parts.body
    }

    pub fn current(&self) -> &PostAllocationMachineProgram {
        &self.parts.current
    }

    pub fn into_parts(self) -> MachineBodyParts {
        self.parts
    }
}
