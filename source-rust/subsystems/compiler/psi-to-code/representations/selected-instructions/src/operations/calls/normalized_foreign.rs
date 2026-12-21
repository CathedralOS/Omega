// Normalized foreign-call contracts and return-transport resolution for selected IR.
//
// Each `SelectedNormalizedForeignCall` anchors one `NormalizedForeignCall`
// instruction to its `InvocationSite`, legalized foreign ABI plan, effect link,
// and ownership events. The `return_transport` submodule walks the surrounding
// block instructions to verify the floating-control save/restore envelope,
// register-copy chains, and indirect scalar return-buffer loads.

// Scope boundary: this module owns only the selected-IR contract record and its
// block-level transport verification. ABI classification belongs to
// `calling_conventions`, and native call emission belongs to target encoders.

// Provenance: return-transport and floating-control envelope unit tests live in
// `return_transport/tests.rs`.

use crate::SelectedInstructionId;
use operation_evidence::provenance::EffectLink;
use operation_evidence::provenance::OwnershipEvent;
use semantic_vocabulary::InvocationSite;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedNormalizedForeignCall {
    pub instruction: SelectedInstructionId, // Must match exactly one instruction in the owning block.
    pub transport: ForeignCallTransport,
    pub invocation_site: InvocationSite, // Either a source operation or an `ExternalCompletion` exit edge.
    pub call: target_vocabulary::LegalizedNormalizedForeignCall,
    pub effect: EffectLink,
    pub ownership: Vec<OwnershipEvent>,
}

/// Instruction identities issued by selection. Allocation may insert private
/// copies between these anchors without changing their semantic roles.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ForeignCallTransport {
    pub descriptor_guard: Option<[SelectedInstructionId; 2]>,
    pub controls: Option<[SelectedInstructionId; 2]>,
    /// In scalar argument order, one move or the address and store of a stack argument.
    pub scalar_arguments: Vec<ScalarArgumentTransport>,
    pub result_address: Option<SelectedInstructionId>,
    pub result_capture: Vec<SelectedInstructionId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScalarArgumentTransport {
    Register(SelectedInstructionId),
    Stack([SelectedInstructionId; 2]),
}

impl ForeignCallTransport {
    pub fn instructions_mut(&mut self) -> impl Iterator<Item = &mut SelectedInstructionId> {
        self.descriptor_guard
            .iter_mut()
            .flatten()
            .chain(self.controls.iter_mut().flatten())
            .chain(
                self.scalar_arguments
                    .iter_mut()
                    .flat_map(|argument| match argument {
                        ScalarArgumentTransport::Register(id) => std::slice::from_mut(id),
                        ScalarArgumentTransport::Stack(ids) => ids.as_mut_slice(),
                    }),
            )
            .chain(self.result_address.iter_mut())
            .chain(self.result_capture.iter_mut())
    }
}

pub mod return_transport;

impl SelectedNormalizedForeignCall {
    fn result_placement(&self) -> Option<&calling_conventions::ValuePlacement> {
        self.call.binding.boundary_entry_plan.call.result.as_ref()
    }
}

#[cfg(test)]
mod transport_tests {
    use super::*;

    #[test]
    fn renumbering_visits_each_selected_transport_role() {
        use SelectedInstructionId as Id;
        let mut transport = ForeignCallTransport {
            descriptor_guard: Some([Id(1), Id(2)]),
            controls: Some([Id(6), Id(8)]),
            scalar_arguments: vec![
                ScalarArgumentTransport::Register(Id(3)),
                ScalarArgumentTransport::Stack([Id(4), Id(5)]),
            ],
            result_address: Some(Id(0)),
            result_capture: vec![Id(9), Id(10)],
        };
        for instruction in transport.instructions_mut() {
            instruction.0 += 20;
        }
        assert_eq!(transport.descriptor_guard, Some([Id(21), Id(22)]));
        assert_eq!(transport.controls, Some([Id(26), Id(28)]));
        assert_eq!(
            transport.scalar_arguments,
            [
                ScalarArgumentTransport::Register(Id(23)),
                ScalarArgumentTransport::Stack([Id(24), Id(25)])
            ]
        );
        assert_eq!(transport.result_address, Some(Id(20)));
        assert_eq!(transport.result_capture, [Id(29), Id(30)]);
    }
}
