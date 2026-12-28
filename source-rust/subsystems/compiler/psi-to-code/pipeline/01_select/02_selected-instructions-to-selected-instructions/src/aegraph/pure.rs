//! Intern complete selected forms once per region. A small index keeps the
//! selected kind's largest payload out of every scalar e-node. Equality of
//! kinds includes encoded immediates, formats, carriers and addressing data.

use super::egraph::{AeGraph, EClassId, ENode, RegFileClass};
use selected_instructions::{
    InstructionSchedulingClass, ObligationSafety, OperandValueWidth,
    SelectedInstructionKind as Kind,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct PureOp {
    index: u32,
    inputs: u8,
    pub(super) result: RegFileClass,
    pub(super) schedule: InstructionSchedulingClass,
    pub(super) commutative: bool,
}

impl PureOp {
    // Zero idioms may be introduced by saturation without an original producer.
    pub(super) const SSE_ZERO: Self = Self::zero(
        u32::MAX - 2,
        RegFileClass::Vec128,
        Kind::PackedSseMaterializeZero,
    );
    pub(super) const ZERO256: Self = Self::zero(
        u32::MAX,
        RegFileClass::Vec256,
        Kind::PackedMaterializeZero256,
    );
    pub(super) const ZERO512: Self = Self::zero(
        u32::MAX - 1,
        RegFileClass::Vec512,
        Kind::PackedMaterializeZero512,
    );

    const fn zero(index: u32, result: RegFileClass, kind: Kind) -> Self {
        Self {
            index,
            inputs: 0,
            result,
            schedule: kind.scheduling_class(),
            commutative: false,
        }
    }

    pub(super) fn kind(self, forms: &[Kind]) -> Kind {
        match self {
            Self::SSE_ZERO => Kind::PackedSseMaterializeZero,
            Self::ZERO256 => Kind::PackedMaterializeZero256,
            Self::ZERO512 => Kind::PackedMaterializeZero512,
            selected => forms[selected.index as usize],
        }
    }

    pub(super) const fn arity(self) -> usize {
        self.inputs as usize
    }
    pub(super) const fn hash_key(self) -> u64 {
        self.index as u64
    }
}

pub(super) const fn always_total(kind: Kind) -> bool {
    let properties = kind.algebraic_properties();
    properties.is_pure_value_op
        && matches!(properties.obligation_safety, ObligationSafety::AlwaysTotal)
}

pub(super) const fn wide_vector(kind: Kind) -> bool {
    matches!(
        kind.algebraic_properties().value_width,
        OperandValueWidth::Vec256 | OperandValueWidth::Vec512
    )
}

impl AeGraph {
    pub(super) fn pure_node(
        &mut self,
        kind: Kind,
        result: RegFileClass,
        inputs: &[EClassId],
    ) -> Option<ENode> {
        if !always_total(kind) || inputs.len() > 3 {
            return None;
        }
        let mut children = [EClassId(0); 3];
        children[..inputs.len()].copy_from_slice(inputs);
        let operation = if kind == Kind::PackedSseMaterializeZero {
            PureOp::SSE_ZERO
        } else if kind == Kind::PackedMaterializeZero256 {
            PureOp::ZERO256
        } else if kind == Kind::PackedMaterializeZero512 {
            PureOp::ZERO512
        } else {
            let index = self
                .forms
                .iter()
                .position(|form| *form == kind)
                .unwrap_or_else(|| {
                    self.forms.push(kind);
                    self.forms.len() - 1
                });
            PureOp {
                index: u32::try_from(index).ok()?,
                inputs: inputs.len() as u8,
                result,
                schedule: kind.scheduling_class(),
                commutative: inputs.len() == 2 && kind.algebraic_properties().commutative,
            }
        };
        (operation.arity() == inputs.len() && operation.result == result)
            .then_some(ENode::PureOp(operation, children))
    }
}
