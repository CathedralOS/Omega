use calling_conventions::terminal_layout::StructuralLayouts;
use std::ops::Deref;

use calling_conventions::{CallPlan, CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
use semantic_vocabulary::StructuralTypeId;
use target::NativeTarget;
use terminal_psi::StructuralAccess;

use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_layout::scalar_storage_type;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ParameterLane {
    Internal,
    Foreign,
}

pub(crate) struct StructuralCallSignature {
    signature: CallSignature,
    scalar_parameter_count: usize,
    slice_parameters: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct StructuralCallPlan(CallPlan);

impl StructuralCallPlan {
    pub(crate) fn into_call_plan(self) -> CallPlan {
        self.0
    }
}

impl Deref for StructuralCallPlan {
    type Target = CallPlan;

    fn deref(&self) -> &CallPlan {
        &self.0
    }
}

impl StructuralCallSignature {
    pub(crate) fn parameter_shape(
        lane: ParameterLane,
        structural_type: StructuralTypeId,
        referent: ValueShape,
        access: StructuralAccess,
        declarations: &StructuralLayouts<'_>,
    ) -> ValueShape {
        if let Some(pointer) = declarations.get(structural_type).and_then(|ty| {
            calling_conventions::terminal_layout::opaque_borrow_transport(&ty.shape, access)
        }) {
            return pointer;
        }
        match access {
            StructuralAccess::Owned => referent,
            StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow => {
                if lane == ParameterLane::Internal
                    && scalar_storage_type(structural_type, declarations).is_some()
                {
                    ValueShape::borrowed_scalar_reference()
                } else {
                    ValueShape::borrowed_reference(referent.byte_size, referent.alignment)
                }
            }
        }
    }

    pub(crate) fn derive(
        scalar_shapes: &[ValueShape],
        formals: impl IntoIterator<Item = (StructuralTypeId, StructuralAccess)>,
        result: Option<ValueShape>,
        declarations: &StructuralLayouts<'_>,
        policy: CallingPolicy,
    ) -> Result<Self, LoweringError> {
        let mut shapes = scalar_shapes.to_vec();
        let mut slice_parameters = Vec::new();
        for (structural_type, access) in formals {
            let referent = declarations
                .formal_storage_shape(structural_type, access)
                .map_err(crate::target_lowering::structural_layout::geometry_error)?;
            let shape = Self::parameter_shape(
                ParameterLane::Internal,
                structural_type,
                referent,
                access,
                declarations,
            );
            let shape = if access == StructuralAccess::Owned {
                declarations.internal_owned_value_shape(structural_type, policy, shape)
            } else {
                shape
            };
            if policy.is_aapcs64()
                && matches!(
                    access,
                    StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                )
                && shape == ValueShape::borrowed_reference(16, 8)
                && declarations
                    .get(structural_type)
                    .is_some_and(|ty| ty.shape.is_borrowed_view_byte_sequence())
            {
                slice_parameters.push(shapes.len());
            }
            shapes.push(shape);
        }
        Ok(Self {
            signature: CallSignature {
                parameters: shapes,
                result,
            },
            scalar_parameter_count: scalar_shapes.len(),
            slice_parameters,
        })
    }

    pub(crate) fn structural_shapes(&self) -> &[ValueShape] {
        &self.signature.parameters[self.scalar_parameter_count..]
    }

    pub(crate) fn bind_scalar_plan(
        &self,
        plan: &CallPlan,
        target: NativeTarget,
    ) -> Option<StructuralCallPlan> {
        (self.structural_shapes().is_empty()
            && plan.policy == CallingPolicy::native_for_target(target)
            && plan
                .parameters
                .iter()
                .map(|placement| placement.shape)
                .eq(self.signature.parameters.iter().copied())
            && plan.result.as_ref().map(|placement| placement.shape) == self.signature.result)
            .then(|| StructuralCallPlan(plan.clone()))
    }

    pub(crate) fn plan(
        &self,
        target: NativeTarget,
        direct_only: bool,
    ) -> Result<StructuralCallPlan, LoweringError> {
        let policy = CallingPolicy::native_for_target(target);
        if direct_only && self.slice_parameters.is_empty() {
            return calling_conventions::evaluate_direct_only_call_plan(policy, &self.signature)
                .map(StructuralCallPlan)
                .map_err(LoweringError::AbiPlan);
        }
        if direct_only {
            let mut private = self.signature.clone();
            for &index in &self.slice_parameters {
                // A view borrows its backing. Its pointer/count descriptor may
                // travel by value without changing the identity of that backing.
                private.parameters[index] = ValueShape::integer(16, 8);
            }
            let plan = calling_conventions::evaluate_direct_only_call_plan(policy, &private)
                .map_err(LoweringError::AbiPlan)?;
            if plan.uses_extended_aarch64_inputs() {
                return Ok(StructuralCallPlan(plan));
            }
        }
        evaluate_call_plan(policy, &self.signature)
            .map(StructuralCallPlan)
            .map_err(LoweringError::AbiPlan)
    }
}
