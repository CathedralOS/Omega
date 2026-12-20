// Builds `CallSignature` and `StructuralCallPlan` values for functions taking
// scalar and structural parameters across internal and foreign calling lanes.

use calling_conventions::terminal_layout::StructuralLayouts;
use std::ops::Deref;

use calling_conventions::{CallPlan, CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::StructuralAccess;

use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_layout::scalar_storage_type;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ParameterLane {
    Internal,
    Foreign,
}

pub(crate) struct StructuralCallSignature {
    policy: CallingPolicy,
    signature: CallSignature, // Flat parameter list: scalar shapes in `[..scalar_parameter_count]`, structural shapes in `[scalar_parameter_count..]`.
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
        let formals = formals.into_iter();
        let mut shapes = Vec::with_capacity(scalar_shapes.len() + formals.size_hint().0);
        shapes.extend_from_slice(scalar_shapes);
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
            if policy == CallingPolicy::SystemVAMD64
                && declarations
                    .get(structural_type)
                    .is_some_and(|declaration| {
                        calling_conventions::terminal_layout::direct_slice_parameter(
                            &declaration.shape,
                            access,
                            shape,
                        )
                    })
            {
                slice_parameters.push(shapes.len());
            }
            shapes.push(shape);
        }
        Ok(Self {
            policy,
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

    pub(crate) fn bind_scalar_plan(&self, plan: &CallPlan) -> Option<StructuralCallPlan> {
        (self.structural_shapes().is_empty()
            && plan.policy == self.policy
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
        target: target::NativeTarget,
        direct_only: bool,
    ) -> Result<StructuralCallPlan, LoweringError> {
        let evaluate = if direct_only {
            calling_conventions::evaluate_direct_only_call_plan
        } else {
            evaluate_call_plan
        };
        // Keep the source geometry of each loan. Only its ABI carrier changes.
        let mut physical;
        let signature = if direct_only
            && target == target::NativeTarget::windows_x64()
            && !self.slice_parameters.is_empty()
        {
            physical = self.signature.clone();
            for &index in &self.slice_parameters {
                physical.parameters[index] = ValueShape::integer(16, 8);
            }
            &physical
        } else {
            &self.signature
        };
        evaluate(self.policy, signature)
            .map(StructuralCallPlan)
            .map_err(LoweringError::AbiPlan)
    }
}
