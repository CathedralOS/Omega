// Tracks exclusive `MutableBorrow` entry parameters whose address has not been
// exposed before a closed callback, so inline fields survive the call's
// conservative invalidation (`callable_values` submodule).

use super::*;

#[derive(Default)]
pub struct UnexposedCallInputs(Vec<(DescriptorPosition, PlaceId)>); // Sorted unique `(call_site, unexposed_param_place)` pairs.

impl UnexposedCallInputs {
    pub(super) fn preserves(&self, at: DescriptorPosition, field: &DescriptorLocation) -> bool {
        field.path.iter().all(|step| {
            matches!(
                step,
                DescriptorPathSegment::Field(_)
                    | DescriptorPathSegment::Case(_)
                    | DescriptorPathSegment::FixedIndex(_)
            )
        }) && self.0.binary_search(&(at, field.root)).is_ok()
    }
}

impl CallableValueBody {
    /// An exclusive entry loan is the only route to its storage until the
    /// caller uses it. Count every structural operand as a possible exposure,
    /// including those passed to a successor or cleanup. At a join, a use on
    /// any incoming path is sufficient to lose this proof.
    pub fn retain_unexposed_call_inputs(
        &mut self,
        flow: &DescriptorMachine,
        catalog: &TerminalCallableCatalog,
        mut operands: impl FnMut(DescriptorPosition) -> Option<Vec<PlaceId>>,
    ) {
        let calls: Vec<_> = self
            .invocations
            .iter()
            .filter_map(|row| {
                let call = row.value.as_ref().ok()?;
                let CallableInvocationTarget::Value(_, contract) = call.target else {
                    return None;
                };
                let contract = catalog.contract(contract)?;
                (super::borrowed_call_frame::closed_callback(&contract.envelope)
                    && contract.entry_claim_paths.is_empty()
                    && call.scalar_arguments.is_empty()
                    && flow.payload_invalidations.contains_key(&row.position))
                .then_some(row.position)
            })
            .collect();
        if calls.is_empty() {
            return;
        }
        let flow_positions: Vec<DescriptorPosition> = flow.flow.keys().copied().collect();
        let mut exposed = vec![false; flow_positions.len()];
        let mut pending = Vec::new();
        for parameter in &flow.places {
            if !matches!(
                parameter.definition,
                DescriptorDefinition::Parameter {
                    access: StructuralAccess::MutableBorrow,
                    ..
                }
            ) {
                continue;
            }
            exposed.fill(false);
            pending.clear();
            for (pos_idx, (&at, step)) in flow.flow.iter().enumerate() {
                if !operands(at).is_some_and(|uses| !uses.contains(&parameter.place))
                    || step.successors.iter().any(|edge| !edge.effects.is_empty())
                {
                    exposed[pos_idx] = true;
                    pending.extend(step.successors.iter().map(|edge| edge.target));
                }
            }
            while let Some(at) = pending.pop() {
                let Ok(pos_idx) = flow_positions.binary_search(&at) else {
                    continue;
                };
                if !exposed[pos_idx] {
                    exposed[pos_idx] = true;
                    if let Some(step) = flow.flow.get(&at) {
                        pending.extend(step.successors.iter().map(|edge| edge.target));
                    }
                }
            }
            for &at in &calls {
                if let Ok(pos_idx) = flow_positions.binary_search(&at)
                    && !exposed[pos_idx]
                {
                    self.unexposed_inputs.0.push((at, parameter.place));
                }
            }
        }
        if self.unexposed_inputs.0.len() > 1
            && self
                .unexposed_inputs
                .0
                .windows(2)
                .any(|pair| pair[0] >= pair[1])
        {
            self.unexposed_inputs.0.sort_unstable();
            self.unexposed_inputs.0.dedup();
        }
    }
}
