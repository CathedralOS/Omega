//! A closed callback can write through its arguments, but cannot address the
//! inline fields of an exclusive caller input whose address it never received.
use super::*;
use std::collections::BTreeSet;

#[derive(Default)]
pub struct UnexposedCallInputs(Vec<(DescriptorPosition, PlaceId)>);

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
            let mut exposed = BTreeSet::new();
            let mut pending = Vec::new();
            for (&at, step) in &flow.flow {
                if operands(at).is_none_or(|uses| uses.contains(&parameter.place))
                    || step.successors.iter().any(|edge| !edge.effects.is_empty())
                {
                    exposed.insert(at);
                    pending.extend(step.successors.iter().map(|edge| edge.target));
                }
            }
            while let Some(at) = pending.pop() {
                if exposed.insert(at)
                    && let Some(step) = flow.flow.get(&at)
                {
                    pending.extend(step.successors.iter().map(|edge| edge.target));
                }
            }
            for &at in &calls {
                if flow.flow.contains_key(&at) && !exposed.contains(&at) {
                    self.unexposed_inputs.0.push((at, parameter.place));
                }
            }
        }
        self.unexposed_inputs.0.sort_unstable();
        self.unexposed_inputs.0.dedup();
    }
}
