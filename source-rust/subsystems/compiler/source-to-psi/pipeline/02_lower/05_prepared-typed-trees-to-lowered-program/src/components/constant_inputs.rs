//! Scalar const inputs that keep their invocation value throughout a call cycle.
use super::{CallGraph, Components, index};
use crate::body::{ExpressionKind, Signature};
use crate::read::ConstBinding;
use arena::IdTable;
use semantic_vocabulary::{MachineId, ScalarTerm};
use terminal_check_tables::{Checked, Construct};

/// Each member's slots, in the same order as the corresponding inputs of
/// every other member. Slot numbers themselves are local to a signature.
#[derive(Default)]
pub(crate) struct ForwardedConsts(IdTable<MachineId, Vec<usize>>);

impl ForwardedConsts {
    pub(crate) fn slots(&self, member: MachineId) -> &[usize] {
        self.0.get(member).map_or(&[], Vec::as_slice)
    }

    /// Translate a const term from the machine where it was written to the
    /// machine whose frame executes the call. Literals have no frame.
    pub(crate) fn term_in_frame(
        &self,
        term: &ScalarTerm,
        member: MachineId,
        frame: MachineId,
        signatures: &IdTable<MachineId, Signature>,
    ) -> Option<ScalarTerm> {
        if member == frame {
            return Some(term.clone());
        }
        match term {
            ScalarTerm::Integer { .. } | ScalarTerm::Boolean(_) => Some(term.clone()),
            ScalarTerm::Value { id, scalar_type } => {
                let formals = signatures.get(member)?.formal_values();
                let slot = formals.iter().position(|value| *value == Some(*id))?;
                let group = self.slots(member).iter().position(|value| *value == slot)?;
                let frame_slot = *self.slots(frame).get(group)?;
                let target = signatures
                    .get(frame)?
                    .formal_values()
                    .get(frame_slot)
                    .copied()
                    .flatten()?;
                Some(ScalarTerm::value(target, *scalar_type))
            }
            _ => None,
        }
    }

    pub(super) fn discover<'a>(
        calls: &CallGraph<'_>,
        components: &Components,
        signatures: &IdTable<MachineId, Signature>,
        scopes: impl Iterator<Item = (MachineId, &'a [ConstBinding])>,
    ) -> Checked<Self> {
        if !components.callee_first().any(|(_, cyclic)| cyclic) {
            return Ok(Self::default());
        }
        let mut static_slots = vec![Vec::new(); signatures.len()];
        let mut has_static_slots = false;
        for (machine, inputs) in scopes {
            if inputs.is_empty() || components.members(machine)?.is_empty() {
                continue;
            }
            let signature =
                terminal_check_tables::row(signatures, machine, machine, Construct::Machine)?;
            let slots = signature
                .formal_values()
                .into_iter()
                .enumerate()
                .filter_map(|(position, value)| {
                    inputs
                        .iter()
                        .any(|input| Some(input.value) == value)
                        .then_some(position)
                })
                .collect::<Vec<_>>();
            if !slots.is_empty() {
                has_static_slots = true;
                static_slots[index(machine)] = slots;
            }
        }
        if !has_static_slots {
            return Ok(Self::default());
        }
        let mut result: Option<Self> = None;
        let mut selected = vec![None; signatures.len()];
        let mut pending = Vec::new();
        for (members, cyclic) in components.callee_first() {
            if !cyclic {
                continue;
            }
            let first = members[0];
            'candidate: for &input in &static_slots[index(first)] {
                for &member in members {
                    selected[index(member)] = None;
                }
                selected[index(first)] = Some(input);
                pending.clear();
                pending.push((first, input));
                // The component is strongly connected. Starting at one formal
                // and following every incoming transfer visits every member.
                while let Some((callee, position)) = pending.pop() {
                    for &(caller_index, occurrence) in components.call_sites(index(callee)) {
                        if !components.same_component(caller_index, index(callee)) {
                            continue;
                        }
                        let caller = MachineId::new(caller_index as u64 + 1)
                            .expect("existing machine index");
                        let argument = calls.sites[occurrence].arguments.get(position);
                        let Some(ExpressionKind::Slot(source)) = argument.map(|arg| &arg.kind)
                        else {
                            continue 'candidate;
                        };
                        let declared = signatures
                            .get(callee)
                            .and_then(|row| row.parameters.get(position));
                        let supplied = signatures
                            .get(caller)
                            .and_then(|row| row.parameters.get(*source));
                        if declared.is_none()
                            || declared != supplied
                            || supplied.copied() != argument.and_then(|actual| actual.result)
                        {
                            continue 'candidate;
                        }
                        if static_slots[caller_index].binary_search(source).is_err() {
                            continue 'candidate;
                        }
                        match selected[caller_index].replace(*source) {
                            Some(previous) if previous != *source => continue 'candidate,
                            Some(_) => {}
                            None => pending.push((caller, *source)),
                        }
                    }
                }
                let table = result.get_or_insert_with(|| Self(signatures.map(|_, _| Vec::new())));
                for &member in members {
                    let slot =
                        selected[index(member)].expect("all members reached by reverse calls");
                    table
                        .0
                        .get_mut(member)
                        .expect("component member has a signature")
                        .push(slot);
                }
            }
        }
        Ok(result.unwrap_or_default())
    }
}
