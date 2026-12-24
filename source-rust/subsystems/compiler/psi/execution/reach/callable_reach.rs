// Records post-analysis call reach and possible callable values discovered from
// execution roots, shared by the checker, interpreter, and native compiler.

use crate::types::descriptor_locations::{
    DescriptorLocation, DescriptorPathSegment, DescriptorPosition,
};
use semantic_vocabulary::{
    BoundaryMachineId, CallableContractId, MachineDescriptorId, MachineId, OperationId,
    StructuralTypeId, ValueId,
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CallableParameter {
    Scalar(usize),
    Structural {
        position: usize,
        path: Vec<DescriptorPathSegment>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct CallableFormalInput {
    pub machine: MachineId,
    pub parameter: CallableParameter,
    pub contract: CallableContractId,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CallableValuePossibilities {
    pub descriptors: Vec<MachineDescriptorId>, // Strictly increasing, deduplicated.
    pub inputs: Vec<CallableFormalInput>,      // Strictly increasing, deduplicated.
    pub unresolved_ceilings: Vec<CallableContractId>, // Strictly increasing, deduplicated.
}

impl CallableValuePossibilities {
    pub fn is_resolved(&self) -> bool {
        !self.descriptors.is_empty()
            && self.inputs.is_empty()
            && self.unresolved_ceilings.is_empty()
    }

    pub fn is_bottom(&self) -> bool {
        self.descriptors.is_empty() && self.inputs.is_empty() && self.unresolved_ceilings.is_empty()
    }

    pub fn join(&mut self, other: Self) -> bool {
        if other.is_bottom() {
            return false;
        }
        let before = (
            self.descriptors.len(),
            self.inputs.len(),
            self.unresolved_ceilings.len(),
        );
        join_ordered(&mut self.descriptors, other.descriptors);
        join_ordered(&mut self.inputs, other.inputs);
        join_ordered(&mut self.unresolved_ceilings, other.unresolved_ceilings);
        before
            != (
                self.descriptors.len(),
                self.inputs.len(),
                self.unresolved_ceilings.len(),
            )
    }

    pub fn ceiling(contract: CallableContractId) -> Self {
        Self {
            unresolved_ceilings: vec![contract],
            ..Self::default()
        }
    }
}

// Keep `values` strictly increasing and deduplicated. When `values` is already
// strictly sorted, handle single-element inserts and already-contained batches
// in place without triggering a full sort.
fn join_ordered<T: Ord>(values: &mut Vec<T>, mut incoming: Vec<T>) {
    if incoming.is_empty() {
        return;
    }
    if values.is_empty() {
        if incoming.len() > 1 && !incoming.windows(2).all(|pair| pair[0] < pair[1]) {
            if !incoming.windows(2).all(|pair| pair[0] <= pair[1]) {
                incoming.sort_unstable();
            }
            incoming.dedup();
        }
        *values = incoming;
        return;
    }
    if values.windows(2).all(|pair| pair[0] < pair[1]) {
        if incoming.len() == 1 {
            let item = incoming.pop().unwrap();
            if let Some(last) = values.last() {
                match last.cmp(&item) {
                    std::cmp::Ordering::Less => values.push(item),
                    std::cmp::Ordering::Equal => {}
                    std::cmp::Ordering::Greater => {
                        let first = &values[0];
                        match item.cmp(first) {
                            std::cmp::Ordering::Less => {
                                values.push(item);
                                values.rotate_right(1);
                            }
                            std::cmp::Ordering::Equal => {}
                            std::cmp::Ordering::Greater => {
                                let last_index = values.len() - 1;
                                if last_index <= 1 {
                                    values.push(item);
                                    values[1..].rotate_right(1);
                                } else if let Err(offset) =
                                    values[1..last_index].binary_search(&item)
                                {
                                    values.push(item);
                                    values[1 + offset..].rotate_right(1);
                                }
                            }
                        }
                    }
                }
            } else {
                values.push(item);
            }
            return;
        }
        let first = &values[0];
        let last_index = values.len() - 1;
        let last = &values[last_index];
        if incoming.iter().all(|item| {
            item >= first
                && item <= last
                && (item == first
                    || item == last
                    || (last_index > 1 && values[1..last_index].binary_search(item).is_ok()))
        }) {
            return;
        }
    }
    values.append(&mut incoming);
    values.sort_unstable();
    values.dedup();
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallableInvocationTarget {
    Machine(MachineId),
    Value(ValueId, CallableContractId),
    Opaque,
}

pub use semantic_vocabulary::CallableInvocationSite;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallableInvocation {
    pub site: CallableInvocationSite,
    pub operation: Option<OperationId>,
    pub boundary: Option<BoundaryMachineId>,
    pub position: DescriptorPosition,
    pub successor: Option<usize>,
    pub target: CallableInvocationTarget,
    pub scalar_arguments: Vec<ValueId>,
    pub structural_arguments: Vec<DescriptorLocation>,
    pub structural_actual_types: Vec<(StructuralTypeId, crate::StructuralAccess)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReachedCallableTarget {
    Declaration(MachineId),
    Callable(CallableValuePossibilities),
    /// The current operation has opaque code, not an absent call edge.
    Opaque,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReachableCallableInvocation {
    pub caller: MachineId,
    pub invocation: CallableInvocation,
    pub target: ReachedCallableTarget,
    pub selected_machines: Vec<MachineId>,
}

impl ReachableCallableInvocation {
    pub fn targets_are_resolved(&self) -> bool {
        !self.selected_machines.is_empty()
            && match &self.target {
                ReachedCallableTarget::Declaration(_) => true,
                ReachedCallableTarget::Callable(values) => values.is_resolved(),
                ReachedCallableTarget::Opaque => false,
            }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReachableCallableInvocations {
    pub roots: Vec<MachineId>,
    pub reached_machines: Vec<MachineId>,
    pub invocations: Vec<ReachableCallableInvocation>, // Sorted by `(caller, invocation.site)`.
    pub inputs: Vec<(CallableFormalInput, CallableValuePossibilities)>,
}

impl ReachableCallableInvocations {
    pub fn site(
        &self,
        caller: MachineId,
        site: CallableInvocationSite,
    ) -> Option<&ReachableCallableInvocation> {
        let first = self.invocations.first()?;
        let key = (caller, site);
        let first_key = (first.caller, first.invocation.site);
        if key < first_key {
            return None;
        }
        if key == first_key {
            return Some(first);
        }
        let last_index = self.invocations.len() - 1;
        let last = &self.invocations[last_index];
        let last_key = (last.caller, last.invocation.site);
        if key > last_key {
            return None;
        }
        if key == last_key {
            return Some(last);
        }
        if last_index <= 1 {
            return None;
        }
        self.invocations[1..last_index]
            .binary_search_by_key(&key, |row| (row.caller, row.invocation.site))
            .ok()
            .map(|offset| &self.invocations[1 + offset])
    }

    pub fn operation(
        &self,
        caller: MachineId,
        operation: OperationId,
    ) -> Result<Option<&ReachableCallableInvocation>, &'static str> {
        let Some(first) = self.invocations.first() else {
            return Ok(None);
        };
        let last_index = self.invocations.len() - 1;
        if caller < first.caller || caller > self.invocations[last_index].caller {
            return Ok(None);
        }
        let start = if caller == first.caller {
            0
        } else if last_index == 1 {
            1
        } else {
            1 + self.invocations[1..].partition_point(|row| row.caller < caller)
        };
        let mut matches = self.invocations[start..]
            .iter()
            .take_while(|row| row.caller == caller)
            .filter(|row| row.invocation.operation == Some(operation));
        let first = matches.next();
        if matches.next().is_some() {
            return Err("reached callable invocation has an ambiguous operation association");
        }
        Ok(first)
    }
}
