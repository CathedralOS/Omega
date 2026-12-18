// Union-find index over tied virtual-register pairs (`TiedRegisters`) used by
// early-clobber validation in liveness and live-range analyses.
//
// We deduplicate the directed `(source, definition)` tie edges, collect the
// sorted set of participating registers, union each pair by component size,
// flatten every parent pointer to its root, and count how many early-clobber
// definitions land in each connected component. Queries then run in O(log E)
// binary search plus a single direct root lookup with no mutation.

// Scope boundary: this module only tracks tie membership and per-component
// early-definition counts. Register coalescing and home assignment live in the
// allocator.

// Provenance: unit tests for cycle chains and independent component counts
// live in `tied_registers/tests.rs`.

use selected_instructions::VirtualRegisterId;

/// Early-clobber validation needs both direct, directed ties and the number of
/// tied early definitions connected through any chain of ties. Resolve the
/// chains once and use compact indices for the registers that participate.
pub(crate) struct TiedRegisters {
    edges: Vec<(VirtualRegisterId, VirtualRegisterId)>, // Sorted, deduplicated directed `(source, definition)` tie pairs.
    registers: Vec<VirtualRegisterId>, // Sorted, deduplicated participating registers; index matches `components`.
    components: Vec<Component>, // Parallel to `registers`; every `root` is flattened before `new` returns.
}

struct Component {
    root: usize, // Index in `components` of this node's representative (finalized to the true root).
    size: usize, // Union-by-size weight; only meaningful on component roots during construction.
    early_definitions: usize, // Count of early-clobber definitions in this component; stored on the root.
}

impl TiedRegisters {
    pub(crate) fn new(
        mut edges: Vec<(VirtualRegisterId, VirtualRegisterId)>,
        early_definitions: impl IntoIterator<Item = VirtualRegisterId>,
    ) -> Self {
        if edges.is_empty() {
            return Self {
                edges,
                registers: Vec::new(),
                components: Vec::new(),
            };
        }
        if edges.len() > 1 {
            edges.sort_unstable();
            edges.dedup();
        }
        let mut registers = Vec::with_capacity(edges.len() * 2);
        for &(source, definition) in &edges {
            registers.push(source);
            registers.push(definition);
        }
        if registers.len() > 1 {
            registers.sort_unstable();
            registers.dedup();
        }
        let mut components: Vec<_> = (0..registers.len())
            .map(|root| Component {
                root,
                size: 1,
                early_definitions: 0,
            })
            .collect();
        for (source, definition) in &edges {
            let source = registers.binary_search(source).unwrap();
            let definition = registers.binary_search(definition).unwrap();
            let mut left = component_root(&mut components, source);
            let mut right = component_root(&mut components, definition);
            if left == right {
                continue;
            }
            if components[left].size < components[right].size {
                std::mem::swap(&mut left, &mut right);
            }
            components[right].root = left;
            components[left].size += components[right].size;
        }
        // Flatten every node directly to its root so `is_only_early_definition`
        // can read `components[components[index].root]` with `&self` and one hop.
        for index in 0..components.len() {
            component_root(&mut components, index);
        }
        for definition in early_definitions {
            if let Ok(index) = registers.binary_search(&definition) {
                let root = components[index].root;
                components[root].early_definitions += 1;
            }
        }
        Self {
            edges,
            registers,
            components,
        }
    }

    pub(crate) fn contains(&self, register: VirtualRegisterId) -> bool {
        self.registers.binary_search(&register).is_ok()
    }

    pub(crate) fn is_only_early_definition(
        &self,
        source: VirtualRegisterId,
        definition: VirtualRegisterId,
    ) -> bool {
        self.edges.binary_search(&(source, definition)).is_ok()
            && self
                .registers
                .binary_search(&definition)
                .is_ok_and(|index| {
                    self.components[self.components[index].root].early_definitions == 1
                })
    }
}

fn component_root(components: &mut [Component], mut index: usize) -> usize {
    while index != components[index].root {
        let parent = components[index].root;
        components[index].root = components[parent].root;
        index = components[index].root;
    }
    index
}

#[cfg(test)]
mod tests;
