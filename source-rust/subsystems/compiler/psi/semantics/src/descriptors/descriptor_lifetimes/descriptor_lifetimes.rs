// Descriptor lifetimes track how a formed descriptor or borrowed header flows
// across a machine's per-position graph (`DescriptorFlowStep` and
// `DescriptorFlowEdge`). Each step records its definitions, consumed moves,
// value transfers, authority derivations, observed inputs, and successor edges;
// `live_positions` walks those edges backward to find demanded positions and
// carriers, `transport` propagates surviving and must-authorized locations
// forward, `lifetimes` combines both into `DescriptorLifetime` (including
// recurring view-reborrow handoffs), and `loan_choices` / `residences` resolve
// joined loan authority and storage residences on top of the same graph.
//
// This module owns only graph-level descriptor transport, liveness, and
// authority queries over already-built `DescriptorFlowStep` maps. Lowering
// Terminal Psi instructions into flow steps lives in `descriptor_results`, and
// inter-machine storage/content resolution lives in `dataflow`.

use crate::descriptor_results::FlatIdSet;
#[cfg(test)]
use semantic_vocabulary::{EdgeId, ObligationId};
pub use terminal_psi::types::descriptor_locations::{
    DescriptorLocation, DescriptorPathSegment, DescriptorPosition,
};

pub(crate) mod arrivals;
pub use arrivals::{
    DescriptorContentsQuery, DescriptorContentsStep, DescriptorFlowBinding, DescriptorFlowSource,
};
mod flow;
pub use flow::{DescriptorSteps, PreparedFlow, RawFlow};
mod lifetimes;
mod live_positions;
mod loan_choices;
pub(crate) mod locations;
pub(crate) mod residences;
mod transport;
pub(crate) use transport::{CompactLocations, LocSet};

#[cfg(test)]
pub(crate) use lifetimes::descriptor_successor_lifetime;
pub(crate) use lifetimes::{
    CompactLifetime, ReturnedLoanOrigin, descriptor_continuation_locations_indexed,
    descriptor_entry_lifetime, descriptor_entry_lifetime_compact_indexed,
    descriptor_entry_lifetime_indexed, descriptor_location_lifetime_compact_indexed,
    descriptor_location_lifetime_with_contents_indexed, value_locations,
};
pub use lifetimes::{
    DescriptorLifetime, FlowPredecessors, descriptor_location_lifetime,
    descriptor_location_lifetime_indexed, descriptor_successor_lifetime_indexed,
};
pub use live_positions::DeadTailCutoff;
#[cfg(test)]
use live_positions::{DescriptorStart, location_live_positions};
pub(crate) use loan_choices::joined_loan_authority;
pub use loan_choices::{DescriptorLoanChoice, LoanChoice, LoanChoiceArrival};
pub use locations::{
    StructuralTypeIndex, canonical_descriptor_location, descriptor_location,
    descriptor_location_type, descriptor_path, fixed_runtime_index_alternatives,
    resolved_view_element_descriptor_prefix, view_element_descriptor_prefix,
};
pub(crate) use residences::{DescriptorResidenceRules, descriptor_residence_live_positions};
use transport::{transport_authority, transport_authority_slice};

/// The operand order also identifies captured constructor elements. A
/// memory operation belongs to its original typed source, not to aliases
/// later added solely to keep a loan alive. Its observation is absent when
/// a replacement does not read the old value. An unavailable source cannot
/// establish permission even when its whole root is observed for liveness.
pub(crate) type DescriptorFlowInput = (
    Option<DescriptorLocation>,
    Option<(access_vocabulary::AccessOperation, DescriptorFlowSource)>,
);

/// A checked execution-owner operation at its original instruction. Park
/// has no owner result, and records its anchor read as a direct flow input.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ActivationAccess {
    Prepare(semantic_vocabulary::MachineId),
    Step(semantic_vocabulary::MachineId),
    Resume,
}

/// Compact view of a [`DescriptorFlowStep`]'s outgoing control edges.
/// Non-terminator operations store their single plain fallthrough inline with
/// zero heap allocation; terminators and externally constructed steps use
/// `Edges`.
#[derive(Clone, Copy)]
pub enum FlowSuccessors<'a> {
    Fallthrough(DescriptorPosition),
    Edges(&'a [DescriptorFlowEdge]),
}

#[derive(Clone, Default)]
pub struct DescriptorFlowStep {
    pub activation_access: Option<(semantic_vocabulary::OperationId, ActivationAccess)>,
    /// Raw borrow formation consumes addresses already evaluated at earlier cuts.
    pub native_borrow: Option<
        std::sync::Arc<(
            DescriptorLocation,
            Vec<super::descriptor_results::NativeAddressObservation>,
        )>,
    >,
    /// The view whose backing this instruction writes. Its current loan
    /// identifies the bytes.
    pub byte_write: Option<super::descriptor_results::DescriptorContentsQuery>,
    pub definitions: Vec<DescriptorLocation>, // Locations overwritten or consumed at this position.
    /// The subset of `definitions` that an owned move consumes rather
    /// than overwrites. Loan liveness treats both alike. Descriptor
    /// dataflow keeps a consumed parameter's entry value readable, so the
    /// machine's summary can still report the caller's storage behind a
    /// reference the parameter held.
    pub consumed: Vec<DescriptorLocation>,
    pub derivations: Vec<(DescriptorLocation, DescriptorLocation)>, // `(source, destination)` descriptor-carrying copies and projections.
    /// Exact value copies, including whole records with no descriptor
    /// slots. Backing-preserving projections and content transformations
    /// remain ordinary derivations and cannot transport membership facts.
    pub value_transfers: Vec<(DescriptorLocation, DescriptorLocation)>,
    /// Exact scalar inputs stored by this operation. Expanded numeric terms
    /// can prove equalities but cannot stand in for the copied value.
    pub scalar_value_stores: Vec<(DescriptorLocation, semantic_vocabulary::ValueId)>,
    pub authority_derivations: Vec<(DescriptorLocation, DescriptorLocation)>, // `(source, destination)` transfers that preserve loan authority.
    /// A view formation taking a new loan of an existing view's payload.
    pub view_reborrow: Option<terminal_psi::StructuralAccess>,
    pub inputs: Vec<DescriptorFlowInput>, // Observed loan reads and memory accesses at this step, in operand order.
    pub may_escape: bool, // True when this step can expose live descriptors beyond the machine.
    /// True only for `OperationKind::ReleaseReference`, which disposes a dead
    /// descriptor slot without reading, writing, or aliasing its referent.
    pub releases_reference: bool,
    /// Actual outer borrows local to this invocation. All descriptor contents
    /// behind those addresses retain the call's ordinary escape account.
    pub invocation_addresses: Vec<DescriptorLocation>,
    pub successors: Vec<DescriptorFlowEdge>, // Outgoing non-fallthrough control edges (terminators and external builders).
    /// Zero-alloc plain fallthrough target for non-terminator operations (no
    /// edge ID, effects, definitions, parameters, bindings, or borrowed header ends).
    pub fallthrough: Option<DescriptorPosition>,
}

impl DescriptorFlowStep {
    #[inline]
    pub fn set_fallthrough(&mut self, target: DescriptorPosition) {
        self.successors.clear();
        self.fallthrough = Some(target);
    }

    #[inline]
    pub fn flow_successors(&self) -> FlowSuccessors<'_> {
        if self.successors.is_empty()
            && let Some(target) = self.fallthrough
        {
            FlowSuccessors::Fallthrough(target)
        } else {
            FlowSuccessors::Edges(&self.successors)
        }
    }

    #[inline]
    pub fn successor_count(&self) -> usize {
        match self.flow_successors() {
            FlowSuccessors::Fallthrough(_) => 1,
            FlowSuccessors::Edges(edges) => edges.len(),
        }
    }

    #[inline]
    pub fn has_successors(&self) -> bool {
        self.successor_count() != 0
    }

    #[inline]
    pub fn plain_fallthrough_target(&self) -> Option<DescriptorPosition> {
        match self.flow_successors() {
            FlowSuccessors::Fallthrough(target) => Some(target),
            FlowSuccessors::Edges([edge]) if edge.is_plain_fallthrough() => Some(edge.target),
            FlowSuccessors::Edges(_) => None,
        }
    }

    #[inline]
    pub fn successor_target(&self, ordinal: usize) -> Option<DescriptorPosition> {
        match self.flow_successors() {
            FlowSuccessors::Fallthrough(target) => (ordinal == 0).then_some(target),
            FlowSuccessors::Edges(edges) => edges.get(ordinal).map(|edge| edge.target),
        }
    }

    #[inline]
    pub fn for_each_successor_target(&self, mut visit: impl FnMut(DescriptorPosition)) {
        match self.flow_successors() {
            FlowSuccessors::Fallthrough(target) => visit(target),
            FlowSuccessors::Edges(edges) => {
                for edge in edges {
                    visit(edge.target);
                }
            }
        }
    }

    /// Expands an inline `fallthrough` into a single-element `successors`
    /// vector for external callers that read `step.successors` directly.
    pub fn materialize_fallthrough(&mut self) {
        if let Some(target) = self.fallthrough.take()
            && self.successors.is_empty()
        {
            self.successors.push(DescriptorFlowEdge {
                borrowed_header_ends: Default::default(),
                edge: None,
                effects: Vec::new(),
                definitions: Vec::new(),
                target,
                parameters: Vec::new(),
                bindings: Vec::new(),
            });
        }
    }

    #[inline]
    pub(crate) fn is_pure_fallthrough_step(&self) -> bool {
        self.fallthrough.is_some()
            && self.successors.is_empty()
            && self.definitions.is_empty()
            && self.consumed.is_empty()
            && self.derivations.is_empty()
            && self.value_transfers.is_empty()
            && self.scalar_value_stores.is_empty()
            && self.authority_derivations.is_empty()
            && self.inputs.is_empty()
            && self.invocation_addresses.is_empty()
    }

    pub(crate) fn compact(&mut self) {
        if self.is_pure_fallthrough_step()
            && self.definitions.capacity() == 0
            && self.consumed.capacity() == 0
            && self.derivations.capacity() == 0
            && self.value_transfers.capacity() == 0
            && self.scalar_value_stores.capacity() == 0
            && self.authority_derivations.capacity() == 0
            && self.inputs.capacity() == 0
            && self.invocation_addresses.capacity() == 0
            && self.successors.capacity() == 0
        {
            return;
        }
        self.definitions.shrink_to_fit();
        self.consumed.shrink_to_fit();
        self.derivations.shrink_to_fit();
        self.value_transfers.shrink_to_fit();
        self.scalar_value_stores.shrink_to_fit();
        self.authority_derivations.shrink_to_fit();
        self.inputs.shrink_to_fit();
        self.invocation_addresses.shrink_to_fit();
        self.successors.shrink_to_fit();
        for edge in &mut self.successors {
            edge.definitions.shrink_to_fit();
            edge.effects.shrink_to_fit();
            edge.parameters.shrink_to_fit();
            edge.bindings.shrink_to_fit();
        }
    }

    pub(crate) fn copy_value(
        &mut self,
        source: DescriptorLocation,
        destination: DescriptorLocation,
    ) {
        self.value_transfers
            .push((source.clone(), destination.clone()));
        self.derivations.push((source, destination));
    }

    pub fn transport_authority(
        &self,
        before: &FlatIdSet<DescriptorLocation>,
        may: bool,
    ) -> FlatIdSet<DescriptorLocation> {
        transport_authority(
            before,
            &self.definitions,
            self.authority_derivations
                .iter()
                .map(|(source, destination)| (source, destination)),
            false,
            may,
        )
    }

    pub(crate) fn transport_authority_slice(
        &self,
        before: &[DescriptorLocation],
        may: bool,
    ) -> Vec<DescriptorLocation> {
        transport_authority_slice(
            before,
            &self.definitions,
            self.authority_derivations
                .iter()
                .map(|(source, destination)| (source, destination)),
            false,
            may,
        )
    }

    pub fn observed_inputs(&self) -> impl Iterator<Item = &DescriptorLocation> {
        self.inputs.iter().filter_map(|(input, _)| input.as_ref())
    }

    /// A value-transfer rewrite can refine the loan observations without
    /// replacing the instruction's actual memory operations. Constructor
    /// operands are never rewritten here: their order and duplicates are
    /// the captured element roster.
    pub fn replace_value_inputs(&mut self, inputs: impl IntoIterator<Item = DescriptorLocation>) {
        self.inputs.retain(|(_, access)| access.is_some());
        for (observed, _) in &mut self.inputs {
            *observed = None;
        }
        self.inputs
            .extend(inputs.into_iter().map(|input| (Some(input), None)));
    }
}

#[derive(Clone)]
pub struct DescriptorFlowEdge {
    /// A fully restored block borrow can stop naming its captured address on
    /// this edge. Loans stored in its fields keep their own coordinates.
    pub borrowed_header_ends: std::sync::Arc<[semantic_vocabulary::PlaceId]>,
    /// Sources consumed on this selected edge. Destination parameters
    /// remain a separate roster, so swaps capture every old value before
    /// any source or destination is retired.
    pub definitions: Vec<DescriptorLocation>,
    /// Present for a genuine Terminal successor, absent on an internal
    /// operation sequence edge. Cleanup calls select this exact edge.
    pub edge: Option<semantic_vocabulary::EdgeId>,
    /// Prepared ordinary call effects, in this edge's exact action order.
    /// Their inputs are observed at the genuine source terminator cut.
    pub effects: Vec<(
        crate::descriptor_results::DescriptorInvocationOwner,
        DescriptorFlowStep,
    )>,
    pub target: DescriptorPosition, // Destination `(BlockId, ordinal)` reached by this edge.
    pub parameters: Vec<DescriptorLocation>, // Target block parameters overwritten on entry to `target`.
    pub bindings: Vec<DescriptorFlowBinding>, // Edge argument-to-parameter transfers captured before `definitions` retire.
}

impl DescriptorFlowEdge {
    /// A borrowed header keeps the permission of the actual it names.
    /// When the actual crosses a reference, its immediate descriptor is
    /// the authorizing name; an inline projection keeps its root's loan.
    pub(crate) fn borrowed_authority<'a>(
        &'a self,
        name: &'a DescriptorLocation,
    ) -> impl Iterator<Item = DescriptorLocation> + 'a {
        self.bindings
            .iter()
            .filter(|binding| {
                binding.access != terminal_psi::StructuralAccess::Owned
                    && binding.source_access == binding.access
            })
            .filter_map(move |binding| {
                let source = binding.source.exact_location()?;
                let parent = source
                    .path
                    .iter()
                    .rposition(|step| *step == DescriptorPathSegment::Referent);
                let prefix = parent.map_or(&[][..], |position| &source.path[..position]);
                (name.root == source.root && name.path == prefix).then(|| binding.parameter.clone())
            })
    }

    pub fn derivations(
        &self,
    ) -> impl Clone + Iterator<Item = (&DescriptorLocation, &DescriptorLocation)> {
        self.bindings
            .iter()
            .filter_map(DescriptorFlowBinding::locations)
    }

    fn authority_derivations(
        &self,
    ) -> impl Clone + Iterator<Item = (&DescriptorLocation, &DescriptorLocation)> {
        self.bindings
            .iter()
            .filter(|binding| {
                binding.access == terminal_psi::StructuralAccess::Owned
                    || binding.source_access == binding.access
            })
            .filter_map(DescriptorFlowBinding::locations)
    }

    fn ends_address(&self, name: &DescriptorLocation) -> bool {
        name.path.is_empty() && self.borrowed_header_ends.contains(&name.root)
    }

    /// Move the available names across this exact successor. Cleanup
    /// affects names that remain in storage. A block argument instead
    /// keeps the value captured before running the cleanup.
    pub(crate) fn is_plain_fallthrough(&self) -> bool {
        self.borrowed_header_ends.is_empty()
            && self.parameters.is_empty()
            && self.definitions.is_empty()
            && self.effects.is_empty()
            && self.bindings.is_empty()
    }

    pub(crate) fn transport_locations(
        &self,
        before: &FlatIdSet<DescriptorLocation>,
        invalidate_containers: bool,
        may: bool,
    ) -> FlatIdSet<DescriptorLocation> {
        if self.is_plain_fallthrough() {
            return before.clone();
        }
        let definitions: std::borrow::Cow<'_, [DescriptorLocation]> = if self.parameters.is_empty()
        {
            std::borrow::Cow::Borrowed(&self.definitions)
        } else if self.definitions.is_empty() {
            std::borrow::Cow::Borrowed(&self.parameters)
        } else {
            let mut combined = Vec::with_capacity(self.parameters.len() + self.definitions.len());
            combined.extend(self.parameters.iter().cloned());
            combined.extend(self.definitions.iter().cloned());
            std::borrow::Cow::Owned(combined)
        };
        let after_cleanup: std::borrow::Cow<'_, FlatIdSet<DescriptorLocation>> =
            if self.effects.is_empty() {
                std::borrow::Cow::Borrowed(before)
            } else {
                let mut current = before.clone();
                for (_, effect) in &self.effects {
                    let derivations = if invalidate_containers {
                        &effect.derivations
                    } else {
                        &effect.authority_derivations
                    };
                    current = transport_authority(
                        &current,
                        &effect.definitions,
                        derivations
                            .iter()
                            .map(|(source, destination)| (source, destination)),
                        invalidate_containers,
                        may,
                    );
                }
                std::borrow::Cow::Owned(current)
            };
        let mut transported = transport_authority(
            &after_cleanup,
            &definitions,
            std::iter::empty(),
            invalidate_containers,
            may,
        );
        if !self.borrowed_header_ends.is_empty() {
            transported.retain(|name| !self.ends_address(name));
        }
        if !self.bindings.is_empty() {
            let captured = if invalidate_containers {
                transport_authority(
                    before,
                    &definitions,
                    self.derivations(),
                    invalidate_containers,
                    may,
                )
            } else {
                transport_authority(
                    before,
                    &definitions,
                    self.authority_derivations(),
                    invalidate_containers,
                    may,
                )
            };
            transported.extend(captured.into_iter().filter(|name| {
                self.bindings
                    .iter()
                    .any(|binding| binding.parameter.contains(name))
            }));
            if !invalidate_containers {
                for name in before {
                    transported.extend(self.borrowed_authority(name));
                }
            }
        }
        transported
    }

    pub(crate) fn transport_locations_slice(
        &self,
        before: &[DescriptorLocation],
        invalidate_containers: bool,
        may: bool,
    ) -> Vec<DescriptorLocation> {
        if self.is_plain_fallthrough() {
            return before.to_vec();
        }
        let definitions: std::borrow::Cow<'_, [DescriptorLocation]> = if self.parameters.is_empty()
        {
            std::borrow::Cow::Borrowed(&self.definitions)
        } else if self.definitions.is_empty() {
            std::borrow::Cow::Borrowed(&self.parameters)
        } else {
            let mut combined = Vec::with_capacity(self.parameters.len() + self.definitions.len());
            combined.extend(self.parameters.iter().cloned());
            combined.extend(self.definitions.iter().cloned());
            std::borrow::Cow::Owned(combined)
        };
        let after_cleanup: std::borrow::Cow<'_, [DescriptorLocation]> = if self.effects.is_empty() {
            std::borrow::Cow::Borrowed(before)
        } else {
            let mut current = before.to_vec();
            for (_, effect) in &self.effects {
                let derivations = if invalidate_containers {
                    &effect.derivations
                } else {
                    &effect.authority_derivations
                };
                current = transport_authority_slice(
                    &current,
                    &effect.definitions,
                    derivations
                        .iter()
                        .map(|(source, destination)| (source, destination)),
                    invalidate_containers,
                    may,
                );
            }
            std::borrow::Cow::Owned(current)
        };
        let mut transported = transport_authority_slice(
            &after_cleanup,
            &definitions,
            std::iter::empty(),
            invalidate_containers,
            may,
        );
        if !self.borrowed_header_ends.is_empty() {
            transported.retain(|name| !self.ends_address(name));
        }
        if !self.bindings.is_empty() {
            let captured = if invalidate_containers {
                transport_authority_slice(
                    before,
                    &definitions,
                    self.derivations(),
                    invalidate_containers,
                    may,
                )
            } else {
                transport_authority_slice(
                    before,
                    &definitions,
                    self.authority_derivations(),
                    invalidate_containers,
                    may,
                )
            };
            let before_extend = transported.len();
            transported.extend(captured.into_iter().filter(|name| {
                self.bindings
                    .iter()
                    .any(|binding| binding.parameter.contains(name))
            }));
            if !invalidate_containers {
                for name in before {
                    transported.extend(self.borrowed_authority(name));
                }
            }
            if transported.len() > before_extend
                && transported.len() > 1
                && !transported.is_sorted_by(|left, right| left < right)
            {
                transported.sort_unstable();
                transported.dedup();
            }
        }
        transported
    }

    fn forward_effects(
        &self,
        source: &DescriptorLocation,
        authority: bool,
    ) -> Vec<DescriptorLocation> {
        if self.effects.is_empty() {
            if self.ends_address(source)
                || self
                    .parameters
                    .iter()
                    .chain(&self.definitions)
                    .any(|definition| definition.contains(source))
            {
                return Vec::new();
            }
            return vec![source.clone()];
        }
        let mut names = vec![source.clone()];
        let mut next_names = Vec::new();
        for (_, effect) in &self.effects {
            let derivations = if authority {
                &effect.authority_derivations
            } else {
                &effect.derivations
            };
            next_names.clear();
            for name in &names {
                if !effect
                    .definitions
                    .iter()
                    .any(|definition| definition.contains(name))
                {
                    next_names.push(name.clone());
                }
                for (from, to) in derivations {
                    if let Some(moved) = name.transported(from, to) {
                        next_names.push(moved);
                    }
                }
            }
            std::mem::swap(&mut names, &mut next_names);
            if !names.is_sorted_by(|left, right| left < right) {
                names.sort_unstable();
                names.dedup();
            }
        }
        names.retain(|name| {
            !self.ends_address(name)
                && !self
                    .parameters
                    .iter()
                    .chain(&self.definitions)
                    .any(|definition| definition.contains(name))
        });
        names
    }

    fn forward_authority(&self, source: &DescriptorLocation) -> Vec<DescriptorLocation> {
        if self.is_plain_fallthrough() {
            return vec![source.clone()];
        }
        let mut result = self.forward_effects(source, true);
        if !self.bindings.is_empty() {
            result.extend(
                self.authority_derivations()
                    .filter_map(|(actual, parameter)| source.transported(actual, parameter)),
            );
            result.extend(self.borrowed_authority(source));
        }
        result
    }

    pub fn forward(&self, source: &DescriptorLocation) -> Vec<DescriptorLocation> {
        if self.is_plain_fallthrough() {
            return vec![source.clone()];
        }
        let mut result = self.forward_effects(source, false);
        if !self.bindings.is_empty() {
            result.extend(
                self.derivations()
                    .filter_map(|(actual, parameter)| source.transported(actual, parameter)),
            );
        }
        result
    }
}

pub(crate) fn purge_thread_local_scratch() {
    live_positions::purge_thread_local_scratch();
    residences::purge_thread_local_scratch();
    transport::purge_thread_local_scratch();
}

#[cfg(test)]
mod resource_tests;
