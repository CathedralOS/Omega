// Support for descriptor_results::invocation: tracks private caller inputs, unexposed locals, private sum tags, and per-call mutable-argument restorations that checked calls cannot overwrite.

use super::{
    DescriptorLocation, DescriptorPosition, FlatIdMap, PlaceId, StructuralPlaceKind,
    StructuralTypeId,
};
use terminal_psi::{OperationKind, StructuralAccess, TerminalMachine, TerminalModule, Terminator};

/// Declared `@mutable` parameter qualification contract that a checked call
/// restores on normal return for its actual argument location.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RestoredMutableArgument {
    pub(crate) root: PlaceId, // Root place of the mutable argument whose contract restores on return.
    pub(crate) exact_path: Option<Vec<terminal_psi::StructuralPathSegment>>, // Exact static path when the argument is not runtime-indexed.
    pub(crate) fixed_array_prefix: Option<Vec<terminal_psi::StructuralPathSegment>>, // Enclosing fixed-array prefix when indexed at runtime.
    pub(crate) qualifications: Vec<semantic_vocabulary::StructuralDomainId>, // Whole-value domain memberships restored on return.
    pub(crate) projected_qualifications: Vec<terminal_psi::StructuralPathQualification>, // Sub-path domain memberships restored on return.
}

fn hash_descriptor_position(position: DescriptorPosition) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one(position)
}

#[derive(Default)]
pub(crate) struct CallRestorationTable {
    entries: arena::InlineProbeTable<(DescriptorPosition, Vec<RestoredMutableArgument>)>, // Append-only per-position restoration rows.
}

impl CallRestorationTable {
    fn get(&self, position: DescriptorPosition) -> Option<&[RestoredMutableArgument]> {
        let hash = hash_descriptor_position(position);
        self.entries
            .get(hash, |(entry_position, _)| *entry_position == position)
            .map(|(_, rows)| rows.as_slice())
    }

    fn record(&mut self, position: DescriptorPosition, rows: Vec<RestoredMutableArgument>) {
        let hash = hash_descriptor_position(position);
        if let Some((_, existing)) = self
            .entries
            .get_mut(hash, |(entry_position, _)| *entry_position == position)
        {
            existing.extend(rows);
        } else {
            let _ = self.entries.push_unchecked(hash, (position, rows));
        }
    }
}

/// Scalar-only observations share one set of unexposed inputs. An ordinary
/// call can also preserve a selected case whose tag the caller never exposes.
#[derive(Default)]
pub struct PrivateStorage {
    observations: Vec<DescriptorPosition>, // Sorted positions of zero-arg closed scalar/unit boundary observations.
    roots: Vec<PlaceId>, // Sorted owned scalar-record parameter places never exposed to any storage use.
    pub(crate) read_only_boundary_calls: Vec<DescriptorPosition>, // Sorted closed boundary calls with no mutable/write arguments or reference outputs.
    /// Synchronous provider calls with a fixed empty service contract.
    pub(crate) closed_provider_calls: Vec<DescriptorPosition>, // Sorted for binary search.
    pub(crate) unexposed_locals: Vec<PlaceId>, // Sorted local places whose address never escapes.
    pub(crate) case_tags: Vec<DescriptorLocation>, // Sum tag locations whose enclosing storage is never exposed to a call.
    pub(crate) typed_memory: bool, // True when the machine stays within typed memory (no raw-memory escape).
    /// True when the machine's published service ceiling excludes both
    /// `BorrowMutabilityUpgrade` and `RawMemoryWrite`. Defaults to `false`
    /// (fail-closed) when no contract ceiling was computed.
    pub(crate) no_native_write_reach: bool,
    /// Mutable arguments whose contracts restore after each call.
    pub(crate) call_restorations: CallRestorationTable,
}

impl PrivateStorage {
    pub(crate) fn call_restorations_at(
        &self,
        position: DescriptorPosition,
    ) -> Option<&[RestoredMutableArgument]> {
        self.call_restorations.get(position)
    }

    pub(crate) fn record_call_restorations(
        &mut self,
        position: DescriptorPosition,
        rows: Vec<RestoredMutableArgument>,
    ) {
        self.call_restorations.record(position, rows);
    }

    pub(crate) fn compact(&mut self) {
        self.observations.shrink_to_fit();
        self.roots.shrink_to_fit();
        self.read_only_boundary_calls.shrink_to_fit();
        self.closed_provider_calls.shrink_to_fit();
        self.unexposed_locals.shrink_to_fit();
        self.case_tags.shrink_to_fit();
    }
}

impl super::DescriptorMachine {
    /// Calls cannot reach the inline bytes of a local whose address never escapes.
    pub(crate) fn is_unexposed_local_image_indexed(
        &self,
        type_index: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
        location: &DescriptorLocation,
    ) -> bool {
        if self
            .private_storage
            .unexposed_locals
            .binary_search(&location.root)
            .is_err()
        {
            return false;
        }
        location.path.is_empty()
            || self
                .place_types
                .get(&location.root)
                .is_some_and(|root_type| {
                    super::DescriptorContentsQuery::from_location(location)
                        .inline_layout_indexed(type_index, *root_type)
                        .is_some_and(|layout| layout.is_inline())
                })
    }
}

impl PrivateStorage {
    pub(super) fn at(&self, position: DescriptorPosition) -> &[PlaceId] {
        if self.observations.binary_search(&position).is_ok() {
            &self.roots
        } else {
            &[]
        }
    }
}

pub(super) fn across_closed_observations(
    module: &TerminalModule,
    machine: &TerminalMachine,
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    place_types: &FlatIdMap<PlaceId, StructuralTypeId>,
) -> (PrivateStorage, PrivateLocations, PrivateLocations) {
    let mut observations = Vec::new();
    let mut private_storage = PrivateStorage::default();
    let mut typed_memory = true;
    let mut local_homes = Vec::new();
    let mut private_tags = Vec::new();
    for parameter in &machine.structural_parameters {
        if parameter.access == StructuralAccess::Owned {
            local_homes.push(DescriptorLocation::whole(parameter.place));
        }
    }
    for block in &machine.blocks {
        for parameter in &block.structural_parameters {
            if parameter.access == StructuralAccess::Owned {
                local_homes.push(DescriptorLocation::whole(parameter.place));
            }
        }
        if let Terminator::StructuralCase { source, path, .. } = &block.terminator
            && machine.structural_place(*source).is_some_and(|place| {
                matches!(place.kind, StructuralPlaceKind::OperationResult { .. })
            })
            && let Some(&root_type) = place_types.get(source)
            && let Some(location) = types.descriptor_location(*source, root_type, path, None)
        {
            private_tags.push(location);
        }
        for (index, operation) in block.operations.iter().enumerate() {
            if let Some(result) = operation.result.structural() {
                local_homes.push(DescriptorLocation::whole(result.place));
            }
            if typed_memory {
                typed_memory = if matches!(
                    operation.kind,
                    OperationKind::UpgradeMutability { .. } | OperationKind::BorrowAt { .. }
                ) {
                    matches!(
                        crate::storage::native_borrows::required_authority(module, operation),
                        Ok(None)
                    )
                } else {
                    !matches!(
                        operation.kind,
                        OperationKind::PortWrite { .. } | OperationKind::RegisterAccess { .. }
                    )
                };
            }
            let OperationKind::BoundaryCall {
                boundary,
                arguments,
                structural_arguments,
                completion_receipts,
                ..
            } = &operation.kind
            else {
                continue;
            };
            let Some(contract) = module.boundary_machine(*boundary) else {
                continue;
            };
            let Ok(index) = u32::try_from(index) else {
                continue;
            };
            let position = (block.id, index);
            let Some(declaration) = contract.declaration.as_ref() else {
                continue;
            };
            if declaration.source.published_may_suspend
                || declaration.source.published_may_block
                || !super::boundary_calls::has_closed_service_reach(contract)
            {
                continue;
            }
            if declaration.execution == terminal_psi::CheckedBoundaryExecution::Provider
                && !contract.service_reach_is_installation_bound
            {
                private_storage.closed_provider_calls.push(position);
            }
            let no_reference_outputs = contract.reference_outputs.is_empty();
            if no_reference_outputs
                && structural_arguments.iter().all(|arg| {
                    !matches!(
                        arg.access,
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    )
                })
                && contract.structural_parameters.iter().all(|param| {
                    !matches!(
                        param.access,
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    )
                })
            {
                private_storage.read_only_boundary_calls.push(position);
            }
            if arguments.is_empty()
                && structural_arguments.is_empty()
                && completion_receipts.is_empty()
                && contract.parameter_order.is_empty()
                && no_reference_outputs
                && contract.content_guarantees.is_empty()
                && contract.program_local_root_introductions.is_empty()
                && contract.result_reference_regions.is_empty()
                && matches!(
                    contract.result,
                    terminal_psi::BoundaryMachineResult::Unit
                        | terminal_psi::BoundaryMachineResult::Scalar(_)
                )
            {
                observations.push(position);
            }
        }
    }
    private_storage.typed_memory = typed_memory;
    if private_storage.read_only_boundary_calls.len() > 1
        && !private_storage
            .read_only_boundary_calls
            .windows(2)
            .all(|pair| pair[0] < pair[1])
    {
        if !private_storage.read_only_boundary_calls.is_sorted() {
            private_storage.read_only_boundary_calls.sort_unstable();
        }
        private_storage.read_only_boundary_calls.dedup();
    }
    if private_storage.closed_provider_calls.len() > 1
        && !private_storage
            .closed_provider_calls
            .windows(2)
            .all(|pair| pair[0] < pair[1])
    {
        if !private_storage.closed_provider_calls.is_sorted() {
            private_storage.closed_provider_calls.sort_unstable();
        }
        private_storage.closed_provider_calls.dedup();
    }
    if observations.is_empty() {
        return (
            private_storage,
            PrivateLocations::new(local_homes),
            PrivateLocations::new(private_tags),
        );
    }
    let mut candidates: Vec<_> = machine
        .structural_parameters
        .iter()
        .filter(|formal| formal.access == StructuralAccess::Owned)
        .filter_map(|formal| {
            // Handles and views may reach mutable state outside this invocation.
            let value_type = module.structural_type(formal.structural_type)?;
            let terminal_psi::StructuralTypeShape::Record { fields, .. } = &value_type.shape else {
                return None;
            };
            fields
                .iter()
                .all(|field| {
                    matches!(
                        field.field_type,
                        terminal_psi::StructuralFieldType::Scalar(_)
                    )
                })
                .then_some((formal.place, true))
        })
        .collect();
    if candidates.is_empty() {
        return (
            private_storage,
            PrivateLocations::new(local_homes),
            PrivateLocations::new(private_tags),
        );
    }
    if candidates.len() > 1 && !candidates.windows(2).all(|pair| pair[0] < pair[1]) {
        if !candidates.is_sorted() {
            candidates.sort_unstable();
        }
        candidates.dedup();
    }
    let mut remaining_private = candidates.len();
    let mut expose = |place: PlaceId| -> bool {
        if let Ok(index) = candidates.binary_search_by_key(&place, |(place, _)| *place)
            && candidates[index].1
        {
            candidates[index].1 = false;
            remaining_private -= 1;
        }
        remaining_private == 0
    };
    'blocks: for block in &machine.blocks {
        for operation in &block.operations {
            if let OperationKind::MoveStructuralValue { source } = &operation.kind
                && source.access == StructuralAccess::Owned
                && source.path.is_empty()
            {
                // Transferring the complete value cannot expose its previous home.
                continue;
            }
            let mut exhausted = false;
            operation.kind.visit_storage_uses_with_arguments(
                |_| true,
                |storage, _| {
                    if let Some(root) = crate::storage::storage_use_root(storage)
                        && !exhausted
                        && expose(root)
                    {
                        exhausted = true;
                    }
                },
            );
            if exhausted {
                break 'blocks;
            }
        }
        let mut exhausted = false;
        block.terminator.visit_storage_uses_with_arguments(
            |_| true,
            |projection| {
                if !exhausted && expose(projection.root) {
                    exhausted = true;
                }
            },
        );
        if exhausted {
            break 'blocks;
        }
    }
    if remaining_private == 0 {
        return (
            private_storage,
            PrivateLocations::new(local_homes),
            PrivateLocations::new(private_tags),
        );
    }
    private_storage.roots = candidates
        .into_iter()
        .filter_map(|(place, private)| private.then_some(place))
        .collect();
    if observations.len() > 1 && !observations.windows(2).all(|pair| pair[0] < pair[1]) {
        if !observations.is_sorted() {
            observations.sort_unstable();
        }
        observations.dedup();
    }
    private_storage.observations = observations;
    (
        private_storage,
        PrivateLocations::new(local_homes),
        PrivateLocations::new(private_tags),
    )
}

/// A caller's local home or inline tag stays private until an operation
/// exposes the storage that contains it. Borrowing a selected field gives access only to that field.
/// Taking a raw address also rules out this proof for the enclosing storage.
pub(super) struct PrivateLocations(Vec<(DescriptorLocation, bool)>);

impl PrivateLocations {
    pub(super) fn new(mut tags: Vec<DescriptorLocation>) -> Self {
        if tags.len() > 1 && !tags.windows(2).all(|pair| pair[0] < pair[1]) {
            if !tags.is_sorted() {
                tags.sort_unstable();
            }
            tags.dedup();
        }
        Self(tags.into_iter().map(|tag| (tag, true)).collect())
    }

    #[inline]
    pub(super) fn contains_root(&self, root: PlaceId) -> bool {
        let start = self.0.partition_point(|(tag, _)| tag.root < root);
        self.0
            .get(start)
            .is_some_and(|(tag, private)| tag.root == root && *private)
    }

    pub(super) fn observe(&mut self, root: PlaceId, selected: Option<&DescriptorLocation>) {
        let start = self.0.partition_point(|(tag, _)| tag.root < root);
        for (tag, private) in &mut self.0[start..] {
            if tag.root != root {
                break;
            }
            if *private
                && !selected.is_some_and(|used| {
                    !crate::descriptors::dataflow::case_flow::values::overwrites_tag(used, tag)
                })
            {
                *private = false;
            }
        }
    }

    pub(super) fn finish(self) -> Vec<DescriptorLocation> {
        self.0
            .into_iter()
            .filter_map(|(tag, private)| private.then_some(tag))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descriptor_lifetimes::DescriptorPathSegment;
    use semantic_vocabulary::{StructuralCaseId, StructuralFieldId};

    #[test]
    fn a_payload_loan_keeps_its_tag_private_until_an_alias_can_reach_the_whole_sum() {
        let tag = DescriptorLocation::whole(PlaceId::new(1).unwrap());
        let mut payload = tag.clone();
        payload.path.extend([
            DescriptorPathSegment::Case(StructuralCaseId::new(1).unwrap()),
            DescriptorPathSegment::Field(StructuralFieldId::new(1).unwrap()),
        ]);
        let alias = DescriptorLocation::whole(PlaceId::new(2).unwrap());

        // A helper receives only the selected field, directly or through a reborrow.
        let mut field_loan = PrivateLocations::new(vec![tag.clone(), payload.clone()]);
        field_loan.observe(payload.root, Some(&payload));
        field_loan.observe(alias.root, Some(&alias));
        assert_eq!(field_loan.finish(), vec![tag.clone()]);

        // Passing the sum to a helper exposes every nested tag. Forwarding an alias
        // to another helper does not recover the case that preceded its formation.
        for forwarded in [false, true] {
            let mut whole_loan = PrivateLocations::new(vec![tag.clone(), payload.clone()]);
            whole_loan.observe(tag.root, Some(&tag));
            if forwarded {
                whole_loan.observe(alias.root, Some(&alias));
            }
            assert!(whole_loan.finish().is_empty());
        }

        let mut raw_address = PrivateLocations::new(vec![tag.clone()]);
        raw_address.observe(payload.root, None);
        assert!(raw_address.finish().is_empty());
    }

    #[test]
    fn call_restoration_table_promotes_past_inline_threshold_and_merges_rows() {
        use semantic_vocabulary::BlockId;

        let mut storage = PrivateStorage::default();
        let make_arg = |root_id: u64| RestoredMutableArgument {
            root: PlaceId::new(root_id).unwrap(),
            exact_path: None,
            fixed_array_prefix: None,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        };
        for step in (1..=36u32).rev() {
            let position = (BlockId::new(u64::from(step)).unwrap(), step * 2);
            storage.record_call_restorations(position, vec![make_arg(u64::from(step))]);
        }
        assert!(storage.call_restorations.entries.is_promoted());
        let repeat_position = (BlockId::new(7).unwrap(), 14);
        storage.record_call_restorations(repeat_position, vec![make_arg(700)]);
        let merged = storage
            .call_restorations_at(repeat_position)
            .expect("merged position present");
        assert_eq!(merged.len(), 2);
        assert_eq!(merged[0].root, PlaceId::new(7).unwrap());
        assert_eq!(merged[1].root, PlaceId::new(700).unwrap());
        assert!(
            storage
                .call_restorations_at((BlockId::new(999).unwrap(), 0))
                .is_none()
        );
    }
}
