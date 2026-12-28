// Preserves shared-referent domain memberships across reference-returning
// calls by intersecting the memberships held across all candidate origins.

use super::{ReferenceCallContract, ReferenceCallOrigin, ReferenceCallResult};
use crate::descriptors::descriptor_lifetimes::DescriptorPosition;
use crate::descriptors::descriptor_results::{
    self as descriptors, DescriptorAnalysis, DescriptorMachine, PayloadMembershipContract,
};
use crate::descriptors::row_source::DescriptorRowSource;
use semantic_vocabulary::{MachineId, PlaceId, ReferenceOriginExtent};
#[cfg(test)]
use terminal_psi::StructuralTypeDeclaration;
use terminal_psi::{
    Operation, ReferenceOriginProjection, StructuralAccess, StructuralOperationResult,
    StructuralPathQualification, StructuralPathSegment, StructuralResultDeclaration,
    StructuralTypeShape, TerminalMachine, TerminalModule,
};

pub struct ReferenceResultMemberships<'module, 'r> {
    module: &'module TerminalModule,
    rows: DescriptorRowSource<'r, 'module>,
    graph: std::cell::OnceCell<Vec<DescriptorMachine>>, // Lazily built only when a call returns a projected shared referent.
}

impl<'module, 'r> ReferenceResultMemberships<'module, 'r> {
    pub fn new(module: &'module TerminalModule) -> Self {
        Self::with_rows(DescriptorRowSource::new(module))
    }

    /// `new`, building the module's borrowed-storage rows with its shared
    /// analyses' machine lookup and type index.
    pub fn new_in(analyses: &'r crate::ModuleAnalyses<'module>) -> Self {
        Self::with_rows(DescriptorRowSource::of(analyses))
    }

    fn with_rows(rows: DescriptorRowSource<'r, 'module>) -> Self {
        Self {
            module: rows.module(),
            rows,
            graph: std::cell::OnceCell::new(),
        }
    }

    pub fn for_operation(
        &self,
        caller: &TerminalMachine,
        operation: &Operation,
    ) -> Result<Vec<StructuralPathQualification>, &'static str> {
        let (terminal_psi::call_structural_pair_pattern!(callee, structural_arguments, ..)) =
            &operation.kind
        else {
            return Ok(Vec::new());
        };
        let caller = self
            .module
            .machine(caller.id)
            .ok_or("reference call has no caller")?;
        let result = operation
            .result
            .structural()
            .ok_or("reference call has no result")?;
        let callee = self
            .module
            .machine(*callee)
            .ok_or("reference call has no callee")?;
        let public = crate::public_reference_result(
            self.module,
            caller.id,
            callee.id,
            operation.required_contract,
        )?;
        let contract = public
            .as_ref()
            .map_or(&callee.contract, |public| public.contract());
        let signature = contract
            .result
            .structural()
            .ok_or("reference callee has no result")?;
        if public.is_none() && signature.reference_sources.is_empty() {
            return Ok(Vec::new());
        }
        if result.structural_type != signature.structural_type
            || result.multiplicity != signature.multiplicity
        {
            return Err("reference call result disagrees with its public carrier");
        }
        let mut positions = caller.blocks.iter().flat_map(|block| {
            block
                .operations
                .iter()
                .enumerate()
                .filter_map(move |(ordinal, candidate)| {
                    (candidate.id == operation.id && candidate == operation)
                        .then_some((block.id, ordinal))
                })
        });
        let (block, ordinal) = positions
            .next()
            .ok_or("reference call has no current-body cut")?;
        if positions.next().is_some() {
            return Err("reference call has ambiguous current-body cuts");
        }
        let position = (
            block,
            u32::try_from(ordinal).map_err(|_| "call ordinal overflows")?,
        );
        let types = self.rows.type_index();
        let mappings = if let Some(public) = &public {
            super::bind_public_reference_call_results(types, public, structural_arguments)?
        } else {
            super::bind_reference_call_results(
                types,
                ReferenceCallContract::Machine {
                    parameters: &contract.structural_parameters,
                    sources: &signature.reference_sources,
                },
                structural_arguments,
            )?
        };
        preserve_call_memberships_indexed(
            types,
            &self.module.types.structural_domains,
            || {
                self.graph
                    .get_or_init(|| {
                        self.rows
                            .module_graph(descriptors::DescriptorSlotKind::BorrowedStorage)
                            .unwrap_or_default()
                    })
                    .as_slice()
            },
            caller.id,
            position,
            result,
            signature,
            &mappings,
            &|place| descriptors::terminal_payload_contract(caller, place),
        )
    }
}

#[cfg(test)]
fn preserve_call_memberships<'input>(
    types: &'input [StructuralTypeDeclaration],
    domains: &[terminal_psi::StructuralDomainDeclaration],
    graph: impl Fn() -> &'input [DescriptorMachine],
    identity: MachineId,
    position: DescriptorPosition,
    result: &StructuralOperationResult,
    declaration: &StructuralResultDeclaration,
    mappings: &[ReferenceCallResult],
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
) -> Result<Vec<StructuralPathQualification>, &'static str> {
    let type_index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
    preserve_call_memberships_indexed(
        &type_index,
        domains,
        graph,
        identity,
        position,
        result,
        declaration,
        mappings,
        source,
    )
}

fn preserve_call_memberships_indexed<'input>(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'input>,
    domains: &[terminal_psi::StructuralDomainDeclaration],
    graph: impl Fn() -> &'input [DescriptorMachine],
    identity: MachineId,
    position: DescriptorPosition,
    result: &StructuralOperationResult,
    declaration: &StructuralResultDeclaration,
    mappings: &[ReferenceCallResult],
    source: &impl Fn(PlaceId) -> Option<PayloadMembershipContract>,
) -> Result<Vec<StructuralPathQualification>, &'static str> {
    let types = type_index.types();
    if result.structural_type != declaration.structural_type
        || result.multiplicity != declaration.multiplicity
    {
        return Err("preserved reference result has a different declared carrier");
    }
    let replay_source = |place| {
        if place == result.place {
            Some(PayloadMembershipContract {
                scalar_observations: Vec::new(),
                scalar_requirements: Vec::new(),
                carrier: declaration.structural_type,
                qualifications: declaration.qualifications.to_vec(),
                projected_qualifications: declaration.projected_qualifications.to_vec(),
            })
        } else {
            source(place)
        }
    };
    let mut descriptor_analysis = None;
    let mut retained = Vec::new();
    let mappings_strictly_sorted = mappings.is_sorted_by(|left, right| left.path < right.path);
    for (ordinal, mapping) in mappings.iter().enumerate() {
        if !mappings_strictly_sorted
            && mappings[..ordinal]
                .iter()
                .any(|previous| previous.path == mapping.path)
        {
            return Err("returned reference membership repeats an output leaf");
        }
        let Some(leaf) =
            crate::runtime_structural_path_tip(type_index, result.structural_type, &mapping.path)
        else {
            return Err("returned reference membership has no typed leaf");
        };
        // Only a shared borrow can keep its referent's domain memberships
        // intact across the call; a mutable borrow allows writes that break
        // them, so we skip non-shared leaves without demanding the descriptor
        // graph.
        let StructuralTypeShape::Reference {
            referent,
            access: StructuralAccess::SharedBorrow,
        } = leaf.shape
        else {
            continue;
        };
        // Intersect memberships across every candidate origin so a preserved
        // qualification holds regardless of which branch produced the reference.
        let mut common: Option<PayloadMembershipContract> = None;
        let mut complete = !mapping.sources.is_empty();
        for candidate in &mapping.sources {
            let selected = (|| {
                if candidate.extent != ReferenceOriginExtent::Projected {
                    return None;
                }
                let ReferenceCallOrigin::Parameter { source: actual, .. } = &candidate.origin
                else {
                    return None;
                };
                let root = replay_source(actual.place)?;
                let mut path = Vec::with_capacity(actual.path.len() + candidate.suffix.len());
                path.extend_from_slice(&actual.path);
                path.extend(candidate.suffix.iter().map(|projection| match projection {
                    ReferenceOriginProjection::Exact(segment) => segment.clone(),
                    ReferenceOriginProjection::Element => StructuralPathSegment::AllElements,
                }));
                if let Some((StructuralPathSegment::Referent, prefix)) = path.split_last()
                    && crate::qualification_path_carrier(type_index, root.carrier, prefix)
                        .and_then(|carrier| type_index.find(carrier))
                        .is_some_and(|row| {
                            !matches!(row.shape, StructuralTypeShape::Reference { .. })
                        })
                {
                    path.pop();
                }
                let query = descriptors::descriptor_contents_query(
                    types,
                    actual.place,
                    root.carrier,
                    &path,
                    None,
                )?;
                let (graph, analysis) = descriptor_analysis.get_or_insert_with(|| {
                    let graph = graph();
                    (
                        graph,
                        DescriptorAnalysis::with_borrowed_storage_slots(types, graph),
                    )
                });
                let targets = analysis.payload_targets(identity, position, &query)?;
                descriptors::payload_memberships(types, domains, targets, |root| {
                    descriptors::payload_contract_at(
                        descriptors::PayloadSchema { types, domains },
                        graph,
                        analysis,
                        identity,
                        descriptors::PayloadCutQuery {
                            position,
                            root,
                            cut: descriptors::PayloadMembershipCut::NormalCompletion,
                        },
                        &replay_source,
                    )
                    .ok()
                })?
                .presented(types, domains, referent)
            })();
            let Some(mut selected) = selected else {
                complete = false;
                break;
            };
            if let Some(common) = &mut common {
                intersect_sorted_in_place(&mut common.qualifications, &mut selected.qualifications);
                intersect_sorted_in_place(
                    &mut common.projected_qualifications,
                    &mut selected.projected_qualifications,
                );
            } else {
                if !selected
                    .qualifications
                    .is_sorted_by(|left, right| left < right)
                {
                    selected.qualifications.sort_unstable();
                    selected.qualifications.dedup();
                }
                if !selected
                    .projected_qualifications
                    .is_sorted_by(|left, right| left < right)
                {
                    selected.projected_qualifications.sort_unstable();
                    selected.projected_qualifications.dedup();
                }
                common = Some(selected);
            }
        }
        if complete && let Some(common) = common {
            let mut destination = Vec::with_capacity(mapping.path.len() + 1);
            destination.extend_from_slice(&mapping.path);
            destination.push(StructuralPathSegment::Referent);
            StructuralPathQualification::append_under(
                &common.qualifications,
                &common.projected_qualifications,
                &destination,
                &mut retained,
            );
        }
    }
    if !retained.is_sorted_by(|left, right| left < right) {
        retained.sort_unstable();
        retained.dedup();
    }
    Ok(retained)
}

fn intersect_sorted_in_place<T: Ord>(common: &mut Vec<T>, selected: &mut Vec<T>) {
    if common.is_empty() {
        return;
    }
    if selected.is_empty() {
        common.clear();
        return;
    }
    if !selected.is_sorted_by(|left, right| left < right) {
        selected.sort_unstable();
        selected.dedup();
    }
    let mut selected_cursor = 0usize;
    let mut write_cursor = 0usize;
    for read_cursor in 0..common.len() {
        while selected_cursor < selected.len() && selected[selected_cursor] < common[read_cursor] {
            selected_cursor += 1;
        }
        if selected_cursor < selected.len() && selected[selected_cursor] == common[read_cursor] {
            if write_cursor != read_cursor {
                common.swap(write_cursor, read_cursor);
            }
            write_cursor += 1;
            selected_cursor += 1;
        }
    }
    common.truncate(write_cursor);
}

#[cfg(test)]
mod tests;
