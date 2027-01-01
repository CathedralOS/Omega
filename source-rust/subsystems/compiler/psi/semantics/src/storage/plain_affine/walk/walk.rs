// Drives the plain-affine ownership walk for one `TerminalMachine`.
//
// Setup validates type permissions, gathers every place's custody contract,
// qualification protection, and carried-permission constraints, checks all
// successor edge transfers, and precomputes per-type disposition flags. When
// no root needs tracking and no destructive field move exists (and no claim
// mode is active), we return early with only `copyable_owned_roots`.
//
// Otherwise we build reference-backing liveness (when references, placed
// transfers, or component cleanup need it), compute forward must-execute
// completion effects for any assembly-disposed linear parameters, and run the
// CFG walk in two phases:
//   1. Non-straight-line CFGs iterate a worklist (`FrontierPass::FindJoins`)
//      that intersects incoming `State`s at each block via `State::meet` until
//      frontiers converge; straight-line chains skip this phase and stream
//      frontiers forward in one pass.
//   2. A final settled pass (`CheckJoins` or `CheckStraightLine`) walks each
//      reachable block to emit or verify edge cleanup rosters, store
//      dispositions, reference ends, borrowed-header ends, diagnostics, and
//      claim rows, while marking unreachable blocks in `claim_flow`.

// Scope boundary: this file owns machine-level setup, successor-transfer
// validation, must-execute effect analysis, and the fixpoint driver. Per-block
// transitions, fences, and residence tracking live in `flow.rs`; per-operation
// updates and disposal/equalization live in `operations.rs`; path/backing
// resolution lives in `access.rs`; backward liveness lives in `liveness.rs`;
// proof-only erased observations live in `erased.rs`.

use super::analysis_flow::BlockWalkInput;
use super::*;

/// Result of one ownership walk, plus whether a walk without claims stopped early.
pub(super) struct Walked {
    pub(super) plan: Plan,
    /// True when the machine has no body, or tracks no root and moves no field: a walk
    /// without claims returns only copyable owned roots, whereas a walk with claims
    /// still traverses every block for claim rows.
    pub(super) stops_without_claims: bool,
}

/// Looks up the per-domain whole-referent restoration flags (content projection,
/// access policy rules, or incomplete closure) across `domain_id` and its
/// transitive `required_domain_closure`.
fn domain_restoration_flags(
    module: Option<&terminal_psi::TerminalModule>,
    cached: Option<&[u8]>,
    domain_id: semantic_vocabulary::StructuralDomainId,
) -> u8 {
    if let Some(table) = cached
        && !table.is_empty()
    {
        return usize::try_from(domain_id.get() - 1)
            .ok()
            .and_then(|slot| table.get(slot))
            .copied()
            .unwrap_or(DOMAIN_RESTORATION_INCOMPLETE_CLOSURE);
    }
    let Some(module) = module else {
        return DOMAIN_RESTORATION_INCOMPLETE_CLOSURE;
    };
    let Some(row) = module.structural_domain(domain_id) else {
        return DOMAIN_RESTORATION_INCOMPLETE_CLOSURE;
    };
    let direct_flags = |entry: &terminal_psi::StructuralDomainDeclaration| -> u8 {
        let mut mask = 0u8;
        if entry.content_projection.is_some() {
            mask |= DOMAIN_RESTORATION_CONTENT_PROJECTION;
        }
        if entry
            .access_policy
            .as_ref()
            .is_some_and(|plan| plan.has_operation_rules())
        {
            mask |= DOMAIN_RESTORATION_ACCESS_POLICY;
        }
        mask
    };
    let mut mask = direct_flags(row);
    if !row.has_no_required_memberships() {
        match row.required_domain_closure(&module.types.structural_domains) {
            Some(required) => {
                for member in required {
                    mask |= direct_flags(member);
                }
            }
            None => {
                mask |= DOMAIN_RESTORATION_INCOMPLETE_CLOSURE;
            }
        }
    }
    mask
}

#[cfg(test)]
pub(super) fn walk(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
    bound_output: bool,
    walks: Option<&MachineAffine<'_>>,
    reference_candidates: Option<&crate::reference_ends::Candidates>,
    claim_mode: Option<claims::Mode>,
) -> Result<Walked, Error> {
    walk_with_publication(
        machine,
        types,
        bound_output,
        walks,
        reference_candidates,
        claim_mode,
        false,
    )
}

pub(super) fn walk_with_publication(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
    bound_output: bool,
    walks: Option<&MachineAffine<'_>>,
    reference_candidates: Option<&crate::reference_ends::Candidates>,
    claim_mode: Option<claims::Mode>,
    warm_write_frame: bool,
) -> Result<Walked, Error> {
    let body = walks.map_or(BodyView::Blocks(&machine.blocks), |walks| walks.body);
    let module_bodies = walks.map_or(ModuleBodies::Blocks, |walks| walks.module_bodies);
    walk_with_publication_body(
        machine,
        body,
        module_bodies,
        types,
        bound_output,
        walks,
        reference_candidates,
        claim_mode,
        warm_write_frame,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn walk_with_publication_body(
    machine: &TerminalMachine,
    body: BodyView<'_>,
    module_bodies: ModuleBodies<'_>,
    types: &[StructuralTypeDeclaration],
    bound_output: bool,
    walks: Option<&MachineAffine<'_>>,
    reference_candidates: Option<&crate::reference_ends::Candidates>,
    claim_mode: Option<claims::Mode>,
    warm_write_frame: bool,
) -> Result<Walked, Error> {
    use semantic_vocabulary::StructuralPlaceKind;
    let module = walks.map(|walks| walks.module);
    // Early exits can also reuse a closure prepared by a previous walk.
    let finish =
        |walked: Walked,
         references: Option<&mut crate::descriptor_results::DescriptorAnalysis<'_>>| {
            if warm_write_frame && let Some(walks) = walks {
                let plan = &walked.plan;
                let has_invoking_cleanup = plan.cleanup.iter().any(|(_, actions)| {
                    actions
                        .iter()
                        .any(|action| matches!(action, TerminalAffineCleanupAction::InvokeOwned(_)))
                });
                if let Some(summary) = walks.tile_summary()
                    && !summary.has_boundary()
                    && !summary.has_dynamic_call()
                    && plan.unavailable.is_empty()
                    && !has_invoking_cleanup
                    && plan.borrowed_header_ends.is_empty()
                    && let Some(Ok(rows)) = walks.graph.get()
                    && let Some(analyses) = walks.analyses
                    && rows.view().machine_ids().all(|id| {
                        analyses
                            .machine_slots()
                            .slot(id)
                            .and_then(|slot| analyses.tile_summary(slot))
                            .is_some_and(|row| {
                                !row.has_boundary()
                                    && !row.has_dynamic_call()
                                    && !row.unresolved_call
                            })
                    })
                {
                    // Only successfully published summaries can be reused. Failed
                    // queries remain for write-frame publication to diagnose.
                    let _ = match references {
                        Some(references) => references.precise_write_frame(machine.id),
                        None => walks
                            .references(rows.view())
                            .precise_write_frame(machine.id),
                    };
                }
            }
            Ok(walked)
        };
    if body.is_empty() && claim_mode.is_none() {
        return finish(
            Walked {
                plan: Plan::default(),
                stops_without_claims: true,
            },
            None,
        );
    }
    let built_index;
    let type_index = match walks {
        Some(walks) => walks.type_index(),
        None => {
            built_index = crate::descriptor_lifetimes::StructuralTypeIndex::new(types);
            &built_index
        }
    };
    // Each stable accessor's kind and the declared type of its schema field.
    let stable_field = |kind: &terminal_psi::OperationKind| {
        module
            .and_then(|module| placed::stable_accessor(module, kind))
            .map(|accessor| {
                (
                    accessor.kind,
                    crate::runtime_structural_path_tip(
                        type_index,
                        accessor.schema,
                        &[StructuralPathSegment::Field(accessor.field)],
                    )
                    .map(|field| field.id),
                )
            })
    };
    use terminal_psi::TerminalMachineResult;
    // Requirements have no body to walk, but still need their signature claim rows checked.
    if body.is_empty() {
        let claims = claim_mode
            .map(|mode| {
                let shared_catalogue = match walks {
                    Some(walks) => walks.claim_catalogue()?,
                    None => None,
                };
                let (flow, _) = claims::Flow::new_indexed_with_shared_body(
                    machine,
                    body,
                    type_index,
                    shared_catalogue,
                    mode,
                    stable_field,
                )?;
                flow.finish(machine)
            })
            .transpose()?;
        return finish(
            Walked {
                plan: Plan {
                    claims,
                    ..Plan::default()
                },
                stops_without_claims: true,
            },
            None,
        );
    }
    match walks {
        Some(walks) => walks.type_permissions()?,
        None => validate_type_permissions(types)?,
    }
    let mut arena_lease = crate::machine_arena::MachineSemanticArena::acquire(&PLAIN_AFFINE_POOL);
    let arena: &mut PlainAffineArena = &mut arena_lease;
    let place_count = machine.structural_places.len();
    arena.contracts.clear();
    arena.contracts.resize(place_count, None);
    // Record each place's whole-referent restoration qualification and custody contract.
    arena.whole_restoration.clear();
    arena
        .whole_restoration
        .resize(place_count, WholeRestorationContract::PLAIN);
    arena.qualified.clear();
    arena.qualified.resize(place_count, Decomposition::Plain);
    arena.carried.clear();
    arena.descriptor_releases.clear_and_resize(place_count);
    arena.explicit_retirements.clear_and_resize(place_count);
    arena.local_homes.clear_and_resize(place_count);
    let PlainAffineArena {
        contracts,
        whole_restoration,
        qualified,
        carried,
        descriptor_releases,
        explicit_retirements,
        local_homes,
        roots,
        ..
    } = &mut *arena;
    let mut protect = |place: PlaceId, path: Option<Vec<Segment>>| -> Result<(), Error> {
        qualified
            .get_mut(index(place.get())?)
            .ok_or(Error::malformed(
                "decomposition contract is outside the machine",
            ))?
            .protect(path);
        Ok(())
    };
    fn whole_restoration_slot(
        slots: &mut [WholeRestorationContract],
        place: PlaceId,
    ) -> Result<&mut WholeRestorationContract, Error> {
        slots.get_mut(index(place.get())?).ok_or(Error::malformed(
            "whole-origin contract is outside the machine",
        ))
    }
    let mut insert_contract = |place: PlaceId,
                               structural_type,
                               multiplicity,
                               access,
                               required_result|
     -> Result<(), Error> {
        let slot = contracts
            .get_mut(index(place.get())?)
            .ok_or(Error::malformed(
                "custody declaration is outside the machine",
            ))?;
        if slot
            .replace((structural_type, multiplicity, access, required_result))
            .is_some()
        {
            return Err(Error::malformed("a place has two custody declarations"));
        }
        Ok(())
    };
    let whole_restoration_domains = walks.and_then(MachineAffine::domain_whole_restoration_flags);
    // Block parameters can keep a producer's stricter multiplicity (e.g. an affine shared
    // reference while it owns its loan); every arrival must pass it whole
    // (`validate_carried_permissions`).
    let block_count = body.block_count();
    for parameter in machine
        .structural_parameters
        .iter()
        .chain((0..block_count).flat_map(|slot| body.block_structural_parameters(slot).iter()))
    {
        if parameter.access == StructuralAccess::Owned {
            let entry = whole_restoration_slot(whole_restoration, parameter.place)?;
            if !parameter.qualifications.is_empty() {
                entry.mark(WholeRestorationContract::HAS_WHOLE_QUALIFICATIONS);
                for &domain_id in &parameter.qualifications {
                    entry.record_domain_flags(domain_restoration_flags(
                        module,
                        whole_restoration_domains,
                        domain_id,
                    ));
                }
            }
            if !parameter.projected_qualifications.is_empty() {
                entry.mark(WholeRestorationContract::HAS_PROJECTED_QUALIFICATIONS);
                for row in &parameter.projected_qualifications {
                    entry.record_domain_flags(domain_restoration_flags(
                        module,
                        whole_restoration_domains,
                        row.domain,
                    ));
                }
            }
            if !parameter.additional_input_qualifications.is_empty() {
                entry.mark(WholeRestorationContract::HAS_ADDITIONAL_QUALIFICATIONS);
                for row in &parameter.additional_input_qualifications {
                    entry.record_domain_flags(domain_restoration_flags(
                        module,
                        whole_restoration_domains,
                        row.domain,
                    ));
                }
            }
        }
        if parameter.access != StructuralAccess::Owned
            || !parameter.qualifications.is_empty()
            || !parameter.additional_input_qualifications.is_empty()
        {
            protect(parameter.place, None)?;
        } else {
            for row in &parameter.projected_qualifications {
                if let Some(path) =
                    owned_qualification_region(type_index, parameter.structural_type, &row.path)
                {
                    protect(parameter.place, path)?;
                }
            }
        }
        let required = index(parameter.place.get())
            .ok()
            .and_then(|slot| machine.structural_places.get(slot))
            .filter(|place| place.id == parameter.place)
            .or_else(|| {
                machine
                    .structural_places
                    .binary_search_by_key(&parameter.place, |place| place.id)
                    .ok()
                    .map(|position| &machine.structural_places[position])
            })
            .zip(
                types
                    .get(index(parameter.structural_type.get())?)
                    .filter(|declaration| declaration.id == parameter.structural_type),
            )
            .and_then(|(place, declaration)| {
                required_parameter_multiplicity(
                    place.kind,
                    parameter.access,
                    parameter.multiplicity,
                    declaration,
                )
            });
        if required.is_some() {
            carried.push(parameter.place);
        }
        insert_contract(
            parameter.place,
            parameter.structural_type,
            parameter.multiplicity,
            parameter.access,
            required,
        )?;
    }
    // Include copyable storage in the region walk when explicitly released,
    // and track explicit retirements per edge since a copyable home may exist on only one branch.
    let mut has_eliminate_empty = false;
    for block_slot in 0..block_count {
        if let Some((_, term_row)) = body.slab_term_row(block_slot) {
            let Some(zero_cleanup) = body_view::term_row_has_zero_cleanup(term_row) else {
                return Err(Error::malformed("corrupt wave slab terminator tag"));
            };
            let is_elim = term_row.term_tag()
                == Some(terminal_psi::machines::body_slab::TermTag::EliminateEmpty);
            has_eliminate_empty |= is_elim;
            if zero_cleanup {
                continue;
            }
        }
        let term = body.term_ref_at(block_slot)?;
        has_eliminate_empty |= matches!(*term, terminal_psi::Terminator::EliminateEmpty { .. });
        for (edge, actions) in term.cleanup_rosters() {
            for action in actions {
                if let terminal_psi::TerminalAffineCleanupAction::RetireHome(place) = action {
                    let slot = index(place.get())?;
                    if slot >= place_count {
                        return Err(Error::malformed("retired place is outside the machine")
                            .at(Site::Edge(edge)));
                    }
                    explicit_retirements.mark(slot as u32);
                }
            }
        }
    }
    if let Some(candidates) = reference_candidates {
        for candidate in candidates.values().flatten() {
            if let Ok(slot) = index(candidate.argument.place.get())
                && slot < place_count
            {
                descriptor_releases.mark(slot as u32);
            }
        }
    }
    let mut has_borrowed_windows = false;
    let mut has_partial_construction = false;
    let mut placed_transfers = false;
    let mut has_referent_field_move = false;
    let mut decomposes = false;
    for block_slot in 0..block_count {
        for op_index in 0..body.block_op_count(block_slot) {
            if let Some((_, row)) = body.slab_op_row(block_slot, op_index) {
                let Some(tag) = row.op_tag() else {
                    return Err(Error::malformed("corrupt wave slab operation tag"));
                };
                if row.result_kind != 2
                    && !body_view::op_tag_needs_prescan_without_structural_result(tag)
                {
                    continue;
                }
            }
            let operation = body.op_ref_at(block_slot, op_index)?;
            if !placed_transfers
                && let Some(module) = module
                && placed::needs_custody(module, &operation)
            {
                placed_transfers = true;
            }
            if let terminal_psi::OperationKind::ReleaseReference { source, .. } = operation.kind
                && let Ok(slot) = index(source.get())
                && slot < place_count
            {
                descriptor_releases.mark(slot as u32);
            }
            if !has_partial_construction
                && let terminal_psi::OperationKind::EstablishRecord { fields }
                | terminal_psi::OperationKind::EstablishStructuralCase { fields, .. } =
                    &operation.kind
            {
                has_partial_construction = fields
                    .iter()
                    .any(|field| field.value == terminal_psi::RecordFieldValue::Uninitialized);
            }
            if let terminal_psi::OperationKind::MoveStructuralField { path, .. } = &operation.kind {
                has_borrowed_windows = true;
                if !has_referent_field_move && path.contains(&StructuralPathSegment::Referent) {
                    has_referent_field_move = true;
                }
            }
            decomposes |= matches!(
                operation.kind,
                terminal_psi::OperationKind::DecomposeStructuralValue { .. }
            );
            if let Some(result) = operation.result.as_structural() {
                if matches!(
                    operation.kind,
                    terminal_psi::OperationKind::EstablishStructuralLocal {}
                ) && let Ok(slot) = index(result.place.get())
                    && slot < place_count
                {
                    local_homes.mark(slot as u32);
                }
                if !result.qualifications.is_empty()
                    || !result.additional_input_qualifications.is_empty()
                    || !result.qualification_establishments.is_empty()
                {
                    protect(result.place, None)?;
                } else {
                    for row in &result.projected_qualifications {
                        if let Some(path) = owned_qualification_region(
                            type_index,
                            result.structural_type,
                            &row.path,
                        ) {
                            protect(result.place, path)?;
                        }
                    }
                }
                {
                    let entry = whole_restoration_slot(whole_restoration, result.place)?;
                    if !result.qualifications.is_empty() {
                        entry.mark(WholeRestorationContract::HAS_WHOLE_QUALIFICATIONS);
                        for &domain_id in &result.qualifications {
                            entry.record_domain_flags(domain_restoration_flags(
                                module,
                                whole_restoration_domains,
                                domain_id,
                            ));
                        }
                    }
                    if !result.projected_qualifications.is_empty() {
                        entry.mark(WholeRestorationContract::HAS_PROJECTED_QUALIFICATIONS);
                        for row in &result.projected_qualifications {
                            entry.record_domain_flags(domain_restoration_flags(
                                module,
                                whole_restoration_domains,
                                row.domain,
                            ));
                        }
                    }
                    if !result.additional_input_qualifications.is_empty() {
                        entry.mark(WholeRestorationContract::HAS_ADDITIONAL_QUALIFICATIONS);
                        for row in &result.additional_input_qualifications {
                            entry.record_domain_flags(domain_restoration_flags(
                                module,
                                whole_restoration_domains,
                                row.domain,
                            ));
                        }
                    }
                    if !result.qualification_establishments.is_empty() {
                        entry.mark(WholeRestorationContract::HAS_ESTABLISHED_QUALIFICATIONS);
                        for establishment in &result.qualification_establishments {
                            entry.record_domain_flags(domain_restoration_flags(
                                module,
                                whole_restoration_domains,
                                establishment.domain,
                            ));
                        }
                    }
                }
                let required_result = required_result_multiplicity(&operation);
                if required_result.is_some() {
                    // Operation-owned permissions require an exact reference producer and
                    // declaration, never an arbitrary affine mark on copyable storage.
                    let place = machine.structural_places.get(index(result.place.get())?);
                    let declaration = types.get(index(result.structural_type.get())?);
                    if !place.is_some_and(|place| matches!(place.kind,
                        StructuralPlaceKind::OperationResult { producer, structural_type }
                            if producer == operation.id && structural_type == result.structural_type))
                        || !declaration.is_some_and(|declaration| match &operation.kind {
                            terminal_psi::OperationKind::BorrowAt { element_count: Some(_), .. } => {
                                match declaration.shape.native_slice_access() {
                                    Some(StructuralAccess::SharedBorrow) => true,
                                    Some(StructuralAccess::MutableBorrow) => !declaration.is_copyable(),
                                    _ => false,
                                }
                            }
                            terminal_psi::OperationKind::UpgradeMutability { source } => {
                                body_view::mutability_upgrade_source_body(
                                    body,
                                    machine,
                                    types,
                                    source,
                                    &declaration.shape,
                                )
                                .is_some()
                                    && !declaration.is_copyable()
                            }
                            _ => matches!(declaration.shape,
                            terminal_psi::StructuralTypeShape::Reference { access, .. }
                                if access != StructuralAccess::Owned
                                        && (!declaration.is_copyable() || access == StructuralAccess::SharedBorrow)),
                        })
                    {
                        return Err(Error::malformed(
                            "permission result has no exact reference producer declaration",
                        ));
                    }
                }
                insert_contract(
                    result.place,
                    result.structural_type,
                    result.multiplicity,
                    StructuralAccess::Owned,
                    required_result,
                )?;
            }
            if let terminal_psi::OperationKind::EstablishByteSequenceLiteral {
                destination,
                qualifications,
                ..
            } = &operation.kind
            {
                let entry = whole_restoration_slot(whole_restoration, *destination)?;
                entry.mark(WholeRestorationContract::IS_BYTE_LITERAL);
                if !qualifications.is_empty() {
                    entry.mark(WholeRestorationContract::HAS_WHOLE_QUALIFICATIONS);
                    for &domain_id in qualifications {
                        entry.record_domain_flags(domain_restoration_flags(
                            module,
                            whole_restoration_domains,
                            domain_id,
                        ));
                    }
                    protect(*destination, None)?;
                }
            }
        }
    }
    for claim in &machine.content_entry_claims {
        whole_restoration_slot(whole_restoration, claim.input.root)?
            .mark(WholeRestorationContract::HAS_CONTENT_PROJECTION);
        let path = walks.and_then(|walks| {
            let ty = body
                .structural_parameter(machine, claim.input.root)?
                .structural_type;
            let authored = crate::content_transformations::structural_path(
                types.iter(),
                &walks.module.identities,
                ty,
                &claim.input.segments,
            )?;
            crate::canonical_inline_region(type_index, ty, &authored)
        });
        protect(claim.input.root, path)?;
    }
    if let TerminalMachineResult::Structural(result) = &machine.result {
        insert_contract(
            result.place,
            result.structural_type,
            result.multiplicity,
            StructuralAccess::Owned,
            None,
        )?;
    }
    if carried.len() > 1 && !carried.is_sorted() {
        carried.sort_unstable();
    }
    permissions::validate_carried_permissions_body(body, carried, |place| {
        contracts
            .get(index(place.get()).ok()?)
            .copied()
            .flatten()
            .map(|(ty, multiplicity, access, _)| (ty, multiplicity, access))
    })
    .map_err(Error::malformed)?;
    // Track copyable storage for empty-domain reads, partial init, and placed transfers
    // without turning copies into affine moves.
    let observe_copyable = has_partial_construction || placed_transfers || has_eliminate_empty;
    roots.clear();
    if roots.capacity() < place_count {
        roots.reserve(place_count - roots.len());
    }
    let mut copyable_owned_roots = IdSet::new();
    for place in &machine.structural_places {
        let slot = roots.len();
        if index(place.id.get())? != slot {
            return Err(Error::malformed("places are not in dense identity order"));
        }
        let mut exclusive = false;
        let (ty, owned, parameter) = match place.kind {
            StructuralPlaceKind::Parameter { .. } => {
                let (ty, _, access, _) =
                    contracts[slot].ok_or(Error::malformed("parameter place has no signature"))?;
                exclusive = access == StructuralAccess::MutableBorrow;
                (ty, access == StructuralAccess::Owned, true)
            }
            StructuralPlaceKind::OperationResult {
                structural_type, ..
            }
            | StructuralPlaceKind::TrivialAffineLocal {
                structural_type, ..
            }
            | StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            } => (structural_type, true, false),
            StructuralPlaceKind::Result => {
                let TerminalMachineResult::Structural(result) = &machine.result else {
                    return Err(Error::malformed("result place has no structural signature"));
                };
                (result.structural_type, false, false)
            }
            StructuralPlaceKind::BlockParameter { block, position } => {
                let parameter = body
                    .block_at_identity(block)
                    .and_then(|slot| {
                        usize::try_from(position).ok().and_then(|position| {
                            body.block_structural_parameters(slot).get(position)
                        })
                    })
                    .filter(|parameter| parameter.place == place.id)
                    .ok_or(Error::malformed(
                        "block parameter place has no exact destination header",
                    ))?;
                // Block parameters rename incoming storage without changing ownership.
                exclusive = parameter.access == StructuralAccess::MutableBorrow;
                (
                    parameter.structural_type,
                    parameter.access == StructuralAccess::Owned,
                    false,
                )
            }
            StructuralPlaceKind::ProviderAttachment { .. } => {
                return Err(Error::unsupported("affine provider storage"));
            }
        };
        let declaration = types
            .get(index(ty.get())?)
            .filter(|declaration| declaration.id == ty)
            .ok_or(Error::malformed(
                "structural type is outside its identity table",
            ))?;
        if matches!(place.kind, StructuralPlaceKind::ByteSequenceLiteral { .. })
            && (!declaration.shape.is_shared_readable_byte_view()
                || !declaration.is_copyable()
                || declaration.owns_linear_claim)
        {
            return Err(Error::malformed(
                "literal backing requires a claim-free shared byte declaration",
            ));
        }
        if matches!(place.kind, StructuralPlaceKind::OperationResult { .. })
            && contracts[slot].is_none()
        {
            return Err(Error::malformed(
                "operation-result place has no producing operation",
            ));
        }
        let required_result = contracts[slot].and_then(|(_, _, _, required)| required);
        if let Some((declared_type, multiplicity, access, required)) = contracts[slot] {
            let expected = required.unwrap_or_else(|| declared_multiplicity(declaration, access));
            if declared_type != ty || multiplicity != expected {
                return Err(Error::malformed(
                    "place custody disagrees with its exact type declaration",
                ));
            }
        }
        if contracts[slot].is_none() {
            let access = StructuralAccess::Owned;
            contracts[slot] = Some((ty, declared_multiplicity(declaration, access), access, None));
        }
        // Fresh permission roots still require disposal even when the type allows later copies.
        let tracked = !declaration.is_copyable()
            || declaration.nominal_cleanup.is_some()
            || type_index.contains_reference(ty)
            || required_result.is_some_and(|multiplicity| {
                multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
            });

        if owned
            && !tracked
            && declaration.is_copyable()
            && declaration.no_code_affine_cleanup
            && declaration.descriptor_cleanup
        {
            copyable_owned_roots.insert(place.id);
        }
        let (_, multiplicity, _, _) =
            contracts[slot].ok_or(Error::malformed("tracked storage has no custody contract"))?;
        // Releasing a shared descriptor still vacates its own storage region.
        let descriptor_region = owned && descriptor_releases.is_marked(slot as u32);
        let retirement_region =
            copyable_owned_roots.contains(place.id) && explicit_retirements.is_marked(slot as u32);
        // A borrowed descriptor block parameter (such as a copyable view
        // forwarded across nested state blocks) carries a live loan even when
        // it owns no affine cleanup, so track its region to certify edge ends.
        let borrowed_descriptor_header = !owned
            && matches!(place.kind, StructuralPlaceKind::BlockParameter { .. })
            && declaration.shape.is_borrowed_descriptor();
        let whole_restoration_home = owned && has_referent_field_move;
        let needs_region = tracked
            || observe_copyable
            || descriptor_region
            || retirement_region
            || borrowed_descriptor_header
            || whole_restoration_home;
        roots.push(needs_region.then_some(Root {
            lexical_cleanup: local_homes.is_marked(slot as u32),
            structural_type: ty,
            owned,
            affine: tracked,
            multiplicity,
            whole_restoration: if owned {
                whole_restoration[slot]
            } else {
                WholeRestorationContract::PLAIN
            },
            decomposition: if owned {
                std::mem::take(&mut qualified[slot])
            } else {
                Decomposition::QualifiedRoot
            },
            parameter,
            exclusive,
            last_unavailable: None,
        }));
    }
    // Precompute cleanup flags for affine types sparsely before walking blocks,
    // borrowing the module's shared disposition cache whenever all roots are acyclic.
    let dispositions = if let Some(shared) = walks.and_then(MachineAffine::shared_dispositions) {
        let mut all_acyclic = true;
        for root in roots.iter().flatten().filter(|root| root.affine) {
            if !shared.ensure_acyclic(types, module, root.structural_type)? {
                all_acyclic = false;
                break;
            }
        }
        if all_acyclic {
            for root in roots.iter_mut().flatten().filter(|root| root.affine) {
                root.lexical_cleanup &=
                    shared.contains_nominal_cleanup(index(root.structural_type.get())?);
            }
            permissions::DispositionTable::Shared(shared)
        } else {
            let mut local = permissions::DispositionTable::default();
            for root in roots.iter_mut().flatten().filter(|root| root.affine) {
                prepare_disposition_sparse(types, module, root.structural_type, &mut local)?;
                root.lexical_cleanup &=
                    local.contains_nominal_cleanup(index(root.structural_type.get())?);
            }
            local
        }
    } else {
        let mut local = permissions::DispositionTable::default();
        for root in roots.iter_mut().flatten().filter(|root| root.affine) {
            prepare_disposition_sparse(types, module, root.structural_type, &mut local)?;
            root.lexical_cleanup &=
                local.contains_nominal_cleanup(index(root.structural_type.get())?);
        }
        local
    };
    // Validate every successor edge's access and types before the copyable-storage fast path.
    for block_slot in 0..block_count {
        if let Some((_, term_row)) = body.slab_term_row(block_slot) {
            let Some(tag) = term_row.term_tag() else {
                return Err(Error::malformed("corrupt wave slab terminator tag"));
            };
            if !matches!(
                tag,
                terminal_psi::machines::body_slab::TermTag::Jump
                    | terminal_psi::machines::body_slab::TermTag::Conditional
                    | terminal_psi::machines::body_slab::TermTag::StructuralCase
            ) {
                continue;
            }
        }
        let term = body.term_ref_at(block_slot)?;
        for (edge, target, arguments) in term.successor_edge_transfers() {
            validate_successor_body(
                body,
                type_index,
                contracts,
                target,
                arguments,
                walks.map(|walk| {
                    (
                        crate::calls::NominalTailCalls {
                            module: walk.module,
                            caller: machine,
                            rows: walk.nominal_calls,
                        },
                        &*term,
                    )
                }),
            )
            .map_err(|error| error.at(Site::Edge(edge)))?;
        }
    }
    // Copyable types still enter the walk when destructive field moves exist.
    let stops_without_claims = roots.iter().all(Option::is_none) && !has_borrowed_windows;
    if stops_without_claims && claim_mode.is_none() {
        return finish(
            Walked {
                plan: Plan {
                    copyable_owned_roots,
                    ..Plan::default()
                },
                stops_without_claims,
            },
            None,
        );
    }
    let mut affine_roots = IdSet::new();
    let mut scheduled_roots = IdSet::new();
    for (slot, root) in roots.iter().enumerate() {
        let Some(root) = root else { continue };
        let place =
            PlaceId::new(slot as u64 + 1).ok_or(Error::malformed("place identity overflow"))?;
        if root.affine {
            affine_roots.insert(place);
        }
        if root.affine || copyable_owned_roots.contains(place) {
            scheduled_roots.insert(place);
        }
    }
    let (claim_flow, initial_claims) = match claim_mode {
        Some(mode) => {
            let shared_catalogue = match walks {
                Some(walks) => walks.claim_catalogue()?,
                None => None,
            };
            let (flow, state) = claims::Flow::new_indexed_with_shared_body(
                machine,
                body,
                type_index,
                shared_catalogue,
                mode,
                stable_field,
            )?;
            (Some(flow), state)
        }
        None => (None, claims::ClaimsState::default()),
    };
    let first = index(machine.entry.get())?;
    if first >= block_count {
        return Err(Error::malformed("entry block is outside the machine"));
    }
    // Copyable/scalar-only machines with zero logical claims skip liveness,
    // EnteringTable, and FindJoins completely in one reachable-block pass.
    let mut claim_flow = claim_flow;
    let has_activation_claim = || -> bool {
        for slot in 0..block_count {
            for op_index in 0..body.block_op_count(slot) {
                match body.slab_op_row(slot, op_index) {
                    Some((_, row)) => {
                        if matches!(
                            row.op_tag(),
                            Some(
                                terminal_psi::machines::body_slab::OpTag::EstablishActivationClaim
                                    | terminal_psi::machines::body_slab::OpTag::ReleaseActivationClaim
                            )
                        ) {
                            return true;
                        }
                    }
                    None => {
                        if body.op_ref_at(slot, op_index).is_ok_and(|operation| {
                            matches!(
                                operation.kind,
                                terminal_psi::OperationKind::EstablishActivationClaim { .. }
                                    | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                            )
                        }) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    };
    if stops_without_claims
        && initial_claims.is_default_empty()
        && claim_flow.as_ref().is_some_and(claims::Flow::is_claim_free)
        && !has_activation_claim()
        && !body.has_owned_cleanup()
    {
        let mut flow = claim_flow.take().expect("checked Some");
        arena.seen.clear();
        arena.seen.resize(block_count, 0);
        arena.dfs.clear();
        arena.dfs.push((first, false));
        arena.seen[first] = 1;
        while let Some((slot, _)) = arena.dfs.pop() {
            if body.block_id_at(slot).get() != slot as u64 + 1 {
                return Err(Error::malformed("block is not at its identity"));
            }
            let mut target_outcome = Ok(());
            body.visit_successor_targets_at(slot, |target| {
                if target_outcome.is_err() {
                    return;
                }
                match index(target.get()) {
                    Ok(target_slot) if target_slot < block_count => {
                        if arena.seen[target_slot] == 0 {
                            arena.seen[target_slot] = 1;
                            arena.dfs.push((target_slot, false));
                        }
                    }
                    Ok(_) => {
                        target_outcome =
                            Err(Error::malformed("successor block is outside the machine"));
                    }
                    Err(error) => target_outcome = Err(error),
                }
            })?;
            target_outcome?;
        }
        let mut empty_claims = initial_claims;
        let empty_roots: &[Option<Root>] = arena.roots.as_slice();
        for (slot, &seen) in arena.seen.iter().enumerate().take(block_count) {
            if seen == 0 {
                flow.unreachable_block_body(body, slot);
                continue;
            }
            for op_index in 0..body.block_op_count(slot) {
                let op_id = body.op_id_at(slot, op_index);
                let site = Site::Operation(op_id);
                if let Some((_, row)) = body.slab_op_row(slot, op_index) {
                    let Some(tag) = row.op_tag() else {
                        return Err(Error::malformed("corrupt wave slab operation tag").at(site));
                    };
                    if body_view::op_tag_is_plain_affine_scalar_noop(tag) && row.result_kind != 2 {
                        continue;
                    }
                }
                let operation = body.op_ref_at(slot, op_index)?;
                flow.operation_with_indices(
                    &mut empty_claims,
                    &operation,
                    type_index,
                    empty_roots,
                    None,
                    false,
                    true,
                    |_| None,
                    |_| None,
                )
                .map_err(|error| error.at(site))?;
            }
            let term = body.term_ref_at(slot)?;
            let site = Site::Edge(
                term.edges()
                    .next()
                    .ok_or(Error::malformed("terminator has no edge"))?,
            );
            flow.terminal(&mut empty_claims, &term, true)
                .map_err(|error| error.at(site))?;
            for (edge, actions) in term.cleanup_rosters() {
                flow.cleanup(&mut empty_claims, edge, actions, true)
                    .map_err(|error| error.at(Site::Edge(edge)))?;
            }
            for (edge, target, arguments) in term.successor_edge_transfers() {
                flow.select_case(&mut empty_claims, &term, edge)
                    .map_err(|error| error.at(Site::Edge(edge)))?;
                flow.successor_body(&mut empty_claims, body, target, arguments)
                    .map_err(|error| error.at(Site::Edge(edge)))?;
            }
        }
        let claims_plan = flow.finish(machine)?;
        return finish(
            Walked {
                plan: Plan {
                    copyable_owned_roots,
                    claims: Some(claims_plan),
                    ..Plan::default()
                },
                stops_without_claims,
            },
            None,
        );
    }

    let needs_backing = placed_transfers
        || has_referent_field_move
        || roots
            .iter()
            .flatten()
            .any(|root| type_index.contains_reference(root.structural_type));
    // Active sum cases govern payload cleanup without references; type-wide cleanup skips flow.
    let keeps_borrowed_storage = needs_backing
        || module.is_some()
            && roots
                .iter()
                .flatten()
                .any(|root| type_index.has_borrowed_storage(root.structural_type));
    let mut needs_storage_flow = keeps_borrowed_storage;
    if !needs_storage_flow && module.is_some() {
        for (root, place) in roots.iter().zip(&machine.structural_places) {
            let Some(root) = root.as_ref().filter(|root| root.owned && root.affine) else {
                continue;
            };
            let declaration = &types[index(root.structural_type.get())?];
            let needs_component_cleanup = declaration.nominal_cleanup.is_none()
                && (!declaration.no_code_affine_cleanup || !declaration.descriptor_cleanup);
            if (decomposes
                || needs_component_cleanup
                || dispositions.get(index(root.structural_type.get())?) != Some(true))
                && crate::descriptor_results::DescriptorSlotKind::References.tracks_returned_value(
                    types,
                    place.id,
                    root.structural_type,
                )
            {
                needs_storage_flow = true;
                break;
            }
        }
    }
    let (reference_graph, mut references) = if needs_storage_flow {
        let walks = walks.ok_or(Error::malformed(
            "conditional storage analysis requires its exact module",
        ))?;
        // Element references through slices track both slice backing and reference residence.
        let graph = match walks.graph() {
            Ok(graph) => graph,
            Err(crate::descriptor_results::DescriptorGraphError::MissingOrAmbiguousMachine(_)) => {
                return Err(Error::malformed(
                    "reference storage closure names an absent or duplicate machine",
                ));
            }
            Err(failure) => {
                return Err(Error::Unsupported {
                    detail: failure
                        .detail()
                        .unwrap_or("reference storage has no complete closure"),
                    site: (failure.machine() == machine.id)
                        .then(|| failure.position().and_then(|pos| body.operation_id_at(pos)))
                        .flatten()
                        .map(Site::Operation),
                });
            }
        };
        (graph, Some(walks.references(graph)))
    } else {
        (
            crate::module_analyses::DescriptorRowView::from(&[][..]),
            None,
        )
    };
    let graphed_machines: Vec<_> = {
        let mut machines: Vec<_> = reference_graph
            .machine_ids()
            .filter(|id| *id != machine.id)
            .collect();
        if !machines.is_sorted() {
            machines.sort_unstable();
        }
        machines
    };
    if keeps_borrowed_storage {
        let references = references.as_mut().ok_or(Error::malformed(
            "reference backing lost its storage analysis",
        ))?;
        let graph = reference_graph
            .find(machine.id)
            .ok_or(Error::malformed("reference storage lost its machine graph"))?;
        populate_reference_backing_uses(
            machine,
            body,
            graph,
            type_index,
            references,
            reference_candidates,
            &mut arena.backing_scratch,
            &mut arena.backing,
        )?;
    } else {
        arena.backing.clear();
    }
    populate_live_entries(
        machine,
        body,
        type_index,
        reference_candidates,
        &arena.backing,
        &mut arena.live,
        walks.and_then(MachineAffine::tile_summary),
    )?;
    let place_words = place_count.div_ceil(64);
    arena.borrowed_headers.clear();
    arena.borrowed_headers_bits.clear();
    arena.borrowed_headers_bits.resize(place_words, 0);
    for parameter in (0..block_count)
        .flat_map(|slot| body.block_structural_parameters(slot).iter())
        .filter(|parameter| parameter.access != StructuralAccess::Owned)
    {
        arena.borrowed_headers.push(parameter.place);
        let raw = index(parameter.place.get())?;
        if raw < place_count {
            arena.borrowed_headers_bits[raw >> 6] |= 1u64 << (raw & 63);
        }
    }
    let mut assembly_disposed_parameters = IdSet::new();
    let mut has_assembly_disposed = false;
    if let Some(module) = module
        && !module.proofs.assembly_linear_disposals.is_empty()
    {
        let mut check_disposal = |row: &terminal_psi::AssemblyLinearDisposal| -> Result<(), Error> {
            if !matches!(machine.result, TerminalMachineResult::Unit) {
                return Err(Error::malformed(
                    "assembly linear disposal requires a unit-returning machine",
                ));
            }
            let Some(param) = body.structural_parameter(machine, row.parameter) else {
                return Err(Error::malformed(
                    "assembly linear disposal names no declared machine parameter",
                ));
            };
            let Some(declaration) = types
                .get(index(param.structural_type.get())?)
                .filter(|decl| decl.id == param.structural_type)
            else {
                return Err(Error::malformed(
                    "assembly linear disposal parameter has no structural type",
                ));
            };
            if param.access != StructuralAccess::Owned
                || param.multiplicity != terminal_psi::StructuralMultiplicity::Linear
                || !matches!(declaration.shape, StructuralTypeShape::Opaque)
                || !declaration.owns_linear_claim
            {
                return Err(Error::malformed(
                    "assembly linear disposal requires an owned linear opaque parameter",
                ));
            }
            assembly_disposed_parameters.insert(row.parameter);
            has_assembly_disposed = true;
            Ok(())
        };
        if let Some(walks) = walks {
            let indexed = walks.assembly_disposals();
            let start = indexed.partition_point(|&(id, _)| id < machine.id);
            for &(_, row_index) in &indexed[start..] {
                let row = &module.proofs.assembly_linear_disposals[row_index];
                if row.machine != machine.id {
                    break;
                }
                check_disposal(row)?;
            }
        } else {
            for row in &module.proofs.assembly_linear_disposals {
                if row.machine == machine.id {
                    check_disposal(row)?;
                }
            }
        }
    }
    let must_effect_out = if !has_assembly_disposed {
        Vec::new()
    } else {
        compute_must_execute_completion_effect(body, first)?
    };
    arena.borrowed_roots.clear();
    arena.lent_window_roots.clear();
    arena.borrowed_roots_bits.clear();
    arena.borrowed_roots_bits.resize(place_words, 0);
    arena.lent_window_roots_bits.clear();
    arena.lent_window_roots_bits.resize(place_words, 0);
    for (raw, root) in arena.roots.iter().enumerate() {
        if let Some(root) = root
            && !root.owned
        {
            arena.borrowed_roots.push(raw);
            arena.borrowed_roots_bits[raw >> 6] |= 1u64 << (raw & 63);
            if root.parameter && (root.affine || placed_transfers) {
                arena.lent_window_roots.push(raw);
                arena.lent_window_roots_bits[raw >> 6] |= 1u64 << (raw & 63);
            }
        }
    }
    arena.work_state.clear();
    erased::sources_into(machine, body, &mut arena.work_state.erased_sources)?;
    arena.work_state.init_regions_from_roots(&arena.roots);
    for (slot, root) in arena.roots.iter().enumerate() {
        if root
            .as_ref()
            .is_some_and(|root| root.parameter && root.owned)
        {
            arena.work_state.active.push(
                PlaceId::new(slot as u64 + 1).ok_or(Error::malformed("place identity overflow"))?,
            );
        }
    }
    arena.work_state.claims = initial_claims;

    let mut analysis = Analysis {
        placed_transfers,
        resolving_formations: std::mem::take(&mut arena.resolving_formations),
        module,
        fences: walks.map(MachineAffine::fences),
        types,
        type_index,
        dispositions,
        regions: std::mem::take(&mut arena.regions),
        roots: std::mem::take(&mut arena.roots),
        borrowed_roots: std::mem::take(&mut arena.borrowed_roots),
        lent_window_roots: std::mem::take(&mut arena.lent_window_roots),
        borrowed_headers: std::mem::take(&mut arena.borrowed_headers),
        borrowed_roots_bits: std::mem::take(&mut arena.borrowed_roots_bits),
        lent_window_roots_bits: std::mem::take(&mut arena.lent_window_roots_bits),
        borrowed_headers_bits: std::mem::take(&mut arena.borrowed_headers_bits),
        plan: Plan {
            affine_roots,
            scheduled_roots,
            copyable_owned_roots,
            graphed_machines,
            ..Plan::default()
        },
        verify_stores: bound_output,
        references,
        body: Some(machine),
        body_view: body,
        module_bodies,
        residences: std::mem::take(&mut arena.residences),
        position: None,
        successor: None,
        reference_candidates,
        claim_flow,
        index_relations: None,
        assembly_disposed_parameters,
        must_effect_out,
        scratch_selectors: std::mem::take(&mut arena.scratch_selectors),
        edge_explicit_retirements: std::mem::replace(
            &mut arena.edge_explicit_retirements,
            ::arena::EpochMarks::new(0),
        ),
        assembly_disposed_scratch: std::mem::take(&mut arena.assembly_disposed_scratch),
    };
    let walk_result = (|| -> Result<(), Error> {
        if needs_backing {
            analysis.prepare_residences(
                module.ok_or(Error::malformed("a reference window has no module"))?,
            )?;
        }
        // Straight-line bodies have one arrival per block and forward frontiers in one pass.
        let straight_line = block_count > 0
            && body.block_id_at(0) == machine.entry
            && !body.has_any_block_structural_parameters()
            && (0..block_count).all(|block_index| {
                if body.block_id_at(block_index).get() != block_index as u64 + 1 {
                    return false;
                }
                let next_id =
                    (block_index + 1 < block_count).then(|| body.block_id_at(block_index + 1));
                match (next_id, body.slab_term_row(block_index)) {
                    (Some(next), Some((slab, term_row))) => {
                        if term_row.term_tag()
                            != Some(terminal_psi::machines::body_slab::TermTag::Jump)
                        {
                            return false;
                        }
                        let mut target_ok = false;
                        term_row.visit_successor_targets(slab, |target| {
                            target_ok = target == next;
                        });
                        target_ok
                    }
                    (None, Some((slab, term_row))) => {
                        if term_row.term_tag().is_none() {
                            return false;
                        }
                        let mut has_succ = false;
                        term_row.visit_successor_targets(slab, |_| has_succ = true);
                        !has_succ
                    }
                    (_, None) => {
                        let Ok(term) = body.term_ref_at(block_index) else {
                            return false;
                        };
                        match (&*term, next_id) {
                            (terminal_psi::Terminator::Jump { target, .. }, Some(next)) => {
                                *target == next
                            }
                            (_, None) => term.successor_edge_iter().next().is_none(),
                            _ => false,
                        }
                    }
                }
            });
        arena.arrivals.reset_states_for_machine();
        if straight_line {
            let mut has_state = true;
            for block_index in 0..block_count {
                if !has_state {
                    if let Some(flow) = &mut analysis.claim_flow {
                        flow.unreachable_block_body(body, block_index);
                    }
                    continue;
                }
                let block_id = body.block_id_at(block_index);
                analysis.walk_into(
                    machine,
                    block_id,
                    &mut arena.work_state,
                    BlockWalkInput {
                        live: &arena.live,
                        bound_output,
                        pass: FrontierPass::CheckStraightLine,
                    },
                    &mut arena.arrivals,
                )?;
                has_state = false;
                let next_block_id =
                    (block_index + 1 < block_count).then(|| body.block_id_at(block_index + 1));
                let mut action_iter = arena.arrivals.actions.drain(..);
                for (header_index, &header) in arena.arrivals.headers.iter().enumerate() {
                    if let Some(target) = header.target
                        && Some(target) == next_block_id
                    {
                        std::mem::swap(
                            &mut arena.work_state,
                            &mut arena.arrivals.states[header_index],
                        );
                        has_state = true;
                    }
                    let action_count = header.actions_len as usize;
                    if action_count > 0 {
                        let edge_actions: Vec<TerminalAffineCleanupAction> =
                            action_iter.by_ref().take(action_count).collect();
                        analysis.plan.cleanup.push((header.edge, edge_actions));
                    }
                    let ends_start = header.borrowed_ends_start as usize;
                    let ends_end = ends_start + header.borrowed_ends_len as usize;
                    analysis.plan.borrowed_header_ends.extend(
                        arena.arrivals.borrowed_header_ends[ends_start..ends_end]
                            .iter()
                            .map(|&place| (header.edge, place)),
                    );
                }
                drop(action_iter);
            }
            return Ok(());
        }

        // Compute each block's entry frontier by intersecting all arrivals (`ownership.md`):
        // values moved on one path are disposed on the other edge, and loops iterate to a
        // fixpoint because frontiers only shrink. Diagnostics wait until the final pass.
        arena.entering.reset_for(
            block_count,
            place_count,
            arena.work_state.erased_sources.len(),
        );
        arena
            .entering
            .store_from_sparse(first, &arena.work_state, &analysis.borrowed_roots);

        // Reverse postorder (RPO) worklist for `FindJoins` so diamond/branch joins
        // visit each block once in acyclic CFGs instead of re-walking unconverged
        // DFS joins multiple times.
        arena.rpo_rank.clear();
        arena.rpo_rank.resize(block_count, usize::MAX);
        arena.rpo_blocks.clear();
        arena.queued.clear();
        arena.queued.resize(block_count, 0);
        arena.seen.clear();
        arena.seen.resize(block_count, 0);
        arena.dfs.clear();
        arena.dfs.push((first, false));
        while let Some((slot, exiting)) = arena.dfs.pop() {
            if exiting {
                arena.rpo_blocks.push(slot);
                continue;
            }
            if arena.seen[slot] != 0 {
                continue;
            }
            arena.seen[slot] = 1;
            arena.dfs.push((slot, true));
            body.visit_successor_targets_at(slot, |target| {
                if let Ok(succ) = index(target.get())
                    && succ < block_count
                    && arena.seen[succ] == 0
                {
                    arena.dfs.push((succ, false));
                }
            })?;
        }
        arena.rpo_blocks.reverse();
        for (rank, &slot) in arena.rpo_blocks.iter().enumerate() {
            arena.rpo_rank[slot] = rank;
        }
        arena.queued[first] = 1;

        let mut pending_cursor = 0usize;
        let mut pending_count = 1usize;
        let mut unavailable_cleared_up_to = 0usize;
        while pending_count > 0 {
            while pending_cursor < arena.rpo_blocks.len()
                && arena.queued[arena.rpo_blocks[pending_cursor]] == 0
            {
                pending_cursor += 1;
            }
            let Some(&slot) = arena.rpo_blocks.get(pending_cursor) else {
                break;
            };
            arena.queued[slot] = 0;
            pending_count -= 1;
            let block_id = body.block_id_at(slot);
            if !arena.entering.is_present(slot) {
                return Err(Error::malformed("block has no incoming frontier"));
            }
            arena
                .entering
                .load_into_sparse(slot, &mut arena.work_state, &analysis.borrowed_roots);
            if analysis.plan.unavailable.len() > unavailable_cleared_up_to {
                for item in &analysis.plan.unavailable[unavailable_cleared_up_to..] {
                    if let Ok(raw) = index(item.place.get())
                        && let Some(Some(root)) = analysis.roots.get_mut(raw)
                    {
                        root.last_unavailable = None;
                    }
                }
                unavailable_cleared_up_to = analysis.plan.unavailable.len();
            }
            // Do not enforce `bound_output` (the supplied cleanup action bound)
            // during `FindJoins`: before all predecessors have met at a join, an
            // unconverged frontier can temporarily keep a place live that is
            // vacated in the converged join. `CheckJoins` enforces `bound_output`
            // once every join frontier has settled.
            analysis.walk_into(
                machine,
                block_id,
                &mut arena.work_state,
                BlockWalkInput {
                    live: &arena.live,
                    bound_output: false,
                    pass: FrontierPass::FindJoins,
                },
                &mut arena.arrivals,
            )?;
            for (header_index, &header) in arena.arrivals.headers.iter().enumerate() {
                let Some(target) = header.target else {
                    continue;
                };
                let destination = index(target.get())?;
                let changed = arena
                    .entering
                    .meet_with(
                        destination,
                        &arena.arrivals.states[header_index],
                        Some(&analysis.borrowed_roots),
                        &mut analysis.regions,
                        &mut arena.scratch_active,
                    )
                    .map_err(|error| error.at(Site::Edge(header.edge)))?;
                if changed
                    && arena.queued[destination] == 0
                    && arena.rpo_rank[destination] != usize::MAX
                {
                    arena.queued[destination] = 1;
                    pending_count += 1;
                    if arena.rpo_rank[destination] < pending_cursor {
                        pending_cursor = arena.rpo_rank[destination];
                    }
                }
            }
        }
        if analysis.plan.unavailable.len() > unavailable_cleared_up_to {
            for item in &analysis.plan.unavailable[unavailable_cleared_up_to..] {
                if let Ok(raw) = index(item.place.get())
                    && let Some(Some(root)) = analysis.roots.get_mut(raw)
                {
                    root.last_unavailable = None;
                }
            }
        }
        analysis.plan.unavailable.clear();
        analysis.plan.reference_ends.clear();
        for raw_slot in 0..block_count {
            let block_id = body.block_id_at(raw_slot);
            let block_slot = index(block_id.get())?;
            if !arena.entering.is_present(block_slot) {
                if let Some(flow) = &mut analysis.claim_flow {
                    flow.unreachable_block_body(body, raw_slot);
                }
                continue;
            }
            arena.entering.load_into_sparse(
                block_slot,
                &mut arena.work_state,
                &analysis.borrowed_roots,
            );
            analysis.walk_into(
                machine,
                block_id,
                &mut arena.work_state,
                BlockWalkInput {
                    live: &arena.live,
                    bound_output,
                    pass: FrontierPass::CheckJoins(&arena.entering),
                },
                &mut arena.arrivals,
            )?;
            let mut action_iter = arena.arrivals.actions.drain(..);
            for (header_index, &header) in arena.arrivals.headers.iter().enumerate() {
                let outgoing = &arena.arrivals.states[header_index];
                if let Some(target) = header.target
                    && !arena.entering.matches_work_state_sparse(
                        index(target.get())?,
                        outgoing,
                        Some(&analysis.borrowed_roots),
                        &analysis.regions,
                    )
                {
                    return Err(Error::malformed(
                        "an edge leaves a frontier its successor does not enter with",
                    )
                    .at(Site::Edge(header.edge)));
                }
                let action_count = header.actions_len as usize;
                if action_count > 0 {
                    let edge_actions: Vec<TerminalAffineCleanupAction> =
                        action_iter.by_ref().take(action_count).collect();
                    analysis.plan.cleanup.push((header.edge, edge_actions));
                }
                let ends_start = header.borrowed_ends_start as usize;
                let ends_end = ends_start + header.borrowed_ends_len as usize;
                analysis.plan.borrowed_header_ends.extend(
                    arena.arrivals.borrowed_header_ends[ends_start..ends_end]
                        .iter()
                        .map(|&place| (header.edge, place)),
                );
            }
            drop(action_iter);
        }
        Ok(())
    })();
    arena.regions = analysis.regions;
    arena.roots = analysis.roots;
    arena.borrowed_roots = analysis.borrowed_roots;
    arena.lent_window_roots = analysis.lent_window_roots;
    arena.borrowed_headers = analysis.borrowed_headers;
    arena.borrowed_roots_bits = analysis.borrowed_roots_bits;
    arena.lent_window_roots_bits = analysis.lent_window_roots_bits;
    arena.borrowed_headers_bits = analysis.borrowed_headers_bits;
    arena.residences = analysis.residences;
    arena.scratch_selectors = analysis.scratch_selectors;
    arena.resolving_formations = analysis.resolving_formations;
    arena.edge_explicit_retirements = analysis.edge_explicit_retirements;
    arena.assembly_disposed_scratch = analysis.assembly_disposed_scratch;
    walk_result?;
    // The settled walk has the original operation or edge for a storage
    // error. Publishing claims from that invalid frontier can turn a vacant
    // field into a spurious disagreement with the declared result catalogue.
    // Receivers still reconstruct and check all supplied claim rows.
    if claim_mode == Some(claims::Mode::Publish)
        && let Some(unavailable) = analysis.plan.unavailable.first()
    {
        return Err(Error::Unavailable(unavailable.clone()));
    }
    if !analysis.plan.cleanup.is_sorted_by_key(|(edge, _)| *edge) {
        analysis.plan.cleanup.sort_by_key(|(edge, _)| *edge);
    }
    if !analysis.plan.borrowed_header_ends.is_sorted() {
        analysis.plan.borrowed_header_ends.sort_unstable();
    }
    if !analysis
        .plan
        .stores
        .is_sorted_by_key(|(operation, _)| *operation)
    {
        analysis
            .plan
            .stores
            .sort_by_key(|(operation, _)| *operation);
    }
    analysis.plan.claims = analysis
        .claim_flow
        .map(|flow| flow.finish(machine))
        .transpose()?;
    finish(
        Walked {
            plan: analysis.plan,
            stops_without_claims,
        },
        analysis.references.as_mut(),
    )
}

/// Checks that a successor edge only narrows (never widens) source access and ownership.
#[cfg(test)]
pub(super) fn validate_successor(
    machine: &TerminalMachine,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    contracts: &[Option<(
        StructuralTypeId,
        terminal_psi::StructuralMultiplicity,
        StructuralAccess,
        Option<terminal_psi::StructuralMultiplicity>,
    )>],
    target: semantic_vocabulary::BlockId,
    arguments: &[StructuralArgument],
    tail: Option<(
        crate::calls::NominalTailCalls<'_>,
        &terminal_psi::Terminator,
    )>,
) -> Result<(), Error> {
    validate_successor_body(
        BodyView::Blocks(&machine.blocks),
        types,
        contracts,
        target,
        arguments,
        tail,
    )
}

fn validate_successor_body(
    body: BodyView<'_>,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    contracts: &[Option<(
        StructuralTypeId,
        terminal_psi::StructuralMultiplicity,
        StructuralAccess,
        Option<terminal_psi::StructuralMultiplicity>,
    )>],
    target: semantic_vocabulary::BlockId,
    arguments: &[StructuralArgument],
    tail: Option<(
        crate::calls::NominalTailCalls<'_>,
        &terminal_psi::Terminator,
    )>,
) -> Result<(), Error> {
    let target_slot = body
        .block_at_identity(target)
        .ok_or(Error::malformed("successor target is outside the machine"))?;
    let target_parameters = body.block_structural_parameters(target_slot);
    if target_parameters.len() != arguments.len() {
        return Err(Error::malformed(
            "structural successor arguments differ from the target telescope",
        ));
    }
    for (position, (argument, parameter)) in arguments.iter().zip(target_parameters).enumerate() {
        if usize::try_from(parameter.position).ok() != Some(position)
            || !terminal_psi::structural_access_covers(argument.access, parameter.access)
        {
            return Err(Error::malformed(
                "structural successor parameter has no exact access or position",
            ));
        }
        let (source, multiplicity, access, _) = contracts
            .get(index(argument.place.get())?)
            .copied()
            .flatten()
            .ok_or(Error::malformed(
                "structural successor argument has no actual source declaration",
            ))?;
        if !crate::references::reference_views::successor_argument_carrier_matches_indexed(
            types, tail, source, argument, parameter,
        ) {
            return Err(Error::malformed(
                "structural successor argument differs from its parameter type",
            ));
        }
        if parameter.access != StructuralAccess::Owned {
            let requested = if argument.access == StructuralAccess::Owned {
                if access != StructuralAccess::Owned {
                    return Err(Error::malformed(
                        "borrowed successor cannot claim ownership of its actual source",
                    ));
                }
                parameter.access
            } else {
                argument.access
            };
            if !crate::reference_source_projection_accessible(
                types,
                source,
                multiplicity,
                access,
                &argument.path,
                requested,
            ) {
                return Err(Error::malformed(
                    "borrowed successor requests access unavailable from its actual source",
                ));
            }
        }
    }
    Ok(())
}

/// Forward must-execute analysis: `out[b]` is true iff every path from `entry` through `b`
/// runs at least one hardware completion write (`PortWrite` or `ModelSpecificWrite`).
fn compute_must_execute_completion_effect(
    body: BodyView<'_>,
    entry: usize,
) -> Result<Vec<bool>, Error> {
    use terminal_psi::machines::body_slab::OpTag;
    let count = body.block_count();
    let mut has_effect = Vec::with_capacity(count);
    let mut any_effect = false;
    for block_slot in 0..count {
        let mut block_has_effect = false;
        for op_index in 0..body.block_op_count(block_slot) {
            if let Some((_, row)) = body.slab_op_row(block_slot, op_index) {
                let Some(tag) = row.op_tag() else {
                    return Err(Error::malformed("corrupt wave slab operation tag"));
                };
                if tag == OpTag::PortWrite {
                    block_has_effect = true;
                    break;
                }
                if tag != OpTag::RegisterAccess {
                    continue;
                }
            }
            let operation = body.op_ref_at(block_slot, op_index)?;
            if matches!(
                operation.kind,
                terminal_psi::OperationKind::PortWrite { .. }
                    | terminal_psi::OperationKind::RegisterAccess {
                        event: terminal_psi::RegisterAccessEvent::PortWrite { .. }
                            | terminal_psi::RegisterAccessEvent::PortWrite16 { .. }
                            | terminal_psi::RegisterAccessEvent::PortWrite32 { .. }
                            | terminal_psi::RegisterAccessEvent::ModelSpecificWrite { .. },
                        ..
                    }
            ) {
                block_has_effect = true;
                break;
            }
        }
        any_effect |= block_has_effect;
        has_effect.push(block_has_effect);
    }
    if !any_effect {
        for block_slot in 0..count {
            let mut outcome = Ok(());
            body.visit_successor_targets_at(block_slot, |target| {
                if outcome.is_err() {
                    return;
                }
                match index(target.get()) {
                    Ok(target_idx) if target_idx < count => {}
                    Ok(_) => {
                        outcome = Err(Error::malformed("successor block is outside the machine"));
                    }
                    Err(error) => outcome = Err(error),
                }
            })?;
            outcome?;
        }
        return Ok(has_effect);
    }
    let mut succ_offsets: Vec<usize> = Vec::with_capacity(count + 1);
    let mut succ_targets: Vec<usize> = Vec::new();
    succ_offsets.push(0);
    for block_slot in 0..count {
        let row_start = succ_targets.len();
        let mut outcome = Ok(());
        body.visit_successor_targets_at(block_slot, |target| {
            if outcome.is_err() {
                return;
            }
            match index(target.get()) {
                Ok(target_idx) if target_idx < count => {
                    if !succ_targets[row_start..].contains(&target_idx) {
                        succ_targets.push(target_idx);
                    }
                }
                Ok(_) => {
                    outcome = Err(Error::malformed("successor block is outside the machine"));
                }
                Err(error) => outcome = Err(error),
            }
        })?;
        outcome?;
        succ_offsets.push(succ_targets.len());
    }
    let mut reachable = vec![false; count];
    let mut worklist = std::collections::VecDeque::new();
    reachable[entry] = true;
    worklist.push_back(entry);
    while let Some(block) = worklist.pop_front() {
        for &next in &succ_targets[succ_offsets[block]..succ_offsets[block + 1]] {
            if !reachable[next] {
                reachable[next] = true;
                worklist.push_back(next);
            }
        }
    }
    let mut must_in = vec![true; count];
    must_in[entry] = false;
    let mut must_out: Vec<bool> = (0..count)
        .map(|block_index| {
            reachable[block_index] && (must_in[block_index] || has_effect[block_index])
        })
        .collect();
    worklist.clear();
    for block_index in 0..count {
        if reachable[block_index] && !must_out[block_index] {
            worklist.push_back(block_index);
        }
    }
    while let Some(block_index) = worklist.pop_front() {
        for &successor_index in
            &succ_targets[succ_offsets[block_index]..succ_offsets[block_index + 1]]
        {
            if must_in[successor_index] {
                must_in[successor_index] = false;
                let next_out = has_effect[successor_index];
                if must_out[successor_index] != next_out {
                    must_out[successor_index] = next_out;
                    if !next_out {
                        worklist.push_back(successor_index);
                    }
                }
            }
        }
    }
    Ok(must_out)
}
