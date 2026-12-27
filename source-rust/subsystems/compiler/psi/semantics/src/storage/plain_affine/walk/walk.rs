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

/// Exact membership of the extracted value and its replacement is checked by
/// structural qualification validation. A domain with separate content custody
/// or operation authority needs more than membership to restore the owner.
fn whole_memberships_allow_restoration(
    module: Option<&terminal_psi::TerminalModule>,
    domains: &[semantic_vocabulary::StructuralDomainId],
) -> bool {
    let simple = |row: &terminal_psi::StructuralDomainDeclaration| {
        row.content_projection.is_none()
            && !row
                .access_policy
                .as_ref()
                .is_some_and(|plan| plan.has_operation_rules())
    };
    domains.iter().all(|id| {
        module.is_some_and(|module| {
            module.structural_domain(*id).is_some_and(|row| {
                simple(row)
                    && (row.has_no_required_memberships()
                        || row
                            .required_domain_closure(&module.types.structural_domains)
                            .is_some_and(|required| required.into_iter().all(simple)))
            })
        })
    })
}

pub(super) fn walk(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
    bound_output: bool,
    walks: Option<&MachineAffine<'_>>,
    reference_candidates: Option<&crate::reference_ends::Candidates>,
    claim_mode: Option<claims::Mode>,
) -> Result<Walked, Error> {
    use semantic_vocabulary::StructuralPlaceKind;
    let module = walks.map(|walks| walks.module);
    if machine.blocks.is_empty() && claim_mode.is_none() {
        return Ok(Walked {
            plan: Plan::default(),
            stops_without_claims: true,
        });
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
    if machine.blocks.is_empty() {
        let claims = claim_mode
            .map(|mode| {
                let shared_catalogue = match walks {
                    Some(walks) => walks.claim_catalogue()?,
                    None => None,
                };
                let (flow, _) = claims::Flow::new_indexed_with_shared(
                    machine,
                    type_index,
                    shared_catalogue,
                    mode,
                    stable_field,
                )?;
                flow.finish(machine)
            })
            .transpose()?;
        return Ok(Walked {
            plan: Plan {
                claims,
                ..Plan::default()
            },
            stops_without_claims: true,
        });
    }
    match walks {
        Some(walks) => walks.type_permissions()?,
        None => validate_type_permissions(types)?,
    }
    let mut contracts = vec![None; machine.structural_places.len()];
    // Read static whole-origin flags once with declarations; loan access stays separate.
    let mut whole_restoration = vec![true; machine.structural_places.len()];
    let mut qualified = vec![Decomposition::Plain; machine.structural_places.len()];
    let mut protect = |place: PlaceId, path: Option<Vec<Segment>>| -> Result<(), Error> {
        qualified
            .get_mut(index(place.get())?)
            .ok_or(Error::malformed(
                "decomposition contract is outside the machine",
            ))?
            .protect(path);
        Ok(())
    };
    let mut exclude_whole = |place: PlaceId| -> Result<(), Error> {
        *whole_restoration
            .get_mut(index(place.get())?)
            .ok_or(Error::malformed(
                "whole-origin contract is outside the machine",
            ))? = false;
        Ok(())
    };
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
    // Block parameters can keep a producer's stricter multiplicity (e.g. an affine shared
    // reference while it owns its loan); every arrival must pass it whole
    // (`validate_carried_permissions`).
    let mut carried = Vec::new();
    for parameter in machine
        .structural_parameters
        .iter()
        .chain(machine.block_structural_parameters())
    {
        if parameter.access != StructuralAccess::Owned
            || parameter.multiplicity == terminal_psi::StructuralMultiplicity::Linear
            || !whole_memberships_allow_restoration(module, &parameter.qualifications)
            || !parameter.projected_qualifications.is_empty()
            || !parameter.additional_input_qualifications.is_empty()
        {
            exclude_whole(parameter.place)?;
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
    // Include copyable storage in the region walk when explicitly released.
    let mut descriptor_releases = IdSet::new();
    // Track explicit retirements per edge since a copyable home may exist on only one branch.
    let mut explicit_retirements = IdSet::new();
    let mut has_eliminate_empty = false;
    for block in &machine.blocks {
        has_eliminate_empty |= matches!(
            block.terminator,
            terminal_psi::Terminator::EliminateEmpty { .. }
        );
        for (edge, actions) in block.terminator.cleanup_rosters() {
            for action in actions {
                if let terminal_psi::TerminalAffineCleanupAction::RetireHome(place) = action {
                    if index(place.get())? >= machine.structural_places.len() {
                        return Err(Error::malformed("retired place is outside the machine")
                            .at(Site::Edge(edge)));
                    }
                    explicit_retirements.insert(*place);
                }
            }
        }
    }
    if let Some(candidates) = reference_candidates {
        for candidate in candidates.values().flatten() {
            descriptor_releases.insert(candidate.argument.place);
        }
    }
    let mut has_borrowed_windows = false;
    let mut has_partial_construction = false;
    let mut placed_transfers = false;
    let mut has_referent_field_move = false;
    let mut decomposes = false;
    let mut local_homes = IdSet::new();
    for operation in machine.operations() {
        if !placed_transfers
            && let Some(module) = module
            && placed::needs_custody(module, operation)
        {
            placed_transfers = true;
        }
        if let terminal_psi::OperationKind::ReleaseReference { source, .. } = operation.kind {
            descriptor_releases.insert(source);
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
            ) {
                local_homes.insert(result.place);
            }
            if !result.qualifications.is_empty()
                || !result.additional_input_qualifications.is_empty()
                || !result.qualification_establishments.is_empty()
            {
                protect(result.place, None)?;
            } else {
                for row in &result.projected_qualifications {
                    if let Some(path) =
                        owned_qualification_region(type_index, result.structural_type, &row.path)
                    {
                        protect(result.place, path)?;
                    }
                }
            }
            if result.multiplicity == terminal_psi::StructuralMultiplicity::Linear
                || !whole_memberships_allow_restoration(module, &result.qualifications)
                || !result.projected_qualifications.is_empty()
                || !result.claims.is_empty()
                || !result.additional_input_qualifications.is_empty()
                || !result.qualification_establishments.is_empty()
            {
                exclude_whole(result.place)?;
            }
            let required_result = required_result_multiplicity(operation);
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
                            crate::mutability_upgrade_source(machine, types, source, &declaration.shape).is_some()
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
            && !qualifications.is_empty()
        {
            exclude_whole(*destination)?;
            protect(*destination, None)?;
        }
    }
    for claim in machine
        .entry_claims
        .iter()
        .chain(&machine.block_entry_claims)
    {
        exclude_whole(claim.input)?;
    }
    for claim in &machine.content_entry_claims {
        exclude_whole(claim.input.root)?;
        let path = walks.and_then(|walks| {
            let ty = machine
                .structural_parameter(claim.input.root)?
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
    validate_carried_permissions(machine, &carried, |place| {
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
    let mut roots = Vec::with_capacity(machine.structural_places.len());
    let mut copyable_owned_roots = IdSet::new();
    for place in &machine.structural_places {
        if index(place.id.get())? != roots.len() {
            return Err(Error::malformed("places are not in dense identity order"));
        }
        let mut exclusive = false;
        let (ty, owned, parameter) = match place.kind {
            StructuralPlaceKind::Parameter { .. } => {
                let (ty, _, access, _) = contracts[roots.len()]
                    .ok_or(Error::malformed("parameter place has no signature"))?;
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
                let parameter = machine
                    .blocks
                    .get(index(block.get())?)
                    .filter(|candidate| candidate.id == block)
                    .and_then(|block| {
                        usize::try_from(position)
                            .ok()
                            .and_then(|position| block.structural_parameters.get(position))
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
            && contracts[roots.len()].is_none()
        {
            return Err(Error::malformed(
                "operation-result place has no producing operation",
            ));
        }
        let required_result = contracts[roots.len()].and_then(|(_, _, _, required)| required);
        if let Some((declared_type, multiplicity, access, required)) = contracts[roots.len()] {
            let expected = required.unwrap_or_else(|| declared_multiplicity(declaration, access));
            if declared_type != ty || multiplicity != expected {
                return Err(Error::malformed(
                    "place custody disagrees with its exact type declaration",
                ));
            }
        }
        if contracts[roots.len()].is_none() {
            let access = StructuralAccess::Owned;
            contracts[roots.len()] =
                Some((ty, declared_multiplicity(declaration, access), access, None));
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
        let (_, multiplicity, _, _) = contracts[roots.len()]
            .ok_or(Error::malformed("tracked storage has no custody contract"))?;
        // Releasing a shared descriptor still vacates its own storage region.
        let descriptor_region = owned && descriptor_releases.contains(place.id);
        let retirement_region =
            copyable_owned_roots.contains(place.id) && explicit_retirements.contains(place.id);
        // A borrowed descriptor block parameter (such as a copyable view
        // forwarded across nested state blocks) carries a live loan even when
        // it owns no affine cleanup, so track its region to certify edge ends.
        let borrowed_descriptor_header = !owned
            && matches!(place.kind, StructuralPlaceKind::BlockParameter { .. })
            && declaration.shape.is_borrowed_descriptor();
        let needs_region = tracked
            || observe_copyable
            || descriptor_region
            || retirement_region
            || borrowed_descriptor_header;
        roots.push(needs_region.then_some(Root {
            lexical_cleanup: local_homes.contains(place.id),
            structural_type: ty,
            owned,
            affine: tracked,
            multiplicity,
            whole_restoration: owned && whole_restoration[roots.len()],
            decomposition: if owned {
                std::mem::take(&mut qualified[roots.len()])
            } else {
                Decomposition::QualifiedRoot
            },
            parameter,
            exclusive,
            last_unavailable: None,
        }));
    }
    // Precompute cleanup flags for affine types sparsely before walking blocks.
    let mut dispositions = permissions::DispositionTable::default();
    for root in roots.iter_mut().flatten().filter(|root| root.affine) {
        prepare_disposition_sparse(types, module, root.structural_type, &mut dispositions)?;
        root.lexical_cleanup &=
            dispositions.contains_nominal_cleanup(index(root.structural_type.get())?);
    }
    // Validate every successor edge's access and types before the copyable-storage fast path.
    for block in &machine.blocks {
        for (edge, target, arguments) in block.terminator.successor_edge_transfers() {
            validate_successor(
                machine,
                type_index,
                &contracts,
                target,
                arguments,
                walks.map(|walk| {
                    (
                        crate::calls::NominalTailCalls {
                            module: walk.module,
                            caller: machine,
                            rows: walk.nominal_calls,
                        },
                        &block.terminator,
                    )
                }),
            )
            .map_err(|error| error.at(Site::Edge(edge)))?;
        }
    }
    // Copyable types still enter the walk when destructive field moves exist.
    let stops_without_claims = roots.iter().all(Option::is_none) && !has_borrowed_windows;
    if stops_without_claims && claim_mode.is_none() {
        return Ok(Walked {
            plan: Plan {
                copyable_owned_roots,
                ..Plan::default()
            },
            stops_without_claims,
        });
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
    let regions = roots
        .iter()
        .map(|root| {
            root.as_ref()
                .filter(|root| root.parameter)
                .map(|_| Region::new(true))
        })
        .collect();
    let active = roots
        .iter()
        .enumerate()
        .filter(|(_, root)| {
            root.as_ref()
                .is_some_and(|root| root.parameter && root.owned)
        })
        .map(|(slot, _)| {
            PlaceId::new(slot as u64 + 1).ok_or(Error::malformed("place identity overflow"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let (claim_flow, initial_claims) = match claim_mode {
        Some(mode) => {
            let shared_catalogue = match walks {
                Some(walks) => walks.claim_catalogue()?,
                None => None,
            };
            let (flow, state) = claims::Flow::new_indexed_with_shared(
                machine,
                type_index,
                shared_catalogue,
                mode,
                stable_field,
            )?;
            (Some(flow), state)
        }
        None => (None, claims::ClaimsState::default()),
    };
    let initial = State {
        erased_sources: erased::sources(machine)?,
        regions,
        active,
        claims: initial_claims,
        residents: Default::default(),
    };
    let first = index(machine.entry.get())?;
    if first >= machine.blocks.len() {
        return Err(Error::malformed("entry block is outside the machine"));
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
                        .then(|| failure.operation(walks.module))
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
    let mut graphed_machines = if reference_graph.is_empty() {
        Vec::new()
    } else {
        reference_graph
            .iter()
            .map(|graph| graph.id)
            .filter(|id| *id != machine.id)
            .collect::<Vec<_>>()
    };
    if !graphed_machines.is_sorted() {
        graphed_machines.sort_unstable();
    }
    let backing = if keeps_borrowed_storage {
        let references = references.as_mut().ok_or(Error::malformed(
            "reference backing lost its storage analysis",
        ))?;
        let graph = reference_graph
            .find(machine.id)
            .ok_or(Error::malformed("reference storage lost its machine graph"))?;
        reference_backing_uses(machine, graph, type_index, references, reference_candidates)?
    } else {
        Default::default()
    };
    let live = live_entries(machine, type_index, reference_candidates, &backing)?;
    let borrowed_headers = machine
        .block_structural_parameters()
        .filter(|parameter| parameter.access != StructuralAccess::Owned)
        .map(|parameter| parameter.place)
        .collect();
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
            let Some(param) = machine.structural_parameter(row.parameter) else {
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
        compute_must_execute_completion_effect(machine, first)?
    };
    let mut borrowed_roots = Vec::new();
    let mut lent_window_roots = Vec::new();
    for (raw, root) in roots.iter().enumerate() {
        if let Some(root) = root
            && !root.owned
        {
            borrowed_roots.push(raw);
            if root.parameter && (root.affine || placed_transfers) {
                lent_window_roots.push(raw);
            }
        }
    }
    let mut analysis = Analysis {
        placed_transfers,
        resolving_formations: Vec::new(),
        module,
        fences: walks.map(MachineAffine::fences),
        types,
        type_index,
        dispositions,
        roots,
        borrowed_roots,
        lent_window_roots,
        borrowed_headers,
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
        residences: Vec::new(),
        position: None,
        successor: None,
        reference_candidates,
        claim_flow,
        index_relations: None,
        assembly_disposed_parameters,
        must_effect_out,
        scratch_selectors: Vec::new(),
    };
    if needs_backing {
        analysis.prepare_residences(
            module.ok_or(Error::malformed("a reference window has no module"))?,
        )?;
    }
    // Compute each block's entry frontier by intersecting all arrivals (`ownership.md`):
    // values moved on one path are disposed on the other edge, and loops iterate to a
    // fixpoint because frontiers only shrink. Diagnostics wait until the final pass.
    let mut entering: Vec<Option<State>> = vec![None; machine.blocks.len()];
    entering[first] = Some(initial);
    // Straight-line bodies have one arrival per block and forward frontiers in one pass.
    let straight_line = machine
        .blocks
        .first()
        .is_some_and(|first_block| first_block.id == machine.entry)
        && machine.block_structural_parameters().next().is_none()
        && machine
            .blocks
            .iter()
            .enumerate()
            .all(|(block_index, block)| {
                block.id.get() == block_index as u64 + 1
                    && match (&block.terminator, machine.blocks.get(block_index + 1)) {
                        (terminal_psi::Terminator::Jump { target, .. }, Some(next)) => {
                            *target == next.id
                        }
                        (_, None) => block.terminator.successor_edge_iter().next().is_none(),
                        _ => false,
                    }
            });
    let block_count = machine.blocks.len();
    // Reverse postorder (RPO) worklist for `FindJoins` so diamond/branch joins
    // visit each block once in acyclic CFGs instead of re-walking unconverged
    // DFS joins multiple times.
    let mut rpo_rank = vec![usize::MAX; block_count];
    let mut rpo_blocks: Vec<usize> = Vec::new();
    let mut queued = vec![false; block_count];
    if !straight_line {
        let mut seen = vec![false; block_count];
        let mut postorder = Vec::with_capacity(block_count);
        let mut dfs: Vec<(usize, bool)> = vec![(first, false)];
        while let Some((slot, exiting)) = dfs.pop() {
            if exiting {
                postorder.push(slot);
                continue;
            }
            if seen[slot] {
                continue;
            }
            seen[slot] = true;
            dfs.push((slot, true));
            for target in machine.blocks[slot].terminator.successor_target_iter() {
                if let Ok(succ) = index(target.get())
                    && succ < block_count
                    && !seen[succ]
                {
                    dfs.push((succ, false));
                }
            }
        }
        postorder.reverse();
        for (rank, &slot) in postorder.iter().enumerate() {
            rpo_rank[slot] = rank;
        }
        rpo_blocks = postorder;
        queued[first] = true;
    }
    let mut arrivals = Vec::new();
    let mut pending_cursor = 0usize;
    let mut pending_count = usize::from(!straight_line);
    while pending_count > 0 {
        while pending_cursor < rpo_blocks.len() && !queued[rpo_blocks[pending_cursor]] {
            pending_cursor += 1;
        }
        let Some(&slot) = rpo_blocks.get(pending_cursor) else {
            break;
        };
        queued[slot] = false;
        pending_count -= 1;
        let block_id = machine.blocks[slot].id;
        let state = entering[slot]
            .clone()
            .ok_or(Error::malformed("block has no incoming frontier"))?;
        for root in analysis.roots.iter_mut().flatten() {
            root.last_unavailable = None;
        }
        // Do not enforce `bound_output` (the supplied cleanup action bound)
        // during `FindJoins`: before all predecessors have met at a join, an
        // unconverged frontier can temporarily keep a place live that is
        // vacated in the converged join. `CheckJoins` enforces `bound_output`
        // once every join frontier has settled.
        analysis.walk_into(
            machine,
            block_id,
            state,
            BlockWalkInput {
                live: &live,
                bound_output: false,
                pass: FrontierPass::FindJoins,
            },
            &mut arrivals,
        )?;
        for arrival in arrivals.drain(..) {
            let Some(target) = arrival.target else {
                continue;
            };
            let destination = index(target.get())?;
            let changed = match &entering[destination] {
                None => {
                    entering[destination] = Some(arrival.outgoing);
                    true
                }
                Some(earlier) if *earlier == arrival.outgoing => false,
                Some(earlier) => {
                    let merged = earlier
                        .meet(&arrival.outgoing)
                        .map_err(|error| error.at(Site::Edge(arrival.edge)))?;
                    if merged == *earlier {
                        false
                    } else {
                        entering[destination] = Some(merged);
                        true
                    }
                }
            };
            if changed && !queued[destination] && rpo_rank[destination] != usize::MAX {
                queued[destination] = true;
                pending_count += 1;
                if rpo_rank[destination] < pending_cursor {
                    pending_cursor = rpo_rank[destination];
                }
            }
        }
    }
    analysis.plan.unavailable.clear();
    analysis.plan.reference_ends.clear();
    for root in analysis.roots.iter_mut().flatten() {
        root.last_unavailable = None;
    }
    for block in &machine.blocks {
        let entry = &mut entering[index(block.id.get())?];
        let state = if straight_line {
            entry.take()
        } else {
            entry.clone()
        };
        let Some(state) = state else {
            if let Some(flow) = &mut analysis.claim_flow {
                flow.unreachable_block(block);
            }
            continue;
        };
        analysis.walk_into(
            machine,
            block.id,
            state,
            BlockWalkInput {
                live: &live,
                bound_output,
                pass: if straight_line {
                    FrontierPass::CheckStraightLine
                } else {
                    FrontierPass::CheckJoins(&entering)
                },
            },
            &mut arrivals,
        )?;
        for arrival in arrivals.drain(..) {
            if straight_line {
                if let Some(target) = arrival.target {
                    entering[index(target.get())?] = Some(arrival.outgoing);
                }
            } else if let Some(target) = arrival.target
                && entering[index(target.get())?].as_ref() != Some(&arrival.outgoing)
            {
                return Err(Error::malformed(
                    "an edge leaves a frontier its successor does not enter with",
                )
                .at(Site::Edge(arrival.edge)));
            }
            if !arrival.actions.is_empty() {
                analysis.plan.cleanup.push((arrival.edge, arrival.actions));
            }
            analysis.plan.borrowed_header_ends.extend(
                arrival
                    .borrowed_header_ends
                    .into_iter()
                    .map(|place| (arrival.edge, place)),
            );
        }
    }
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
    Ok(Walked {
        plan: analysis.plan,
        stops_without_claims,
    })
}

/// Checks that a successor edge only narrows (never widens) source access and ownership.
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
    let target = machine
        .blocks
        .get(index(target.get())?)
        .filter(|block| block.id == target)
        .ok_or(Error::malformed("successor target is outside the machine"))?;
    if target.structural_parameters.len() != arguments.len() {
        return Err(Error::malformed(
            "structural successor arguments differ from the target telescope",
        ));
    }
    for (position, (argument, parameter)) in arguments
        .iter()
        .zip(&target.structural_parameters)
        .enumerate()
    {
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
    machine: &TerminalMachine,
    entry: usize,
) -> Result<Vec<bool>, Error> {
    let count = machine.blocks.len();
    let mut has_effect = Vec::with_capacity(count);
    let mut any_effect = false;
    for block in &machine.blocks {
        let block_has_effect = block.operations.iter().any(|operation| {
            matches!(
                operation.kind,
                terminal_psi::OperationKind::PortWrite { .. }
                    | terminal_psi::OperationKind::RegisterAccess {
                        event: terminal_psi::RegisterAccessEvent::PortWrite { .. }
                            | terminal_psi::RegisterAccessEvent::PortWrite16 { .. }
                            | terminal_psi::RegisterAccessEvent::PortWrite32 { .. }
                            | terminal_psi::RegisterAccessEvent::ModelSpecificWrite { .. },
                        ..
                    }
            )
        });
        any_effect |= block_has_effect;
        has_effect.push(block_has_effect);
    }
    if !any_effect {
        for block in &machine.blocks {
            for target in block.terminator.successor_target_iter() {
                let target_idx = index(target.get())?;
                if target_idx >= count {
                    return Err(Error::malformed("successor block is outside the machine"));
                }
            }
        }
        return Ok(has_effect);
    }
    let mut succ_offsets: Vec<usize> = Vec::with_capacity(count + 1);
    let mut succ_targets: Vec<usize> = Vec::new();
    succ_offsets.push(0);
    for block in &machine.blocks {
        let row_start = succ_targets.len();
        for target in block.terminator.successor_target_iter() {
            let target_idx = index(target.get())?;
            if target_idx >= count {
                return Err(Error::malformed("successor block is outside the machine"));
            }
            if !succ_targets[row_start..].contains(&target_idx) {
                succ_targets.push(target_idx);
            }
        }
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
