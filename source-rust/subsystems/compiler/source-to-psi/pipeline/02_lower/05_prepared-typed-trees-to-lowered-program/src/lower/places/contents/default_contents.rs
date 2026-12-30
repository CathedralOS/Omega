// Default-clause propagation, alias-edge expansion, and formal element naming.

use super::*;

#[derive(Clone, Copy)]
enum CarrierStep {
    None,
    Structural(StructuralTypeId),
    Case {
        sum_type: StructuralTypeId,
        case_id: semantic_vocabulary::StructuralCaseId,
    },
}

#[derive(Default)]
pub(in crate::lower) struct DefaultScratch {
    clauses: ClauseObservations,
    by_clause: ClauseIndex,
    seed_clauses: Vec<(ExactPlaceId, usize)>,
    seed_done: Vec<bool>,
    prev_leaves: Vec<ExactPlaceId>,
    place_roots: Vec<Option<PlaceId>>,
    place_carriers: Vec<CarrierStep>,
    segments_buf: Vec<Segment>,
    structural_path_buf: Vec<StructuralPathSegment>,
    edge_bases: Vec<Option<ExactPlaceId>>,
    place_alias_offsets: Vec<u32>,
    place_alias_targets: Vec<Option<ExactPlaceId>>,
    propagated_demands: Vec<Option<(ScalarType, bool)>>,
    propagated_cases: Vec<Option<StructuralTypeId>>,
    pending_demand_slots: Vec<usize>,
}

fn content_already_propagated(
    propagated: Option<(ScalarType, bool)>,
    scalar_type: ScalarType,
    entry_only: bool,
) -> bool {
    matches!(
        propagated,
        Some((previous_type, previous_entry_only))
            if previous_type == scalar_type && (!previous_entry_only || entry_only)
    )
}

impl DefaultScratch {
    /// Reset before use, including after a refused speculative rank entry.
    fn clear(&mut self) {
        self.clauses.spans.clear();
        self.clauses.items.clear();
        self.by_clause.keys.clear();
        self.by_clause.slots.clear();
        self.seed_clauses.clear();
        self.seed_done.clear();
        self.prev_leaves.clear();
        self.place_roots.clear();
        self.place_carriers.clear();
        self.segments_buf.clear();
        self.structural_path_buf.clear();
        self.edge_bases.clear();
        self.place_alias_offsets.clear();
        self.place_alias_targets.clear();
        self.propagated_demands.clear();
        self.propagated_cases.clear();
        self.pending_demand_slots.clear();
    }
}

/// Fast-path per-place record mirroring `Declared::new` without allocating
/// owned `Memberships` vectors or cloning the module domain catalogue.
struct FastDeclaredPlace<'a> {
    place: PlaceId,
    carrier: StructuralTypeId,
    whole: &'a [semantic_vocabulary::StructuralDomainId],
    projected: &'a [terminal_psi::StructuralPathQualification],
}

impl Lowering<'_> {
    /// Validates and collects dense non-wildcard places directly from `machine`
    /// in exact `Declared::new` ascending `PlaceId` order. Returns `None` on
    /// any wildcard, duplicate place, carrier mismatch, or non-fast domain so
    /// the caller falls back cleanly to `DefaultRequirements` with identical
    /// validation errors and semantics.
    fn try_collect_fast_declared_places<'a>(
        machine: &'a TerminalMachine,
        type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
        default_observations: &DefaultObservationTable,
    ) -> Option<Vec<FastDeclaredPlace<'a>>> {
        if !default_observations.is_fast_ready() {
            return None;
        }
        let mut declared: Vec<FastDeclaredPlace<'a>> =
            Vec::with_capacity(machine.structural_places.len());
        let mut push_place = |place: PlaceId,
                              carrier: StructuralTypeId,
                              whole: &'a [semantic_vocabulary::StructuralDomainId],
                              projected: &'a [terminal_psi::StructuralPathQualification]|
         -> bool {
            if default_observations.type_observations(carrier).is_none() {
                return false;
            }
            for &domain in whole {
                if default_observations
                    .domain_snapshot_closure_ids(domain, carrier)
                    .is_none()
                {
                    return false;
                }
            }
            for qualified in projected {
                if qualified
                    .path
                    .iter()
                    .any(|step| matches!(step, StructuralPathSegment::AllElements))
                {
                    return false;
                }
                if qualified
                    .path
                    .iter()
                    .any(|step| matches!(step, StructuralPathSegment::Referent))
                {
                    continue;
                }
                let Some(leaf) = terminal_semantics::qualification_path_carrier(
                    type_index,
                    carrier,
                    &qualified.path,
                ) else {
                    return false;
                };
                if default_observations.type_observations(leaf).is_none()
                    || default_observations
                        .domain_snapshot_closure_ids(qualified.domain, leaf)
                        .is_none()
                {
                    return false;
                }
            }
            declared.push(FastDeclaredPlace {
                place,
                carrier,
                whole,
                projected,
            });
            true
        };
        for parameter in &machine.structural_parameters {
            if !push_place(
                parameter.place,
                parameter.structural_type,
                &parameter.qualifications,
                &parameter.projected_qualifications,
            ) {
                return None;
            }
        }
        for block in &machine.blocks {
            for parameter in &block.structural_parameters {
                if !push_place(
                    parameter.place,
                    parameter.structural_type,
                    &parameter.qualifications,
                    &parameter.projected_qualifications,
                ) {
                    return None;
                }
            }
        }
        if let Some(result) = machine.result.structural()
            && !push_place(
                result.place,
                result.structural_type,
                &result.qualifications,
                &result.projected_qualifications,
            )
        {
            return None;
        }
        for operation in machine.operations() {
            if let Some(result) = operation.result.structural()
                && !push_place(
                    result.place,
                    result.structural_type,
                    &result.qualifications,
                    &result.projected_qualifications,
                )
            {
                return None;
            }
        }
        if declared.len() > 1 && !declared.is_sorted_by_key(|row| row.place) {
            declared.sort_unstable_by_key(|row| row.place);
        }
        if declared
            .windows(2)
            .any(|pair| pair[0].place == pair[1].place)
        {
            return None;
        }
        let mut extra: Vec<(PlaceId, StructuralTypeId)> = machine
            .structural_places
            .iter()
            .filter_map(|row| row.kind.produced_structural_type().map(|ty| (row.id, ty)))
            .collect();
        if extra.len() > 1 && !extra.is_sorted_by_key(|&(place, _)| place) {
            extra.sort_unstable_by_key(|&(place, _)| place);
        }
        if extra.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return None;
        }
        if extra.is_empty() {
            return Some(declared);
        }
        let mut merged = Vec::with_capacity(declared.len() + extra.len());
        let mut existing = declared.into_iter().peekable();
        let mut extra_iter = extra.into_iter().peekable();
        while existing.peek().is_some() || extra_iter.peek().is_some() {
            match (existing.peek(), extra_iter.peek()) {
                (Some(left), Some(&(right_place, right_ty))) if left.place == right_place => {
                    let row = existing.next().expect("declared row");
                    extra_iter.next();
                    if row.carrier != right_ty {
                        return None;
                    }
                    merged.push(row);
                }
                (Some(left), Some(&(right_place, _))) if left.place < right_place => {
                    merged.push(existing.next().expect("declared row"));
                }
                (Some(_), None) => merged.push(existing.next().expect("declared row")),
                _ => {
                    let (place, carrier) = extra_iter.next().expect("physical row");
                    default_observations.type_observations(carrier)?;
                    merged.push(FastDeclaredPlace {
                        place,
                        carrier,
                        whole: &[],
                        projected: &[],
                    });
                }
            }
        }
        Some(merged)
    }

    pub(in crate::lower) fn name_default_contents(
        &mut self,
        machine: &TerminalMachine,
        types: &[StructuralTypeDeclaration],
        type_index: Option<&terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>>,
        type_tree_has_requires: &[bool],
        default_observations: &DefaultObservationTable,
        scratch: &mut DefaultScratch,
    ) -> Checked<()> {
        use terminal_semantics::structural_qualifications::DefaultRequirements;

        let subject = terminal_check_tables::program::self_place()
            .ok_or_else(|| self.internal("default clause subject identity"))?;
        scratch.clear();
        let DefaultScratch {
            clauses,
            by_clause,
            seed_clauses,
            seed_done,
            prev_leaves,
            place_roots,
            place_carriers,
            segments_buf,
            structural_path_buf,
            edge_bases: _,
            place_alias_offsets: _,
            place_alias_targets: _,
            propagated_demands,
            propagated_cases,
            pending_demand_slots,
        } = scratch;
        let mut fast_domain_ids: Vec<semantic_vocabulary::StructuralDomainId> = Vec::new();
        let result_root = machine.result.structural().map(|result| result.place);
        let fast_declared = type_index.and_then(|index| {
            Self::try_collect_fast_declared_places(machine, index, default_observations)
        });
        let domains_owned;
        let mut fast_projected_by_root: Vec<&[terminal_psi::StructuralPathQualification]> =
            Vec::new();
        let requirements_opt = if let (Some(fast_places), Some(index)) =
            (&fast_declared, type_index)
        {
            // Fast path: all declared domains on `machine` have precomputed
            // dense snapshot closures and zero wildcards. Seed whole-root
            // invariants eagerly (roots already exist), and defer projected
            // paths until an exact place at that path is actually interned.
            let any_projected = fast_places
                .iter()
                .any(|entry| Some(entry.place) != result_root && !entry.projected.is_empty());
            if any_projected {
                fast_projected_by_root.resize(self.roots.len(), &[]);
            }
            for entry in fast_places {
                let root = entry.place;
                if Some(root) == result_root {
                    continue;
                }
                let Some(&(_, root_type)) = self.roots.get(root) else {
                    continue;
                };
                if any_projected && !entry.projected.is_empty() {
                    let root_slot = (root.get() - 1) as usize;
                    if root_slot < fast_projected_by_root.len() {
                        fast_projected_by_root[root_slot] = entry.projected;
                    }
                }
                let type_obs = default_observations
                    .type_observations(entry.carrier)
                    .expect("validated dense carrier");
                if !type_obs.is_empty() || !entry.whole.is_empty() {
                    fast_domain_ids.clear();
                    for &domain in entry.whole {
                        let closure = default_observations
                            .domain_snapshot_closure_ids(domain, entry.carrier)
                            .expect("validated dense domain closure");
                        fast_domain_ids.extend_from_slice(closure);
                    }
                    if fast_domain_ids.len() > 1
                        && !fast_domain_ids.windows(2).all(|pair| pair[0] < pair[1])
                    {
                        if !fast_domain_ids.is_sorted() {
                            fast_domain_ids.sort_unstable();
                        }
                        fast_domain_ids.dedup();
                    }
                    let any_domain_obs = fast_domain_ids.iter().any(|&id| {
                        default_observations
                            .domain_observations(id)
                            .is_some_and(|obs| !obs.is_empty())
                    });
                    if !type_obs.is_empty() || any_domain_obs {
                        if root_type != entry.carrier {
                            return Err(
                                self.internal("a default clause changed its actual carrier")
                            );
                        }
                        let exact = self.exact_root(root)?;
                        let slot = (exact.get() - 1) as usize;
                        if slot >= seed_done.len() {
                            seed_done.resize(slot + 1, false);
                        }
                        if !seed_done[slot] {
                            seed_done[slot] = true;
                            if !type_obs.is_empty() {
                                self.name_default_observations(
                                    subject,
                                    exact,
                                    type_obs,
                                    prev_leaves,
                                )?;
                            }
                            for &id in fast_domain_ids.iter() {
                                if let Some(obs) = default_observations.domain_observations(id)
                                    && !obs.is_empty()
                                {
                                    self.name_default_observations(
                                        subject,
                                        exact,
                                        obs,
                                        prev_leaves,
                                    )?;
                                }
                            }
                        }
                    }
                }
            }
            let _ = index;
            None
        } else {
            domains_owned =
                default_observations.machine_domains(&self.qualifications.structural, machine);
            let requirements = match type_index {
                Some(index) => DefaultRequirements::with_type_index(index, &domains_owned, machine),
                None => DefaultRequirements::new(types, &domains_owned, machine),
            }
            .map_err(|error| self.internal(error.detail))?;
            let seeds = requirements
                .declared_snapshot_seeds()
                .map_err(|error| self.internal(error.detail))?;
            for (root, path, carrier) in seeds {
                if !path.is_empty() || Some(root) == result_root {
                    continue;
                }
                let Some((_, root_type)) = self.roots.get(root) else {
                    continue;
                };
                if *root_type != carrier {
                    return Err(self.internal("a default clause changed its actual carrier"));
                }
                let exact = self.exact_root(root)?;
                let has_memberships = requirements.root_has_declared_memberships(root)
                    && requirements.has_declared_memberships(root, &path);
                if !has_memberships
                    && let Some(obs) = default_observations.type_observations(carrier)
                {
                    if obs.is_empty() {
                        continue;
                    }
                    let slot = (exact.get() - 1) as usize;
                    if slot >= seed_done.len() {
                        seed_done.resize(slot + 1, false);
                    }
                    if !seed_done[slot] {
                        seed_done[slot] = true;
                        self.name_default_observations(subject, exact, obs, prev_leaves)?;
                    }
                    continue;
                }
                let mut indices = Vec::new();
                let mut domain_ids = Vec::new();
                let mut all_fast = default_observations.type_observations(carrier).is_some();
                if all_fast {
                    domain_ids = requirements
                        .snapshot_domains_at(root, &path, carrier)
                        .map_err(|error| self.internal(error.detail))?;
                    for &id in &domain_ids {
                        if default_observations.domain_observations(id).is_none() {
                            all_fast = false;
                            break;
                        }
                    }
                }
                if !all_fast {
                    let required = requirements
                        .snapshot_at(root, &path, carrier)
                        .map_err(|error| self.internal(error.detail))?;
                    if required.is_empty() {
                        continue;
                    }
                    indices.reserve(required.len());
                    for item in required {
                        let clause = requirements
                            .clause(&item)
                            .map_err(|error| self.internal(error.detail))?;
                        let index = by_clause.intern(item.carrier, clause, clauses);
                        if !clauses.get(index).is_empty() {
                            indices.push(index);
                        }
                    }
                    if indices.is_empty() {
                        continue;
                    }
                } else if default_observations
                    .type_observations(carrier)
                    .is_none_or(<[_]>::is_empty)
                    && domain_ids.iter().all(|&id| {
                        default_observations
                            .domain_observations(id)
                            .is_none_or(<[_]>::is_empty)
                    })
                {
                    continue;
                }
                if all_fast {
                    let slot = (exact.get() - 1) as usize;
                    if slot >= seed_done.len() {
                        seed_done.resize(slot + 1, false);
                    }
                    if !seed_done[slot] {
                        seed_done[slot] = true;
                        if let Some(obs) = default_observations.type_observations(carrier)
                            && !obs.is_empty()
                        {
                            self.name_default_observations(subject, exact, obs, prev_leaves)?;
                        }
                        for id in domain_ids {
                            if let Some(obs) = default_observations.domain_observations(id)
                                && !obs.is_empty()
                            {
                                self.name_default_observations(subject, exact, obs, prev_leaves)?;
                            }
                        }
                    }
                } else {
                    for index in indices {
                        seed_clauses.push((exact, index));
                    }
                }
            }
            for (exact, index) in seed_clauses.drain(..) {
                self.name_observations(clauses.get(index), &[(subject, exact)], None, &[])?;
            }
            Some(requirements)
        };

        // `ensures` clauses on a structural result observe the actual returned
        // storage at every `ReturnStructural` exit; seed those demands onto the
        // returned roots so upstream joins (`BlockParameter`) and moves carry
        // exact scalar/case snapshots without minting an entry snapshot on `result`.
        if let Some(result_decl) = machine.result.structural()
            && (!machine.contract.ensures.is_empty() || !result_decl.qualifications.is_empty())
        {
            let mut returned_sources: Vec<PlaceId> = Vec::new();
            for block in &machine.blocks {
                if let terminal_psi::Terminator::ReturnStructural { source, .. } = &block.terminator
                    && !returned_sources.contains(source)
                {
                    returned_sources.push(*source);
                }
            }
            for returned_source in returned_sources {
                if self.roots.get(returned_source).is_none() {
                    continue;
                }
                let actual = self.exact_root(returned_source)?;
                for clause in &machine.contract.ensures {
                    self.name_result_clause_contents(
                        &clause.proposition,
                        result_decl.place,
                        actual,
                        None,
                    )?;
                }
                if !result_decl.qualifications.is_empty() {
                    for &domain in &result_decl.qualifications {
                        if let Some(closure) = default_observations
                            .domain_snapshot_closure_ids(domain, result_decl.structural_type)
                        {
                            for &domain_id in closure {
                                if let Some(obs) =
                                    default_observations.domain_observations(domain_id)
                                    && !obs.is_empty()
                                {
                                    self.name_default_observations(
                                        subject,
                                        actual,
                                        obs,
                                        prev_leaves,
                                    )?;
                                }
                            }
                        }
                    }
                }
            }
        }
        let aliases = collect_alias_edges(machine, types, |place| {
            self.roots.get(place).map(|(_, ty)| *ty)
        });
        let root_may_have_defaults =
            collect_roots_with_possible_defaults(machine, types, type_tree_has_requires);
        // Lazy per-edge base `project_chain(exact_root(edge.target_root), &edge.target_prefix)`
        // and flat per-place mapped-target table so descendant projections step in O(1)
        // (`self.project(parent_mapped, segment)`) instead of re-walking `lineage_into` + prefix.
        let type_subtree_needs_walk = |ty: StructuralTypeId, root: PlaceId| -> bool {
            let root_has_fast_projected = fast_projected_by_root
                .get((root.get() - 1) as usize)
                .is_some_and(|slice| !slice.is_empty());
            type_tree_has_requires.get((ty.get() - 1) as usize).copied() != Some(false)
                || root_has_fast_projected
                || requirements_opt
                    .as_ref()
                    .is_some_and(|req| req.root_has_declared_memberships(root))
        };
        let mut next_place = 1usize;
        let mut saw_fixed_index_segment = false;
        let mut translated_tail: Vec<Segment> = Vec::new();
        loop {
            let mut progressed = false;
            while next_place <= self.tables.places.len() {
                let exact = ExactPlaceId::new(next_place as u64)
                    .ok_or_else(|| self.internal("a storage observation identity overflow"))?;
                let place_slot = next_place - 1;
                next_place += 1;
                if place_roots.len() <= place_slot {
                    place_roots.resize(place_slot + 1, None);
                    place_carriers.resize(place_slot + 1, CarrierStep::None);
                }
                let origin = self
                    .tables
                    .places
                    .get(exact)
                    .ok_or_else(|| self.internal("an exact place has no row"))?
                    .origin;
                let (root, carrier_step) = match origin {
                    PlaceOrigin::Root(root) => {
                        let step = match self.roots.get(root) {
                            Some(&(_, ty)) if type_subtree_needs_walk(ty, root) => {
                                CarrierStep::Structural(ty)
                            }
                            Some(_) | None => CarrierStep::None,
                        };
                        (root, step)
                    }
                    PlaceOrigin::Projection { parent, segment } => {
                        if matches!(segment, Segment::FixedIndex(_)) {
                            saw_fixed_index_segment = true;
                        }
                        let parent_slot = (parent.get() - 1) as usize;
                        if parent_slot < place_slot
                            && let Some(root) = place_roots[parent_slot]
                        {
                            let may_default_root = root_may_have_defaults
                                .get((root.get() - 1) as usize)
                                != Some(&false);
                            let step = if may_default_root {
                                match place_carriers[parent_slot] {
                                    CarrierStep::None => CarrierStep::None,
                                    CarrierStep::Structural(current) => {
                                        let shape = match type_index {
                                            Some(index) => index
                                                .find(current)
                                                .map(|type_entry| &type_entry.shape),
                                            None => find_type(types, current)
                                                .map(|type_entry| &type_entry.shape),
                                        };
                                        match segment {
                                            Segment::Field(field_id) => {
                                                if let Some(StructuralTypeShape::Record {
                                                    fields,
                                                    ..
                                                }) = shape
                                                    && let Some(field) =
                                                        fields.iter().find(|candidate| {
                                                            candidate.id == field_id
                                                                && !candidate.relevance.is_erased()
                                                        })
                                                    && let StructuralFieldType::Structural(nested) =
                                                        field.field_type
                                                    && type_subtree_needs_walk(nested, root)
                                                {
                                                    CarrierStep::Structural(nested)
                                                } else {
                                                    CarrierStep::None
                                                }
                                            }
                                            Segment::Case(case_id) => {
                                                if let Some(StructuralTypeShape::Sum { cases }) =
                                                    shape
                                                    && cases
                                                        .iter()
                                                        .any(|candidate| candidate.id == case_id)
                                                {
                                                    CarrierStep::Case {
                                                        sum_type: current,
                                                        case_id,
                                                    }
                                                } else {
                                                    CarrierStep::None
                                                }
                                            }
                                            Segment::FixedIndex(_)
                                            | Segment::RuntimeIndex { .. }
                                            | Segment::AnyElement => {
                                                if let Some(
                                                    StructuralTypeShape::FixedArray {
                                                        element, ..
                                                    }
                                                    | StructuralTypeShape::ElementView {
                                                        element,
                                                        ..
                                                    },
                                                ) = shape
                                                    && type_subtree_needs_walk(*element, root)
                                                {
                                                    CarrierStep::Structural(*element)
                                                } else {
                                                    CarrierStep::None
                                                }
                                            }
                                            Segment::Referent
                                            | Segment::Extent
                                            | Segment::RepresentationView { .. }
                                            | Segment::FixedRange { .. }
                                            | Segment::UnknownContents => CarrierStep::None,
                                        }
                                    }
                                    CarrierStep::Case { sum_type, case_id } => {
                                        let shape = match type_index {
                                            Some(index) => index
                                                .find(sum_type)
                                                .map(|type_entry| &type_entry.shape),
                                            None => find_type(types, sum_type)
                                                .map(|type_entry| &type_entry.shape),
                                        };
                                        if let Segment::Field(field_id) = segment
                                            && let Some(StructuralTypeShape::Sum { cases }) = shape
                                            && let Some(case) = cases
                                                .iter()
                                                .find(|candidate| candidate.id == case_id)
                                            && let Some(field) =
                                                case.fields.iter().find(|candidate| {
                                                    candidate.id == field_id
                                                        && !candidate.relevance.is_erased()
                                                })
                                            && let StructuralFieldType::Structural(nested) =
                                                field.field_type
                                            && type_subtree_needs_walk(nested, root)
                                        {
                                            CarrierStep::Structural(nested)
                                        } else {
                                            CarrierStep::None
                                        }
                                    }
                                }
                            } else {
                                CarrierStep::None
                            };
                            (root, step)
                        } else {
                            let root = self.root_of(exact)?;
                            let step = match self.roots.get(root) {
                                Some(&(_, root_type)) => {
                                    let _ = self.lineage_into(exact, segments_buf)?;
                                    segment_path_to_structural_carrier_into(
                                        types,
                                        root_type,
                                        segments_buf,
                                        structural_path_buf,
                                    )
                                    .map_or(CarrierStep::None, CarrierStep::Structural)
                                }
                                None => CarrierStep::None,
                            };
                            (root, step)
                        }
                    }
                };
                place_roots[place_slot] = Some(root);
                place_carriers[place_slot] = carrier_step;
                if Some(root) == result_root {
                    continue;
                }
                let may_default =
                    root_may_have_defaults.get((root.get() - 1) as usize) != Some(&false);
                if !may_default {
                    continue;
                }
                let CarrierStep::Structural(carrier) = carrier_step else {
                    continue;
                };
                let fast_projected = fast_projected_by_root
                    .get((root.get() - 1) as usize)
                    .copied()
                    .unwrap_or(&[]);
                let has_fast_projected =
                    !fast_projected.is_empty() && !matches!(origin, PlaceOrigin::Root(_));
                if has_fast_projected {
                    let slot = (exact.get() - 1) as usize;
                    let already_seeded = seed_done.get(slot).copied().unwrap_or(false);
                    if !already_seeded {
                        if slot >= seed_done.len() {
                            seed_done.resize(slot + 1, false);
                        }
                        seed_done[slot] = true;
                        if let Some(obs) = default_observations.type_observations(carrier)
                            && !obs.is_empty()
                        {
                            self.name_default_observations(subject, exact, obs, prev_leaves)?;
                        }
                        if let Some(&(_, root_type)) = self.roots.get(root) {
                            let _ = self.lineage_into(exact, segments_buf)?;
                            if fast_projected
                                .iter()
                                .any(|qualified| qualified.path.len() == segments_buf.len())
                                && segment_path_to_structural_carrier_into(
                                    types,
                                    root_type,
                                    segments_buf,
                                    structural_path_buf,
                                )
                                .is_some()
                            {
                                fast_domain_ids.clear();
                                for qualified in fast_projected {
                                    if qualified.path.as_ref() == structural_path_buf.as_slice()
                                        && let Some(closure) = default_observations
                                            .domain_snapshot_closure_ids(qualified.domain, carrier)
                                    {
                                        fast_domain_ids.extend_from_slice(closure);
                                    }
                                }
                                if fast_domain_ids.len() > 1 {
                                    if !fast_domain_ids.is_sorted() {
                                        fast_domain_ids.sort_unstable();
                                    }
                                    fast_domain_ids.dedup();
                                }
                                for &id in fast_domain_ids.iter() {
                                    if let Some(obs) = default_observations.domain_observations(id)
                                        && !obs.is_empty()
                                    {
                                        self.name_default_observations(
                                            subject,
                                            exact,
                                            obs,
                                            prev_leaves,
                                        )?;
                                    }
                                }
                            }
                        }
                    }
                    continue;
                }
                let root_has_declared = requirements_opt
                    .as_ref()
                    .is_some_and(|req| req.root_has_declared_memberships(root));
                if root_has_declared {
                    let _ = self.lineage_into(exact, segments_buf)?;
                }
                let has_memberships = if root_has_declared {
                    let Some(&(_, root_type)) = self.roots.get(root) else {
                        continue;
                    };
                    if segment_path_to_structural_carrier_into(
                        types,
                        root_type,
                        segments_buf,
                        structural_path_buf,
                    )
                    .is_none()
                    {
                        continue;
                    }
                    requirements_opt
                        .as_ref()
                        .is_some_and(|req| req.has_declared_memberships(root, structural_path_buf))
                } else {
                    false
                };
                if !has_memberships
                    && let Some(obs) = default_observations.type_observations(carrier)
                {
                    if !obs.is_empty() {
                        let slot = (exact.get() - 1) as usize;
                        if !seed_done.get(slot).copied().unwrap_or(false) {
                            if slot >= seed_done.len() {
                                seed_done.resize(slot + 1, false);
                            }
                            seed_done[slot] = true;
                            self.name_default_observations(subject, exact, obs, prev_leaves)?;
                        }
                    }
                    continue;
                }
                let requirements = requirements_opt
                    .as_ref()
                    .expect("wildcard membership requires DefaultRequirements");
                let required = requirements
                    .snapshot_at(root, structural_path_buf, carrier)
                    .map_err(|error| self.internal(error.detail))?;
                if required.is_empty() {
                    continue;
                }
                let mut all_fast = default_observations.type_observations(carrier).is_some();
                let mut domain_ids = Vec::new();
                for item in &required {
                    match item.domain() {
                        None => {
                            if item.carrier != carrier {
                                all_fast = false;
                            }
                        }
                        Some(id) => {
                            if default_observations.domain_observations(id).is_some() {
                                domain_ids.push(id);
                            } else {
                                all_fast = false;
                            }
                        }
                    }
                }
                if all_fast {
                    if let Some(obs) = default_observations.type_observations(carrier)
                        && !obs.is_empty()
                    {
                        self.name_default_observations(subject, exact, obs, prev_leaves)?;
                    }
                    for id in domain_ids {
                        if let Some(obs) = default_observations.domain_observations(id)
                            && !obs.is_empty()
                        {
                            self.name_default_observations(subject, exact, obs, prev_leaves)?;
                        }
                    }
                } else {
                    let mut indices = Vec::with_capacity(required.len());
                    for item in required {
                        let clause = requirements
                            .clause(&item)
                            .map_err(|error| self.internal(error.detail))?;
                        indices.push(by_clause.intern(item.carrier, clause, clauses));
                    }
                    for index in indices {
                        self.name_observations(clauses.get(index), &[(subject, exact)], None, &[])?;
                    }
                }
            }
            // A place interned before its scalar leaf was demanded may later gain
            // an `initial_content` from an ancestor clause; forward newly demanded
            // scalar leaves across aliases too using the precomputed mapped targets.
            if !aliases.is_empty() {
                let demand_len = self.demanded_places.len();
                if propagated_demands.len() < demand_len {
                    propagated_demands.resize(demand_len, None);
                }
                if propagated_cases.len() < demand_len {
                    propagated_cases.resize(demand_len, None);
                }
                for slot in 0..demand_len {
                    let row = self.demanded_places[slot];
                    let content_new = row.content.is_some_and(|scalar_type| {
                        !content_already_propagated(
                            propagated_demands[slot],
                            scalar_type,
                            row.entry_only,
                        )
                    });
                    let case_new = row.case.is_some() && propagated_cases[slot] != row.case;
                    if content_new || case_new {
                        pending_demand_slots.push(slot);
                    }
                }
                while let Some(slot) = pending_demand_slots.pop() {
                    let Some(row) = self.demanded_places.get(slot).copied() else {
                        continue;
                    };
                    if propagated_demands.len() <= slot {
                        propagated_demands.resize(slot + 1, None);
                    }
                    if propagated_cases.len() <= slot {
                        propagated_cases.resize(slot + 1, None);
                    }
                    let need_content = row.content.and_then(|scalar_type| {
                        (!content_already_propagated(
                            propagated_demands[slot],
                            scalar_type,
                            row.entry_only,
                        ))
                        .then_some((scalar_type, row.entry_only))
                    });
                    let need_case = row.case.filter(|&ty| propagated_cases[slot] != Some(ty));
                    if need_content.is_none() && need_case.is_none() {
                        continue;
                    }
                    if let Some((scalar_type, entry_only)) = need_content {
                        propagated_demands[slot] = Some((scalar_type, entry_only));
                    }
                    if let Some(ty) = need_case {
                        propagated_cases[slot] = Some(ty);
                    }
                    let exact = ExactPlaceId::new(slot as u64 + 1)
                        .ok_or_else(|| self.internal("a storage observation identity overflow"))?;
                    let root = match place_roots.get(slot).copied().flatten() {
                        Some(known) => known,
                        None => self.root_of(exact)?,
                    };
                    let root_edges = aliases.edges_for(root);
                    if root_edges.is_empty() {
                        continue;
                    }
                    let _ = self.lineage_into(exact, segments_buf)?;
                    for edge in root_edges {
                        if !segments_buf.starts_with(&edge.source_prefix) {
                            continue;
                        }
                        if self.roots.get(edge.target_root).is_none() {
                            continue;
                        }
                        let tail = &segments_buf[edge.source_prefix.len()..];
                        let mapped_tail: &[Segment] = if tail.is_empty()
                            || (edge.source_type.is_some() && edge.source_type == edge.target_type)
                        {
                            tail
                        } else if let (Some(source_type), Some(target_type)) =
                            (edge.source_type, edge.target_type)
                        {
                            if !translate_alias_tail(
                                types,
                                source_type,
                                target_type,
                                tail,
                                &mut translated_tail,
                            ) {
                                continue;
                            }
                            translated_tail.as_slice()
                        } else {
                            continue;
                        };
                        let mut mapped = self.exact_root(edge.target_root)?;
                        for &segment in edge.target_prefix.iter().chain(mapped_tail) {
                            mapped = self.project(mapped, segment)?;
                        }
                        let mapped_slot = (mapped.get() - 1) as usize;
                        let mut newly_demanded = false;
                        if let Some((scalar_type, source_entry_only)) = need_content {
                            let existing = self
                                .demanded_places
                                .get(mapped_slot)
                                .copied()
                                .unwrap_or_default();
                            let already_covered = existing.content == Some(scalar_type)
                                && (!existing.entry_only || source_entry_only);
                            if !already_covered {
                                self.demand_content(mapped, scalar_type, source_entry_only)?;
                                newly_demanded = true;
                            }
                        }
                        if let Some(sum_type) = need_case
                            && self
                                .demanded_places
                                .get(mapped_slot)
                                .and_then(|existing| existing.case)
                                != Some(sum_type)
                        {
                            self.initial_case(mapped, sum_type)?;
                            newly_demanded = true;
                        }
                        if newly_demanded {
                            if propagated_demands.len() <= mapped_slot {
                                propagated_demands.resize(mapped_slot + 1, None);
                            }
                            if propagated_cases.len() <= mapped_slot {
                                propagated_cases.resize(mapped_slot + 1, None);
                            }
                            pending_demand_slots.push(mapped_slot);
                            progressed = true;
                        }
                    }
                }
            }
            if saw_fixed_index_segment {
                let before_places = self.tables.places.len();
                self.name_elements_beneath_formals()?;
                if self.tables.places.len() > before_places {
                    progressed = true;
                }
            }
            if !progressed && next_place > self.tables.places.len() {
                break;
            }
        }
        Ok(())
    }

    /// A record formal names every scalar field at entry (`name_contents`),
    /// but array elements only where something reads them. Inference states
    /// a helper's condition after lowering, and a cycle copies that helper's
    /// head into each member: `sc_verdict` reads `main.wires[4]`, and the
    /// copied head of `sc_stop` must name what its own formal holds there.
    /// Demand each element path read beneath one structural formal beneath
    /// every other formal of the same type.
    fn name_elements_beneath_formals(&mut self) -> Checked<()> {
        if !self.demanded_places.iter().any(|row| row.content.is_some()) {
            return Ok(());
        }
        let mut formals: Vec<(StructuralTypeId, PlaceId)> = self
            .roots
            .iter()
            .filter(|(_, (kind, _))| {
                matches!(
                    kind,
                    StructuralPlaceKind::Parameter { .. }
                        | StructuralPlaceKind::BlockParameter { .. }
                )
            })
            .map(|(root, (_, record))| (*record, root))
            .collect();
        if formals.len() <= 1 {
            return Ok(());
        }
        if !formals.is_sorted() {
            formals.sort_unstable();
        }
        let mut elements = ElementDemands::default();
        for slot in 0..self.demanded_places.len() {
            let Some(scalar_type) = self.demanded_places[slot].content else {
                continue;
            };
            let leaf = ExactPlaceId::new(slot as u64 + 1)
                .ok_or_else(|| self.internal("a storage observation identity overflow"))?;
            let (root, segments) = self.lineage(leaf)?;
            if !segments
                .iter()
                .any(|segment| matches!(segment, Segment::FixedIndex(_)))
                || !segments.iter().all(|segment| {
                    matches!(
                        segment,
                        Segment::Field(_) | Segment::FixedIndex(_) | Segment::Referent
                    )
                })
            {
                continue;
            }
            let Some((_, record)) = self.roots.get(root) else {
                continue;
            };
            // The first demand already names its own root; propagating it
            // below names every other formal of this type. Later roots with
            // the same path and scalar type only repeat that work. Retain
            // first-encounter order so exact-place identities stay unchanged,
            // and keep differing scalar types for initial_content to refuse.
            elements.retain(*record, root, segments, scalar_type);
        }
        for (record, root, segments, scalar_type) in elements.into_ordered() {
            let first = formals.partition_point(|(held, _)| *held < record);
            for &(held, other) in &formals[first..] {
                if held != record {
                    break;
                }
                if other == root {
                    continue;
                }
                let mut leaf = self.exact_root(other)?;
                for segment in &segments {
                    leaf = self.project(leaf, *segment)?;
                }
                self.initial_content(leaf, scalar_type)?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reused_places_do_not_inherit_an_earlier_machines_clauses_or_aliases() {
        let mut scratch = DefaultScratch::default();
        let leaf = ExactPlaceId::new(1).unwrap();
        for carrier in 1..=24 {
            let record = StructuralTypeId::new(carrier).unwrap();
            scratch
                .by_clause
                .intern(record, Proposition::Truth, &mut scratch.clauses);
        }
        let carrier = StructuralTypeId::new(24).unwrap();
        assert_eq!(
            scratch
                .by_clause
                .intern(carrier, Proposition::Truth, &mut scratch.clauses),
            23
        );
        scratch.seed_done.push(true);
        scratch.place_alias_targets.push(Some(leaf));
        scratch.pending_demand_slots.push(0);
        scratch.propagated_demands.push(Some((
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            false,
        )));

        scratch.clear();
        assert_eq!(
            scratch
                .by_clause
                .intern(carrier, Proposition::Falsehood, &mut scratch.clauses),
            0
        );
        assert_eq!(
            scratch
                .by_clause
                .intern(carrier, Proposition::Truth, &mut scratch.clauses),
            1
        );
        assert!(scratch.seed_done.is_empty());
        assert!(scratch.place_alias_targets.is_empty());
        assert!(scratch.pending_demand_slots.is_empty());
        assert!(scratch.propagated_demands.is_empty());
    }
}
