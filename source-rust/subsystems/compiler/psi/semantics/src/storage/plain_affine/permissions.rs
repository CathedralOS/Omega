// Derives declared and carried multiplicities, validates parent/child type
// permission containment, and precomputes per-type disposition eligibility.

use super::*;

/// The multiplicity supplied by a structural type and its access mode.
/// A fresh permission-producing operation can require its own affine result.
pub fn declared_multiplicity(
    declaration: &StructuralTypeDeclaration,
    access: StructuralAccess,
) -> terminal_psi::StructuralMultiplicity {
    use terminal_psi::StructuralMultiplicity;
    if access != StructuralAccess::Owned {
        StructuralMultiplicity::Unrestricted
    } else {
        declaration.multiplicity
    }
}

/// The custody a block binding may carry from an actual fresh permission.
/// This classifies the requested binding; every incoming carrier still needs
/// `validate_carried_permissions` before that custody can justify a discard.
pub(crate) fn required_parameter_multiplicity(
    kind: semantic_vocabulary::StructuralPlaceKind,
    access: StructuralAccess,
    multiplicity: terminal_psi::StructuralMultiplicity,
    declaration: &StructuralTypeDeclaration,
) -> Option<terminal_psi::StructuralMultiplicity> {
    (matches!(
        kind,
        semantic_vocabulary::StructuralPlaceKind::BlockParameter { .. }
    ) && access == StructuralAccess::Owned
        && multiplicity == terminal_psi::StructuralMultiplicity::Affine
        && declaration.is_copyable()
        && matches!(
            declaration.shape,
            StructuralTypeShape::Reference {
                access: StructuralAccess::SharedBorrow,
                ..
            }
        ))
    .then_some(terminal_psi::StructuralMultiplicity::Affine)
}

/// Every incoming edge transfers the exact owned affine carrier that its
/// destination binding requests. A copyable source or a borrowed argument
/// cannot manufacture that occurrence ownership.
pub(crate) fn validate_carried_permissions(
    machine: &TerminalMachine,
    carried: &[PlaceId],
    source_contract: impl Fn(
        PlaceId,
    ) -> Option<(
        StructuralTypeId,
        terminal_psi::StructuralMultiplicity,
        StructuralAccess,
    )>,
) -> Result<(), &'static str> {
    validate_carried_permissions_body(BodyView::Blocks(&machine.blocks), carried, source_contract)
}

pub(super) fn validate_carried_permissions_body(
    body: BodyView<'_>,
    carried: &[PlaceId],
    source_contract: impl Fn(
        PlaceId,
    ) -> Option<(
        StructuralTypeId,
        terminal_psi::StructuralMultiplicity,
        StructuralAccess,
    )>,
) -> Result<(), &'static str> {
    if carried.is_empty() {
        return Ok(());
    }
    if carried.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err("carried permission bindings are not strictly ordered");
    }
    for block_slot in 0..body.block_count() {
        let term = body
            .term_ref_at(block_slot)
            .map_err(|_| "corrupt wave slab terminator tag")?;
        for (_, target, arguments) in term.successor_edge_transfers() {
            let target_slot = body
                .block_at_binary_search(target)
                .ok_or("a structural successor names an absent block")?;
            let target_params = body.block_structural_parameters(target_slot);
            if arguments.len() != target_params.len() {
                return Err("a structural successor has no complete argument roster");
            }
            if target_params.is_empty() {
                continue;
            }
            for (argument, parameter) in arguments.iter().zip(target_params) {
                if carried.binary_search(&parameter.place).is_err() {
                    continue;
                }
                let affine = argument.path.is_empty()
                    && argument.access == StructuralAccess::Owned
                    && source_contract(argument.place).is_some_and(
                        |(structural_type, multiplicity, access)| {
                            structural_type == parameter.structural_type
                                && multiplicity == terminal_psi::StructuralMultiplicity::Affine
                                && access == StructuralAccess::Owned
                        },
                    );
                if !affine {
                    return Err("an affine permission parameter receives other than its carrier");
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn required_result_multiplicity(
    operation: &terminal_psi::Operation,
) -> Option<terminal_psi::StructuralMultiplicity> {
    crate::StructuralEffectSemanticRow::for_tag(crate::OperationSemanticTag::for_operation(
        &operation.kind,
    ))
    .and_then(|row| row.schema().required_result_multiplicity())
}

#[derive(Clone, Copy, Default)]
pub(super) struct DispositionState {
    visiting: bool,
    pub(super) contains_nominal_cleanup: bool,
}

pub(super) struct DispositionEntry {
    pub(super) answer: Option<bool>,
    pub(super) state: DispositionState,
}

/// Concurrent per-module cache of `(supported, contains_nominal_cleanup)` for
/// acyclic structural types, populated lazily on first demand and shared across
/// every `plain_affine` walk in the module.
pub(crate) struct SharedDispositions {
    entries: Box<[std::sync::OnceLock<(bool, bool)>]>,
}

impl SharedDispositions {
    pub(crate) fn new(type_count: usize) -> Self {
        Self {
            entries: (0..type_count)
                .map(|_| std::sync::OnceLock::new())
                .collect(),
        }
    }

    #[inline]
    pub(super) fn get(&self, raw: usize) -> Option<bool> {
        self.entries
            .get(raw)
            .and_then(std::sync::OnceLock::get)
            .map(|&(supported, _)| supported)
    }

    #[inline]
    pub(super) fn contains_nominal_cleanup(&self, raw: usize) -> bool {
        self.entries
            .get(raw)
            .and_then(std::sync::OnceLock::get)
            .is_some_and(|&(_, contains_nominal_cleanup)| contains_nominal_cleanup)
    }

    /// Ensures `type_id` and all of its transitive non-erased children are
    /// populated in the shared table when the type subgraph is acyclic.
    /// Returns `Ok(true)` when populated (or already cached) in the shared
    /// table, `Ok(false)` when a recursive type cycle was encountered so the
    /// caller should fall back to a per-machine `DispositionTable`, and `Err`
    /// on malformed or invalid cleanup declarations.
    pub(super) fn ensure_acyclic(
        &self,
        types: &[StructuralTypeDeclaration],
        module: Option<&terminal_psi::TerminalModule>,
        type_id: StructuralTypeId,
    ) -> Result<bool, Error> {
        let raw = index(type_id.get())?;
        if raw >= types.len() || raw >= self.entries.len() {
            return Err(Error::malformed("disposition type is outside the catalog"));
        }
        if self.entries[raw].get().is_some() {
            return Ok(true);
        }
        let mut local = DispositionTable::default();
        let mut saw_cycle = false;
        prepare_disposition_sparse_checked(types, module, type_id, &mut local, &mut saw_cycle)?;
        if saw_cycle {
            return Ok(false);
        }
        local.publish_into(self);
        Ok(true)
    }
}

/// Sparse per-machine disposition table avoiding `types.len()` zero-fill
/// allocations on every machine walk. Small closures stay inline in a `Vec`;
/// larger closures promote to an open-addressed `FlatFnvMap`; module-backed
/// walks borrow a concurrent `SharedDispositions` table.
pub(super) enum DispositionTable<'a> {
    Shared(&'a SharedDispositions),
    #[cfg(test)]
    Dense(Vec<Option<bool>>),
    Inline(Vec<(usize, DispositionEntry)>),
    Mapped(arena::FlatFnvMap<usize, DispositionEntry>),
}

impl Default for DispositionTable<'_> {
    fn default() -> Self {
        Self::Inline(Vec::new())
    }
}

impl<'a> DispositionTable<'a> {
    const INLINE_LIMIT: usize = 32;

    #[inline]
    pub(super) fn get(&self, raw: usize) -> Option<bool> {
        match self {
            Self::Shared(shared) => shared.get(raw),
            #[cfg(test)]
            Self::Dense(rows) => rows.get(raw).copied().flatten(),
            Self::Inline(entries) => entries
                .iter()
                .find_map(|(key, entry)| (*key == raw).then_some(entry.answer))
                .flatten(),
            Self::Mapped(map) => map.get(raw).and_then(|entry| entry.answer),
        }
    }

    #[inline]
    fn entry(&self, raw: usize) -> Option<&DispositionEntry> {
        match self {
            Self::Shared(_) => None,
            #[cfg(test)]
            Self::Dense(_) => None,
            Self::Inline(entries) => entries
                .iter()
                .find_map(|(key, entry)| (*key == raw).then_some(entry)),
            Self::Mapped(map) => map.get(raw),
        }
    }

    #[inline]
    pub(super) fn contains_nominal_cleanup(&self, raw: usize) -> bool {
        match self {
            Self::Shared(shared) => shared.contains_nominal_cleanup(raw),
            _ => self
                .entry(raw)
                .is_some_and(|entry| entry.state.contains_nominal_cleanup),
        }
    }

    fn publish_into(&self, shared: &SharedDispositions) {
        match self {
            Self::Inline(entries) => {
                for &(key, ref entry) in entries {
                    if let Some(answer) = entry.answer
                        && let Some(cell) = shared.entries.get(key)
                    {
                        let _ = cell.set((answer, entry.state.contains_nominal_cleanup));
                    }
                }
            }
            Self::Mapped(map) => {
                for &(key, ref entry) in map.iter() {
                    if let Some(answer) = entry.answer
                        && let Some(cell) = shared.entries.get(key)
                    {
                        let _ = cell.set((answer, entry.state.contains_nominal_cleanup));
                    }
                }
            }
            Self::Shared(_) => {}
            #[cfg(test)]
            Self::Dense(_) => {}
        }
    }

    fn ensure_entry(&mut self, raw: usize) -> &mut DispositionEntry {
        let promote = matches!(
            self,
            Self::Inline(entries)
                if entries.len() >= Self::INLINE_LIMIT
                    && !entries.iter().any(|(key, _)| *key == raw)
        );
        if promote {
            let Self::Inline(entries) = self else {
                unreachable!();
            };
            let mut map = arena::FlatFnvMap::with_capacity(entries.len() * 2);
            for (key, entry) in entries.drain(..) {
                map.insert(key, entry);
            }
            *self = Self::Mapped(map);
        }
        match self {
            Self::Shared(_) => unreachable!("prepare_disposition_sparse requires local table"),
            #[cfg(test)]
            Self::Dense(_) => unreachable!("prepare_disposition_sparse requires sparse table"),
            Self::Inline(entries) => {
                if let Some(pos) = entries.iter().position(|(key, _)| *key == raw) {
                    return &mut entries[pos].1;
                }
                entries.push((
                    raw,
                    DispositionEntry {
                        answer: None,
                        state: DispositionState::default(),
                    },
                ));
                let last = entries.len() - 1;
                &mut entries[last].1
            }
            Self::Mapped(map) => {
                if !map.contains_key(raw) {
                    map.insert(
                        raw,
                        DispositionEntry {
                            answer: None,
                            state: DispositionState::default(),
                        },
                    );
                }
                map.get_mut(raw).expect("just inserted")
            }
        }
    }

    #[cfg(test)]
    pub(super) fn fill(&mut self, value: Option<bool>) {
        match self {
            Self::Dense(rows) => rows.fill(value),
            Self::Inline(entries) => {
                for (_, entry) in entries {
                    entry.answer = value;
                }
            }
            Self::Shared(_) | Self::Mapped(_) => unreachable!("test helper uses dense table"),
        }
    }

    #[cfg(test)]
    pub(super) fn from_dense(rows: Vec<Option<bool>>) -> Self {
        Self::Dense(rows)
    }

    #[cfg(test)]
    pub(super) fn as_dense_mut(&mut self) -> &mut [Option<bool>] {
        match self {
            Self::Dense(rows) => rows.as_mut_slice(),
            Self::Shared(_) | Self::Inline(_) | Self::Mapped(_) => {
                unreachable!("test helper uses dense table")
            }
        }
    }
}

pub(super) fn prepare_disposition_sparse(
    types: &[StructuralTypeDeclaration],
    module: Option<&terminal_psi::TerminalModule>,
    type_id: StructuralTypeId,
    table: &mut DispositionTable<'_>,
) -> Result<bool, Error> {
    let mut saw_cycle = false;
    prepare_disposition_sparse_checked(types, module, type_id, table, &mut saw_cycle)
}

fn prepare_disposition_sparse_checked(
    types: &[StructuralTypeDeclaration],
    module: Option<&terminal_psi::TerminalModule>,
    type_id: StructuralTypeId,
    table: &mut DispositionTable<'_>,
    saw_cycle: &mut bool,
) -> Result<bool, Error> {
    let raw = index(type_id.get())?;
    if raw >= types.len() {
        return Err(Error::malformed("disposition type is outside the catalog"));
    }
    if let Some(entry) = table.entry(raw) {
        if let Some(answer) = entry.answer {
            return Ok(answer);
        }
        if entry.state.visiting {
            *saw_cycle = true;
            return Ok(false);
        }
    }
    table.ensure_entry(raw).state.visiting = true;
    let declaration = &types[raw];
    let mut contains_nominal_cleanup = declaration.nominal_cleanup.is_some();
    for (_, field) in declaration.shape.fields_with_case() {
        if !field.relevance.is_erased()
            && let Some(child) = field.field_type.as_structural()
        {
            prepare_disposition_sparse_checked(types, module, child, table, saw_cycle)?;
            contains_nominal_cleanup |= table.contains_nominal_cleanup(index(child.get())?);
        }
    }
    if let terminal_psi::StructuralTypeShape::FixedArray { element, .. } = declaration.shape {
        prepare_disposition_sparse_checked(types, module, element, table, saw_cycle)?;
        contains_nominal_cleanup |= table.contains_nominal_cleanup(index(element.get())?);
    }
    let supported = if let Some(selection) = &declaration.nominal_cleanup {
        if let Some(cleanup_machine) = selection.cleanup_machine {
            if declaration.is_copyable() {
                false
            } else {
                let module = module.ok_or(Error::malformed(
                    "nominal disposition requires its exact module",
                ))?;
                let cleanup = terminal_psi::OwnedCleanupInvocation {
                    subject: StructuralArgument::whole(
                        PlaceId::new(1).ok_or(Error::malformed("zero disposition subject"))?,
                        StructuralAccess::Owned,
                    ),
                    structural_type: type_id,
                    cleanup_machine,
                    claim_transfers: Vec::new(),
                    requirement_obligations: Vec::new(),
                };
                crate::nominal_cleanup::owned_target(
                    std::iter::once(&types[raw]),
                    module.machine(cleanup_machine).into_iter(),
                    &cleanup,
                )
                .map_err(Error::malformed)?;
                true
            }
        } else {
            false
        }
    } else if !declaration.owns_linear_claim
        && let StructuralTypeShape::FixedArray { element, length } = declaration.shape
        && length.literal().is_some()
    {
        prepare_disposition_sparse_checked(types, module, element, table, saw_cycle)?
    } else if declaration.multiplicity == terminal_psi::StructuralMultiplicity::Linear
        || declaration.owns_linear_claim
    {
        false
    } else if matches!(declaration.shape, StructuralTypeShape::TypeParameter)
        || (declaration.no_code_affine_cleanup && declaration.descriptor_cleanup)
    {
        true
    } else if matches!(
        declaration.shape,
        StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
    ) {
        let mut complete = true;
        let mut nontrivial_child = false;
        for (_, field) in declaration.shape.fields_with_case() {
            if field.relevance.is_erased() {
                complete = false;
                break;
            }
            if let Some(child) = field.field_type.as_structural() {
                let child_raw = index(child.get())?;
                let child_declaration = types
                    .get(child_raw)
                    .ok_or(Error::malformed("disposition child is outside the catalog"))?;
                nontrivial_child |= child_declaration.nominal_cleanup.is_some()
                    || !child_declaration.no_code_affine_cleanup
                    || !child_declaration.descriptor_cleanup;
                let child_ok = match table.get(child_raw) {
                    Some(answer) => answer,
                    None => {
                        prepare_disposition_sparse_checked(types, module, child, table, saw_cycle)?
                    }
                };
                if !child_ok {
                    complete = false;
                    break;
                }
            }
        }
        complete && nontrivial_child
    } else {
        false
    };
    let entry = table.ensure_entry(raw);
    entry.state.visiting = false;
    entry.state.contains_nominal_cleanup = contains_nominal_cleanup;
    entry.answer = Some(supported);
    Ok(supported)
}

#[cfg(test)]
pub(super) fn prepare_disposition(
    types: &[StructuralTypeDeclaration],
    module: Option<&terminal_psi::TerminalModule>,
    type_id: StructuralTypeId,
    rows: &mut [Option<bool>],
    state: &mut [DispositionState],
) -> Result<bool, Error> {
    let raw = index(type_id.get())?;
    if let Some(answer) = rows.get(raw).copied().flatten() {
        return Ok(answer);
    }
    if state
        .get(raw)
        .ok_or(Error::malformed("disposition type is outside the catalog"))?
        .visiting
    {
        return Ok(false);
    }
    state[raw].visiting = true;
    let declaration = &types[raw];
    let mut contains_nominal_cleanup = declaration.nominal_cleanup.is_some();
    // A consuming pattern may end this wrapper while leaving its children
    // live. Prepare their dispositions even when this wrapper is linear.
    for (_, field) in declaration.shape.fields_with_case() {
        if !field.relevance.is_erased()
            && let Some(child) = field.field_type.as_structural()
        {
            prepare_disposition(types, module, child, rows, state)?;
            contains_nominal_cleanup |= state[index(child.get())?].contains_nominal_cleanup;
        }
    }
    if let terminal_psi::StructuralTypeShape::FixedArray { element, .. } = declaration.shape {
        prepare_disposition(types, module, element, rows, state)?;
        contains_nominal_cleanup |= state[index(element.get())?].contains_nominal_cleanup;
    }
    let supported = if let Some(selection) = &declaration.nominal_cleanup {
        if let Some(cleanup_machine) = selection.cleanup_machine {
            if declaration.is_copyable() {
                false
            } else {
                let module = module.ok_or(Error::malformed(
                    "nominal disposition requires its exact module",
                ))?;
                let cleanup = terminal_psi::OwnedCleanupInvocation {
                    subject: StructuralArgument::whole(
                        PlaceId::new(1).ok_or(Error::malformed("zero disposition subject"))?,
                        StructuralAccess::Owned,
                    ),
                    structural_type: type_id,
                    cleanup_machine,
                    claim_transfers: Vec::new(),
                    requirement_obligations: Vec::new(),
                };
                crate::nominal_cleanup::owned_target(
                    std::iter::once(&types[raw]),
                    module.machine(cleanup_machine).into_iter(),
                    &cleanup,
                )
                .map_err(Error::malformed)?;
                true
            }
        } else {
            // Consumer-restricted carrier without `auto_cleanup` cannot be implicitly
            // discarded at scope exit.
            false
        }
    } else if !declaration.owns_linear_claim
        && let StructuralTypeShape::FixedArray { element, length } = declaration.shape
        && length.literal().is_some()
    {
        prepare_disposition(types, module, element, rows, state)?
    } else if declaration.multiplicity == terminal_psi::StructuralMultiplicity::Linear
        || declaration.owns_linear_claim
    {
        false
    } else if matches!(declaration.shape, StructuralTypeShape::TypeParameter) {
        // An affine or `[copy]` type parameter permits discarding a value of
        // its type (ownership.md: "Move at most once; discard through eligible
        // cleanup", "Copy and discard"). `[linear]` parameters are already
        // refused above, and each specialization still checks its concrete type.
        true
    } else if declaration.no_code_affine_cleanup && declaration.descriptor_cleanup {
        true
    } else if matches!(
        declaration.shape,
        StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
    ) {
        let mut complete = true;
        let mut nontrivial_child = false;
        for (_, field) in declaration.shape.fields_with_case() {
            if field.relevance.is_erased() {
                complete = false;
                break;
            }
            if let Some(child) = field.field_type.as_structural() {
                let child_raw = index(child.get())?;
                let child_declaration = types
                    .get(child_raw)
                    .ok_or(Error::malformed("disposition child is outside the catalog"))?;
                nontrivial_child |= child_declaration.nominal_cleanup.is_some()
                    || !child_declaration.no_code_affine_cleanup
                    || !child_declaration.descriptor_cleanup;
                let child_ok = match rows.get(child_raw).copied().flatten() {
                    Some(answer) => answer,
                    None => prepare_disposition(types, module, child, rows, state)?,
                };
                if !child_ok {
                    complete = false;
                    break;
                }
            }
        }
        complete && nontrivial_child
    } else {
        false
    };
    state[raw].visiting = false;
    state[raw].contains_nominal_cleanup = contains_nominal_cleanup;
    rows[raw] = Some(supported);
    Ok(supported)
}

pub(super) fn validate_type_permissions(types: &[StructuralTypeDeclaration]) -> Result<(), Error> {
    // A parent's permission cannot erase the custody of its represented
    // children. Check direct dependencies once; no recursive rescanning is
    // needed because every declaration in the dense catalog is visited.
    for (slot, declaration) in types.iter().enumerate() {
        if index(declaration.id.get())? != slot {
            return Err(Error::malformed("types are not in dense identity order"));
        }
        let field_children = declaration
            .shape
            .direct_fields()
            .unwrap_or(&[])
            .iter()
            .chain(
                declaration
                    .shape
                    .sum_cases()
                    .unwrap_or(&[])
                    .iter()
                    .flat_map(|case| &case.fields),
            )
            .filter_map(|field| match field.field_type {
                terminal_psi::StructuralFieldType::Structural(child) => Some(child),
                _ => None,
            });
        let element_child = match declaration.shape {
            terminal_psi::StructuralTypeShape::FixedArray { element, .. } => Some(element),
            _ => None,
        };
        for child in field_children.chain(element_child) {
            let child = types
                .get(index(child.get())?)
                .ok_or(Error::malformed("nested type is outside the catalog"))?;
            if declaration.is_copyable() && !child.is_copyable()
                || declaration.no_code_affine_cleanup
                    && (!child.no_code_affine_cleanup
                        || child.multiplicity == terminal_psi::StructuralMultiplicity::Linear)
                || declaration.descriptor_cleanup && !child.descriptor_cleanup
            {
                return Err(Error::malformed(
                    "parent type permissions erase a nested ownership obligation",
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn analyze(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
    bound_output: bool,
    walks: Option<&MachineAffine<'_>>,
    reference_candidates: Option<&crate::reference_ends::Candidates>,
    claim_mode: Option<claims::Mode>,
) -> Result<Plan, Error> {
    let body = walks.map_or(BodyView::Blocks(&machine.blocks), |walks| walks.body);
    analyze_body(
        machine,
        body,
        types,
        bound_output,
        walks,
        reference_candidates,
        claim_mode,
    )
}

pub(super) fn analyze_body(
    machine: &TerminalMachine,
    body: BodyView<'_>,
    types: &[StructuralTypeDeclaration],
    bound_output: bool,
    walks: Option<&MachineAffine<'_>>,
    reference_candidates: Option<&crate::reference_ends::Candidates>,
    claim_mode: Option<claims::Mode>,
) -> Result<Plan, Error> {
    let module_bodies = walks.map_or(ModuleBodies::Blocks, |walks| walks.module_bodies);
    walk::walk_with_publication_body(
        machine,
        body,
        module_bodies,
        types,
        bound_output,
        walks,
        reference_candidates,
        claim_mode,
        false,
    )
    .map(|walked| walked.plan)
}

#[cfg(test)]
mod target_sum_disposition_tests {
    use super::{DispositionState, prepare_disposition};
    use semantic_vocabulary::{StructuralCaseId, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        BindingRelevance, LayoutApplicationId, StructuralCaseDeclaration,
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralSumStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    fn decl(
        id: u64,
        multiplicity: StructuralMultiplicity,
        no_code_affine_cleanup: bool,
        descriptor_cleanup: bool,
        shape: StructuralTypeShape,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity,
            no_code_affine_cleanup,
            descriptor_cleanup,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn prepare_disposition_handles_target_sum_with_nontrivial_disposable_and_linear_children() {
        let disposable_child = decl(
            1,
            StructuralMultiplicity::Affine,
            false,
            false,
            StructuralTypeShape::TypeParameter,
        );
        let linear_child = decl(
            2,
            StructuralMultiplicity::Linear,
            false,
            false,
            StructuralTypeShape::TypeParameter,
        );
        let field = |id, child, erased| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            relevance: if erased {
                BindingRelevance::Erased
            } else {
                BindingRelevance::Relevant
            },
            field_type: StructuralFieldType::Structural(StructuralTypeId::new(child).unwrap()),
            storage: None,
        };
        let target_sum = |id, child, erased| {
            decl(
                id,
                StructuralMultiplicity::Affine,
                false,
                false,
                StructuralTypeShape::TargetSum {
                    storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                    fields: Vec::new(),
                    cases: vec![StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(10),
                        fields: vec![field(1, child, erased)],
                    }],
                },
            )
        };
        let types = [
            disposable_child,
            linear_child,
            target_sum(3, 1, false),
            target_sum(4, 2, false),
            target_sum(5, 1, true),
        ];
        let mut rows = vec![None; types.len()];
        let mut state = vec![DispositionState::default(); types.len()];
        assert!(
            prepare_disposition(
                &types,
                None,
                StructuralTypeId::new(3).unwrap(),
                &mut rows,
                &mut state,
            )
            .unwrap()
        );
        assert!(
            !prepare_disposition(
                &types,
                None,
                StructuralTypeId::new(4).unwrap(),
                &mut rows,
                &mut state,
            )
            .unwrap()
        );
        assert!(
            !prepare_disposition(
                &types,
                None,
                StructuralTypeId::new(5).unwrap(),
                &mut rows,
                &mut state,
            )
            .unwrap()
        );
    }

    #[test]
    fn shared_dispositions_caches_acyclic_and_falls_back_on_cycles() {
        use super::SharedDispositions;
        use terminal_psi::StructuralRecordStorage;

        let field = |id, child| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(StructuralTypeId::new(child).unwrap()),
            storage: None,
        };
        let types = [
            decl(
                1,
                StructuralMultiplicity::Affine,
                false,
                false,
                StructuralTypeShape::TypeParameter,
            ),
            decl(
                2,
                StructuralMultiplicity::Linear,
                false,
                false,
                StructuralTypeShape::TypeParameter,
            ),
            decl(
                3,
                StructuralMultiplicity::Affine,
                false,
                false,
                StructuralTypeShape::TargetSum {
                    storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                    fields: Vec::new(),
                    cases: vec![StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(10),
                        fields: vec![field(1, 1)],
                    }],
                },
            ),
            // Self-referential record cycle: `ensure_acyclic` must fall back (`Ok(false)`).
            decl(
                4,
                StructuralMultiplicity::Affine,
                false,
                false,
                StructuralTypeShape::Record {
                    fields: vec![field(1, 4)],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
        ];

        let shared = SharedDispositions::new(types.len());
        assert!(
            shared
                .ensure_acyclic(&types, None, StructuralTypeId::new(3).unwrap())
                .unwrap()
        );
        // Acyclic result is published into `shared` and reused on subsequent queries.
        assert_eq!(shared.get(2), Some(true));
        assert!(
            shared
                .ensure_acyclic(&types, None, StructuralTypeId::new(3).unwrap())
                .unwrap()
        );
        // Linear type caches as `false`.
        assert!(
            shared
                .ensure_acyclic(&types, None, StructuralTypeId::new(2).unwrap())
                .unwrap()
        );
        assert_eq!(shared.get(1), Some(false));
        // Cyclic type returns `Ok(false)` to signal local fallback without poisoning shared entries.
        assert!(
            !shared
                .ensure_acyclic(&types, None, StructuralTypeId::new(4).unwrap())
                .unwrap()
        );
        assert_eq!(shared.get(3), None);
        assert_eq!(shared.get(2), Some(true));
        // Out-of-catalog type fails closed.
        assert!(
            shared
                .ensure_acyclic(&types, None, StructuralTypeId::new(99).unwrap())
                .is_err()
        );
    }
}
