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
    if carried.is_empty() {
        return Ok(());
    }
    if carried.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err("carried permission bindings are not strictly ordered");
    }
    for block in &machine.blocks {
        for (_, target, arguments) in block.terminator.successor_edge_transfers() {
            let target = machine
                .blocks
                .binary_search_by_key(&target, |block| block.id)
                .ok()
                .map(|index| &machine.blocks[index])
                .ok_or("a structural successor names an absent block")?;
            if arguments.len() != target.structural_parameters.len() {
                return Err("a structural successor has no complete argument roster");
            }
            if target.structural_parameters.is_empty() {
                continue;
            }
            for (argument, parameter) in arguments.iter().zip(&target.structural_parameters) {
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

/// Sparse per-machine disposition table avoiding `types.len()` zero-fill
/// allocations on every machine walk. Small closures stay inline in a `Vec`;
/// larger closures promote to an open-addressed `FlatFnvMap`.
pub(super) enum DispositionTable {
    #[cfg(test)]
    Dense(Vec<Option<bool>>),
    Inline(Vec<(usize, DispositionEntry)>),
    Mapped(arena::FlatFnvMap<usize, DispositionEntry>),
}

impl Default for DispositionTable {
    fn default() -> Self {
        Self::Inline(Vec::new())
    }
}

impl DispositionTable {
    const INLINE_LIMIT: usize = 32;

    #[inline]
    pub(super) fn get(&self, raw: usize) -> Option<bool> {
        match self {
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
        self.entry(raw)
            .is_some_and(|entry| entry.state.contains_nominal_cleanup)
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
            Self::Mapped(_) => unreachable!("test helper uses dense table"),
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
            Self::Inline(_) | Self::Mapped(_) => unreachable!("test helper uses dense table"),
        }
    }
}

pub(super) fn prepare_disposition_sparse(
    types: &[StructuralTypeDeclaration],
    module: Option<&terminal_psi::TerminalModule>,
    type_id: StructuralTypeId,
    table: &mut DispositionTable,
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
            prepare_disposition_sparse(types, module, child, table)?;
            contains_nominal_cleanup |= table.contains_nominal_cleanup(index(child.get())?);
        }
    }
    if let terminal_psi::StructuralTypeShape::FixedArray { element, .. } = declaration.shape {
        prepare_disposition_sparse(types, module, element, table)?;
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
        prepare_disposition_sparse(types, module, element, table)?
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
                    None => prepare_disposition_sparse(types, module, child, table)?,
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
    walk(
        machine,
        types,
        bound_output,
        walks,
        reference_candidates,
        claim_mode,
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
}
