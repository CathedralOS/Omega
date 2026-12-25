// Tracks implicit initialization state for zero-leaf empty scalar arrays and
// bulk-zeroed element subtrees without materializing per-element rows.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::structural_inputs::byte_arrays::byte_array_length;
use crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage;
use crate::boundary::values::StructuralRuntimePlace;
use crate::embedding::program::ProgramDeclarations;
use crate::engine::custody::fixed_index_step;
use crate::storage::runtime_rows::RuntimeRows;
use build_model::accounting::EvaluationInvocationAccount;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape};

#[derive(Clone, Copy, PartialEq, Eq)]
enum InitialValue {
    EmptyArray,
    ZeroedElements,
}

#[derive(Clone, Copy)]
pub(crate) struct ArrayInitializationState {
    pub(crate) structural_type: StructuralTypeId,
    initialized: bool, // False marks a retired sub-range (hole) punched inside an initialized ancestor.
    value: InitialValue,
}

impl ArrayInitializationState {
    fn project(
        &self,
        types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
        path: &[StructuralPathSegment],
    ) -> Result<Option<StructuralTypeId>, TerminalInterpretError> {
        match self.value {
            InitialValue::EmptyArray => select(types, self.structural_type, path).map(Some),
            InitialValue::ZeroedElements => {
                for (index, step) in path.iter().enumerate() {
                    match step {
                        StructuralPathSegment::Field(_) | StructuralPathSegment::FixedIndex(_) => {}
                        StructuralPathSegment::Case(case) => {
                            let owner = crate::engine::custody::resolve_structural_path_type(
                                types,
                                self.structural_type,
                                &path[..index],
                            )?;
                            let declaration = types.get(&owner).ok_or_else(malformed)?;
                            if declaration
                                .shape
                                .zero_case()
                                .map(|(selected, _)| selected.id)
                                != Some(*case)
                            {
                                return Ok(None);
                            }
                        }
                        StructuralPathSegment::AllElements
                        | StructuralPathSegment::FixedRange { .. }
                        | StructuralPathSegment::RuntimeIndex { .. }
                        | StructuralPathSegment::RepresentationView { .. }
                        | StructuralPathSegment::Referent => return Ok(None),
                    }
                }
                crate::engine::custody::resolve_structural_path_type(
                    types,
                    self.structural_type,
                    path,
                )
                .map(Some)
            }
        }
    }
}

use crate::boundary::structural_inputs::case_membership::{CaseSelections, StructuralCaseContents};

pub(crate) struct ArrayCases<'a> {
    written: &'a RuntimeRows<StructuralRuntimePlace, StructuralCaseContents>,
    initialization: &'a ArrayInitialization,
}

impl CaseSelections for ArrayCases<'_> {
    fn selected(
        &self,
        types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
        home: &StructuralRuntimePlace,
    ) -> Option<StructuralCaseContents> {
        self.written
            .get(home)
            .copied()
            .or_else(|| self.initialization.zero_case(types, home))
    }

    fn selected_by(
        &self,
        types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
        opaque_identity: u64,
        path: &[StructuralPathSegment],
    ) -> Option<StructuralCaseContents> {
        self.written
            .get_by(|existing| {
                crate::storage::flat_ordered_map::cmp_runtime_place(existing, opaque_identity, path)
            })
            .copied()
            .or_else(|| {
                if self.initialization.rows.is_empty() {
                    None
                } else {
                    self.initialization.zero_case(
                        types,
                        &StructuralRuntimePlace {
                            opaque_identity,
                            path: path.to_vec(),
                        },
                    )
                }
            })
    }
}

pub(crate) struct ArrayRetirement {
    root: StructuralRuntimePlace,
    vacancy: RuntimeRows<StructuralRuntimePlace, ArrayInitializationState>, // Pre-funded hole row to insert when retiring a child of an initialized ancestor.
}

impl ArrayRetirement {
    pub(crate) fn root(&self) -> &StructuralRuntimePlace {
        &self.root
    }
}

pub(crate) struct ArrayInitialization {
    pub(crate) rows: RuntimeRows<StructuralRuntimePlace, ArrayInitializationState>,
}

impl ArrayInitialization {
    #[inline]
    pub(crate) fn new_local(account: Option<&crate::storage::runtime_rows::LocalAccount>) -> Self {
        Self {
            rows: RuntimeRows::new_local(account),
        }
    }

    pub(crate) const fn new_detached() -> Self {
        Self {
            rows: RuntimeRows::new_detached(),
        }
    }

    #[inline]
    pub(crate) fn attach_account(&mut self, account: Option<&EvaluationInvocationAccount>) {
        self.rows.attach_account(account);
    }

    pub(crate) fn establish(
        &mut self,
        types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
        home: StructuralRuntimePlace,
        structural_type: StructuralTypeId,
    ) -> Result<(), TerminalInterpretError> {
        if !types
            .scalar_array_leaf_shape(structural_type)
            .is_some_and(|(_, count)| count == 0)
        {
            return Err(malformed());
        }
        crate::storage::structural_storage::prune_rows(&mut self.rows, &home);
        self.rows.insert(
            home,
            ArrayInitializationState {
                structural_type,
                initialized: true,
                value: InitialValue::EmptyArray,
            },
        )?;
        Ok(())
    }

    pub(crate) fn establish_zeroed_elements(
        &mut self,
        home: StructuralRuntimePlace,
        structural_type: StructuralTypeId,
    ) -> Result<(), TerminalInterpretError> {
        crate::storage::structural_storage::prune_rows(&mut self.rows, &home);
        self.rows.insert(
            home,
            ArrayInitializationState {
                structural_type,
                initialized: true,
                value: InitialValue::ZeroedElements,
            },
        )?;
        Ok(())
    }

    pub(crate) fn establish_zeroed_elements_funded(
        &mut self,
        home: StructuralRuntimePlace,
        structural_type: StructuralTypeId,
        budget: &mut Option<build_model::accounting::EvaluationStorageLease>,
    ) -> Result<(), TerminalInterpretError> {
        crate::storage::structural_storage::prune_rows(&mut self.rows, &home);
        self.rows.insert_funded(
            home,
            ArrayInitializationState {
                structural_type,
                initialized: true,
                value: InitialValue::ZeroedElements,
            },
            budget,
        )?;
        Ok(())
    }

    pub(crate) fn zero_element_type(
        &self,
        types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
        home: &StructuralRuntimePlace,
    ) -> Result<Option<StructuralTypeId>, TerminalInterpretError> {
        let Some((prefix, state)) = self.containing(home, false) else {
            return Ok(None);
        };
        if !state.initialized || state.value != InitialValue::ZeroedElements {
            return Ok(None);
        }
        state.project(types, &home.path[prefix..])
    }

    pub(crate) fn zero_byte_array(
        &self,
        types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
        home: &StructuralRuntimePlace,
    ) -> Result<Option<(StructuralTypeId, usize)>, TerminalInterpretError> {
        let Some(structural_type) = self.zero_element_type(types, home)? else {
            return Ok(None);
        };
        let Some(length) = byte_array_length(types, structural_type) else {
            return Ok(None);
        };
        if length == 0 {
            return Ok(None);
        }
        let length = usize::try_from(length).map_err(|_| malformed())?;
        Ok(Some((structural_type, length)))
    }

    pub(crate) fn zero_primitive(
        &self,
        types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
        home: &StructuralRuntimePlace,
    ) -> Result<Option<crate::TerminalScalarValue>, TerminalInterpretError> {
        if let Some((StructuralPathSegment::FixedIndex(_), parent_path)) = home.path.split_last() {
            let parent = StructuralRuntimePlace {
                opaque_identity: home.opaque_identity,
                path: parent_path.to_vec(),
            };
            if self.zero_byte_array(types, &parent)?.is_some() {
                return Ok(None);
            }
        }
        let Some(owner) = self.zero_element_type(types, home)? else {
            return Ok(None);
        };
        let declaration = types.get(&owner).ok_or_else(malformed)?;
        let scalar = match declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => scalar,
            StructuralTypeShape::AtomicCell(cell) => cell.scalar_type(),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::TypeParameter => return Ok(None),
        };
        crate::TerminalScalarValue::zero(scalar)
            .map(Some)
            .ok_or_else(malformed)
    }

    pub(crate) fn cases<'a>(
        &'a self,
        written: &'a RuntimeRows<StructuralRuntimePlace, StructuralCaseContents>,
    ) -> ArrayCases<'a> {
        ArrayCases {
            written,
            initialization: self,
        }
    }

    pub(crate) fn zero_case(
        &self,
        types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
        home: &StructuralRuntimePlace,
    ) -> Option<crate::boundary::structural_inputs::case_membership::StructuralCaseContents> {
        let structural_type = self.zero_element_type(types, home).ok()??;
        let shape = &types.get(&structural_type)?.shape;
        let (selected, _) = shape.zero_case()?;
        Some(
            crate::boundary::structural_inputs::case_membership::StructuralCaseContents {
                structural_type,
                case: selected.id,
            },
        )
    }

    pub(crate) fn zero_element_field(
        &self,
        types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
        written: &RuntimeRows<StructuralRuntimePlace, StructuralCaseContents>,
        key: &crate::boundary::values::StructuralScalarRuntimeField,
    ) -> Result<Option<semantic_vocabulary::ScalarType>, TerminalInterpretError> {
        use crate::boundary::values::StructuralFieldNamespace;
        let Some(owner) = self.zero_element_type(types, &key.parent)? else {
            return Ok(None);
        };
        match key.namespace {
            StructuralFieldNamespace::Member => Ok(
                crate::engine::custody::direct_scalar_field_type(types, owner, key.field),
            ),
            StructuralFieldNamespace::CasePayload => {
                let declaration = types.get(&owner).ok_or_else(malformed)?;
                let Some((selected, _)) = declaration.shape.zero_case() else {
                    return Ok(None);
                };
                if written.get(&key.parent).is_some_and(|stored| {
                    stored.structural_type != owner || stored.case != selected.id
                }) {
                    return Ok(None);
                }
                Ok(selected
                    .fields
                    .iter()
                    .find(|field| field.id == key.field && !field.relevance.is_erased())
                    .and_then(|field| field.field_type.scalar_type()))
            }
        }
    }

    pub(crate) fn reclaim_orphan_records(&mut self, roots: &mut crate::SortedIdSet<u64>) {
        // An empty-array marker anywhere in an allocation keeps the whole
        // identity live, including earlier zeroed siblings and other tables.
        use crate::storage::structural_storage::{identity_cells, retain_identities};
        retain_identities(&mut self.rows, |identity, rows| {
            if roots.contains(&identity) {
                return true;
            }
            if identity_cells(rows, identity)
                .any(|(_, state)| state.value == InitialValue::EmptyArray)
            {
                roots.insert(identity);
                return true;
            }
            false
        });
    }

    pub(crate) fn has_empty_array(&self, root: &StructuralRuntimePlace) -> bool {
        crate::storage::structural_storage::cells(&self.rows, root)
            .any(|(_, state)| state.value == InitialValue::EmptyArray)
    }

    pub(crate) fn has_zeroed_elements(&self, root: &StructuralRuntimePlace) -> bool {
        self.containing(root, false).is_some_and(|(_, state)| {
            state.initialized && state.value == InitialValue::ZeroedElements
        }) || crate::storage::structural_storage::cells(&self.rows, root)
            .any(|(_, state)| state.initialized && state.value == InitialValue::ZeroedElements)
    }

    pub(crate) fn is_uniform_zeroed_subtree(&self, root: &StructuralRuntimePlace) -> bool {
        self.containing(root, false).is_some_and(|(_, state)| {
            state.initialized && state.value == InitialValue::ZeroedElements
        }) && crate::storage::structural_storage::cells(&self.rows, root)
            .all(|(_, state)| state.initialized && state.value == InitialValue::ZeroedElements)
    }

    fn containing(
        &self,
        home: &StructuralRuntimePlace,
        strict: bool,
    ) -> Option<(usize, &ArrayInitializationState)> {
        if self.rows.is_empty() {
            return None;
        }
        if !strict && let Some(state) = self.rows.get(home) {
            return Some((home.path.len(), state));
        }
        if home.path.is_empty() {
            return None;
        }
        let mut prefix = StructuralRuntimePlace {
            opaque_identity: home.opaque_identity,
            path: home.path[..home.path.len() - 1].to_vec(),
        };
        loop {
            if let Some(state) = self.rows.get(&prefix) {
                return Some((prefix.path.len(), state));
            }
            prefix.path.pop()?;
        }
    }

    pub(crate) fn initialized(
        &self,
        types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
        bytes: &RuntimeRows<StructuralRuntimePlace, StructuralByteArrayStorage>,
        home: &StructuralRuntimePlace,
        structural_type: StructuralTypeId,
    ) -> Result<bool, TerminalInterpretError> {
        if !types
            .scalar_array_leaf_shape(structural_type)
            .is_some_and(|(_, count)| count == 0)
        {
            return Err(malformed());
        }
        let mut pending = vec![(home.clone(), structural_type)];
        while let Some((home, structural_type)) = pending.pop() {
            if let Some((prefix, state)) = self.containing(&home, false)
                && state.value == InitialValue::EmptyArray
            {
                if select(types, state.structural_type, &home.path[prefix..])? != structural_type {
                    return Err(malformed());
                }
                if state.initialized {
                    let mut previous: Option<&StructuralRuntimePlace> = None;
                    for (child, state) in
                        crate::storage::structural_storage::cells(&self.rows, &home)
                    {
                        if state.initialized
                            || previous.is_some_and(|parent| child.path.starts_with(&parent.path))
                        {
                            continue;
                        }
                        pending.push((child.clone(), state.structural_type));
                        previous = Some(child);
                    }
                    continue;
                }
            }
            if byte_array_length(types, structural_type) == Some(0)
                && bytes.get(&home).is_some_and(|view| view.len() == 0)
            {
                continue;
            }
            let StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } = types.declaration(&structural_type)?.shape
            else {
                return Err(malformed());
            };
            if length == 0 {
                return Ok(false);
            }
            let child_cells = crate::storage::structural_storage::cells(&self.rows, &home)
                .map(|(key, _)| key)
                .chain(crate::storage::structural_storage::cells(bytes, &home).map(|(key, _)| key));
            // Use a 64-bit bitmask when length <= 64 to avoid allocating and
            // sorting a `Vec<u64>` of child indices on small fixed arrays.
            if length <= 64 {
                let mut seen_mask = 0u64;
                for child in child_cells {
                    if let Some(StructuralPathSegment::FixedIndex(element_index)) =
                        child.path.get(home.path.len())
                    {
                        if *element_index >= length {
                            return Err(malformed());
                        }
                        seen_mask |= 1u64 << *element_index;
                    }
                }
                if u64::from(seen_mask.count_ones()) != length {
                    return Ok(false);
                }
                for element_index in 0..length {
                    let mut path = Vec::with_capacity(home.path.len() + 1);
                    path.extend_from_slice(&home.path);
                    path.push(StructuralPathSegment::FixedIndex(element_index));
                    pending.push((
                        StructuralRuntimePlace {
                            opaque_identity: home.opaque_identity,
                            path,
                        },
                        element,
                    ));
                }
                continue;
            }
            let mut indices = Vec::new();
            for child in child_cells {
                if let Some(StructuralPathSegment::FixedIndex(index)) =
                    child.path.get(home.path.len())
                {
                    if *index >= length {
                        return Err(malformed());
                    }
                    indices.push(*index);
                }
            }
            if indices.len() > 1 {
                if !indices.is_sorted() {
                    indices.sort_unstable();
                }
                indices.dedup();
            }
            if u64::try_from(indices.len()).ok() != Some(length) {
                return Ok(false);
            }
            for index in indices {
                let mut path = Vec::with_capacity(home.path.len() + 1);
                path.extend_from_slice(&home.path);
                path.push(StructuralPathSegment::FixedIndex(index));
                pending.push((
                    StructuralRuntimePlace {
                        opaque_identity: home.opaque_identity,
                        path,
                    },
                    element,
                ));
            }
        }
        Ok(true)
    }

    pub(crate) fn initialized_type(
        &self,
        types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
        bytes: &RuntimeRows<StructuralRuntimePlace, StructuralByteArrayStorage>,
        home: &StructuralRuntimePlace,
    ) -> Result<Option<StructuralTypeId>, TerminalInterpretError> {
        let Some((prefix, state)) = self.containing(home, false) else {
            return Ok(None);
        };
        if state.value == InitialValue::ZeroedElements {
            return Ok(None);
        }
        let selected = select(types, state.structural_type, &home.path[prefix..])?;
        Ok(self
            .initialized(types, bytes, home, selected)?
            .then_some(selected))
    }

    pub(crate) fn initialized_byte_array(
        &self,
        types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
        bytes: &RuntimeRows<StructuralRuntimePlace, StructuralByteArrayStorage>,
        home: &StructuralRuntimePlace,
    ) -> Result<bool, TerminalInterpretError> {
        Ok(self
            .initialized_type(types, bytes, home)?
            .is_some_and(|selected| byte_array_length(types, selected) == Some(0)))
    }

    pub(crate) fn stage_subtree(
        &mut self,
        types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
        original: &Self,
        bytes: &RuntimeRows<StructuralRuntimePlace, StructuralByteArrayStorage>,
        source: &StructuralRuntimePlace,
        destination: &StructuralRuntimePlace,
    ) -> Result<(), TerminalInterpretError> {
        if original.rows.is_empty() {
            return Ok(());
        }
        if let Some(owner) = original.zero_element_type(types, source)? {
            self.establish_zeroed_elements(destination.clone(), owner)?;
        }
        if let Some(structural_type) = original.initialized_type(types, bytes, source)? {
            self.establish(types, destination.clone(), structural_type)?;
        }
        for (home, state) in crate::storage::structural_storage::cells(&original.rows, source) {
            let suffix = &home.path[source.path.len()..];
            let mut path = Vec::with_capacity(destination.path.len() + suffix.len());
            path.extend_from_slice(&destination.path);
            path.extend_from_slice(suffix);
            self.rows.insert(
                StructuralRuntimePlace {
                    opaque_identity: destination.opaque_identity,
                    path,
                },
                *state,
            )?;
        }
        Ok(())
    }

    pub(crate) fn prepare_retirement(
        &self,
        types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
        account: Option<&EvaluationInvocationAccount>,
        root: &StructuralRuntimePlace,
    ) -> Result<ArrayRetirement, TerminalInterpretError> {
        let mut vacancy = RuntimeRows::new(account);
        if let Some((prefix, state)) = self.containing(root, true)
            && state.initialized
            && let Some(structural_type) = state.project(types, &root.path[prefix..])?
        {
            vacancy.insert(
                root.clone(),
                ArrayInitializationState {
                    structural_type,
                    initialized: false,
                    value: state.value,
                },
            )?;
        }
        self.rows.validate_append(&vacancy)?;
        Ok(ArrayRetirement {
            root: root.clone(),
            vacancy,
        })
    }

    pub(crate) fn retire(
        &mut self,
        mut retirement: ArrayRetirement,
    ) -> Result<(), TerminalInterpretError> {
        if !self.rows.is_empty() {
            crate::storage::structural_storage::prune_rows(&mut self.rows, &retirement.root);
        }
        if !retirement.vacancy.is_empty() {
            self.rows.append(&mut retirement.vacancy)?;
        }
        Ok(())
    }
}

fn select(
    types: &ProgramDeclarations<'_, StructuralTypeDeclaration>,
    mut structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Result<StructuralTypeId, TerminalInterpretError> {
    for segment in path {
        let (element, _, _) = fixed_index_step(types, structural_type, segment)?;
        structural_type = element;
    }
    if !types
        .scalar_array_leaf_shape(structural_type)
        .is_some_and(|(_, count)| count == 0)
    {
        return Err(malformed());
    }
    Ok(structural_type)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_marker_retains_earlier_zeroed_sibling_and_publishes_root() {
        let mut initialization = ArrayInitialization::new_local(None);
        let ty = StructuralTypeId::new(1).unwrap();
        let place = |opaque_identity, index| StructuralRuntimePlace {
            opaque_identity,
            path: vec![StructuralPathSegment::FixedIndex(index)],
        };
        for identity in [0, 7, 8, u64::MAX] {
            initialization
                .establish_zeroed_elements(place(identity, 0), ty)
                .unwrap();
        }
        initialization
            .rows
            .insert(
                place(7, 1),
                ArrayInitializationState {
                    structural_type: ty,
                    initialized: true,
                    value: InitialValue::EmptyArray,
                },
            )
            .unwrap();
        let mut roots = crate::SortedIdSet::from([8]);
        initialization.reclaim_orphan_records(&mut roots);
        assert_eq!(roots.as_slice(), &[7, 8]);
        assert_eq!(initialization.rows.len(), 3);
        for key in [place(7, 0), place(7, 1), place(8, 0)] {
            assert!(initialization.rows.contains_key(&key));
        }
    }
}
