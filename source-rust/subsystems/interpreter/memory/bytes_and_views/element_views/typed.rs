// Cross-element-type `ElementView` backing (`TypedElementView`) that reinterprets matching scalar leaves between compatible element layouts.

use super::{CollectionStorage, ElementView, ElementViewBacking, ElementViewHome};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{TerminalScalarValue, TerminalStructuralValue};
use crate::engine::execution::TerminalExecution;
use semantic_vocabulary::{ScalarType, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralArgument, StructuralPathSegment};
use terminal_semantics::{
    ElementRepresentationLeaf, ElementRepresentationRelation, ScalarRepresentationViewPair,
    ScalarViewValue, scalar_reference_view_value,
};

pub(crate) struct TypedElementView {
    collection: Option<TerminalStructuralValue>, // Present when the source collection is a live structural value rather than a direct frame scalar array.
    home: Option<ElementViewHome>, // Direct primitive-storage shortcut when available.
    pub(crate) relation: ElementRepresentationRelation, // Verified bijection between source and target element scalar leaves.
}

impl TypedElementView {
    pub(crate) fn retain_storage(
        &self,
        retained: &mut crate::storage::structural_storage::RetainedStorage,
    ) {
        if let Some(home) = &self.home {
            retained.primitive_home(home.storage);
        }
    }

    fn selected<'a>(
        &'a self,
        view: &ElementView,
        index: usize,
        path: &[StructuralPathSegment],
        scalar: ScalarType,
    ) -> Result<
        (
            usize,
            &'a ElementRepresentationLeaf,
            &'a ElementRepresentationLeaf,
        ),
        TerminalInterpretError,
    > {
        if index >= view.len() {
            return Err(malformed());
        }
        let position = view.window.start.checked_add(index).ok_or(malformed())?;
        let mut matching = self
            .relation
            .source_layout
            .leaves
            .iter()
            .zip(&self.relation.target_layout.leaves)
            .filter(|(_, target)| target.scalar_type == scalar && target.path == path);
        // Require a unique matching target leaf so ambiguous layouts fail closed.
        let (Some((source, target)), None) = (matching.next(), matching.next()) else {
            return Err(malformed());
        };
        Ok((position, source, target))
    }
}

fn checked_value(value: &TerminalScalarValue, leaf: &ElementRepresentationLeaf) -> bool {
    value.scalar_type() == leaf.scalar_type && crate::engine::scalar_operations::terminal_scalar_belongs_to_type(value)
&& !leaf.bounds.is_some_and(|bounds| !matches!(value, TerminalScalarValue::Integer { value, .. } if bounds.contains(*value)))
}

fn reinterpret(
    value: TerminalScalarValue,
    target: ScalarType,
    apply: impl FnOnce(ScalarRepresentationViewPair, ScalarViewValue) -> Option<ScalarViewValue>,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    if value.scalar_type() == target {
        return Ok(value);
    }
    let input = crate::boundary::values::scalar_view_value(&value)?;
    let output = scalar_reference_view_value(value.scalar_type(), target, input)
        .or_else(|| {
            apply(
                ScalarRepresentationViewPair::classify(value.scalar_type(), target)?,
                input,
            )
        })
        .ok_or(malformed())?;
    crate::boundary::values::scalar_from_view(target, output)
}

impl TerminalExecution<'_> {
    pub(crate) fn typed_element_view(
        &self,
        source: &StructuralArgument,
        source_element: StructuralTypeId,
        target_element: StructuralTypeId,
    ) -> Result<TypedElementView, TerminalInterpretError> {
        let relation = terminal_semantics::element_representation_relation(
            self.structural_types(),
            source_element,
            target_element,
            source.access,
        )
        .ok_or(malformed())?;
        let CollectionStorage {
            collection, home, ..
        } = self.element_collection_storage(source)?;
        Ok(TypedElementView {
            collection,
            home,
            relation,
        })
    }

    pub(crate) fn read_typed_element(
        &self,
        view: &ElementView,
        index: usize,
        path: &[StructuralPathSegment],
        expected: ScalarType,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        if !crate::storage::reference::access_covers(view.access(), StructuralAccess::SharedBorrow)
        {
            return Err(malformed());
        }
        let ElementViewBacking::Typed(typed) = &view.backing else {
            return Err(malformed());
        };
        let (position, source, target) = typed.selected(view, index, path, expected)?;
        let value = if let Some((field, stored_type)) = self.element_scalar_field(
            typed.collection.as_ref(),
            position,
            &source.path,
            source.scalar_type,
            StructuralAccess::SharedBorrow,
        )? {
            let value = self.scalar_field_contents(&field)?.ok_or(malformed())?;
            if value.scalar_type() != stored_type {
                return Err(malformed());
            }
            if stored_type == source.scalar_type {
                value
            } else {
                crate::storage::primitive_storage::scalar_reference_observation(
                    value,
                    source.scalar_type,
                )?
            }
        } else {
            if let Some(home) = &typed.home {
                let source_path = home.selected_path(position, &source.path)?;
                self.read_primitive_home(home.storage, &source_path, source.scalar_type)?
            } else {
                let (storage, logical, shared) = self.resident_element_storage(
                    typed.collection.as_ref().ok_or(malformed())?,
                    position,
                    &source.path,
                    source.scalar_type,
                    true,
                )?;
                self.read_primitive_storage(
                    view.diagnostic_source,
                    storage,
                    logical,
                    source.scalar_type,
                    shared,
                )?
            }
        };
        if !checked_value(&value, source) {
            return Err(malformed());
        }
        let result = reinterpret(
            value,
            target.scalar_type,
            ScalarRepresentationViewPair::view,
        )?;
        if !checked_value(&result, target) {
            return Err(malformed());
        }
        Ok(result)
    }

    pub(crate) fn write_typed_element(
        &mut self,
        view: &ElementView,
        index: usize,
        path: &[StructuralPathSegment],
        value: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        if view.access != StructuralAccess::MutableBorrow {
            return Err(malformed());
        }
        let ElementViewBacking::Typed(typed) = &view.backing else {
            return Err(malformed());
        };
        let (position, source, target) = typed.selected(view, index, path, value.scalar_type())?;
        // Validate the incoming value against target leaf bounds, reinterpret to the source scalar type,
        // and re-check source leaf bounds before touching backing storage.
        if !checked_value(&value, target) {
            return Err(malformed());
        }
        let value = reinterpret(
            value,
            source.scalar_type,
            ScalarRepresentationViewPair::view_exact,
        )?;
        if !checked_value(&value, source) {
            return Err(malformed());
        }
        if let Some((field, stored_type)) = self.element_scalar_field(
            typed.collection.as_ref(),
            position,
            &source.path,
            source.scalar_type,
            StructuralAccess::MutableBorrow,
        )? {
            if stored_type != source.scalar_type {
                return Err(malformed());
            }
            self.require_guest_storage_mutation(&field.parent)?;
            let stored = self.scalar_field_cell_mut(&field)?.ok_or(malformed())?;
            if !checked_value(&stored.read()?, source) {
                return Err(malformed());
            }
            stored.write(value)?;
            self.invalidate_stored_provenance(&field.parent);
            Ok(())
        } else {
            if let Some(home) = &typed.home {
                let source_path = home.selected_path(position, &source.path)?;
                self.store_primitive_home(home.storage, &source_path, value)
            } else {
                let (storage, logical, _) = self.resident_element_storage(
                    typed.collection.as_ref().ok_or(malformed())?,
                    position,
                    &source.path,
                    source.scalar_type,
                    false,
                )?;
                self.store_primitive_storage(view.diagnostic_source, storage, logical, value)
            }
        }
    }
}
