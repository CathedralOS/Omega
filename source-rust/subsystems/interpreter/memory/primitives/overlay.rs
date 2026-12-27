// Binds overlaid scalar fields in a record to a shared bit-vector backing so writes through one field are visible through overlapping sibling fields, while copied records get a fresh backing.

use super::primitive_storage::encoding::{decode, encode, encoded_bit_width};
use super::scalar_storage::{
    ScalarBackingInner, ScalarCell, ScalarStorageRows, TerminalScalarBackingHandle,
};
use crate::TerminalEffectRejection;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralScalarRuntimeField, TerminalScalarValue};
use psi_target_layouts::OverlayField;
use std::{cell::RefCell, rc::Rc};

#[derive(Debug)]
pub(crate) struct OverlayScalar {
    field: OverlayField,
    bits: Rc<RefCell<Vec<bool>>>, // Shared across every field in one overlay group; indexed by `field.bits`.
}

impl OverlayScalar {
    pub(crate) fn read(&self) -> Result<TerminalScalarValue, TerminalEffectRejection> {
        let expected_bits = encoded_bit_width(self.field.scalar)
            .map(usize::from)
            .ok_or_else(|| TerminalEffectRejection::new("invalid overlay field representation"))?;
        if self.field.bits.len() != expected_bits {
            return Err(TerminalEffectRejection::new(
                "invalid overlay field representation",
            ));
        }
        let bits = self.bits.borrow();
        let mut value = 0_u128;
        for (bit_index, &bit) in self.field.bits.iter().enumerate() {
            let Some(&stored_bit) = bits.get(bit) else {
                return Err(TerminalEffectRejection::new(
                    "invalid overlay field representation",
                ));
            };
            value |= u128::from(stored_bit) << bit_index;
        }
        decode(self.field.scalar, value)
            .map_err(|_| TerminalEffectRejection::new("invalid overlay field representation"))
    }

    pub(crate) fn write(&self, value: TerminalScalarValue) -> Result<(), TerminalEffectRejection> {
        let expected_bits = encoded_bit_width(self.field.scalar)
            .map(usize::from)
            .ok_or_else(|| TerminalEffectRejection::new("invalid overlay field write"))?;
        if self.field.bits.len() != expected_bits {
            return Err(TerminalEffectRejection::new("invalid overlay field write"));
        }
        let value = encode(self.field.scalar, value)
            .map_err(|_| TerminalEffectRejection::new("invalid overlay field write"))?;
        let mut bits = self.bits.borrow_mut();
        if self.field.bits.iter().any(|&bit| bit >= bits.len()) {
            return Err(TerminalEffectRejection::new("invalid overlay field write"));
        }
        for (bit_index, &bit) in self.field.bits.iter().enumerate() {
            bits[bit] = (value >> bit_index) & 1 != 0;
        }
        Ok(())
    }
}

impl ScalarStorageRows<StructuralScalarRuntimeField> {
    pub(crate) fn bind_overlay_subtree(
        &mut self,
        execution: &crate::engine::execution::TerminalExecution,
        root: &crate::TerminalStructuralValue,
    ) -> Result<(), TerminalInterpretError> {
        if self.is_empty() {
            return Ok(());
        }
        let Some(layouts) = execution
            .program
            .target_layouts
            .as_ref()
            .map(|layouts| &layouts.overlay_fields)
            .filter(|fields| !fields.is_empty())
        else {
            return Ok(());
        };
        let root_place = crate::boundary::values::StructuralRuntimePlace {
            opaque_identity: root.opaque_identity,
            path: root.path.clone(),
        };
        let mut groups = Vec::new();
        for (cell, _) in crate::storage::structural_storage::cells(self, &root_place) {
            let path = &cell.parent.path[root.path.len()..];
            let parent = crate::engine::custody::resolve_structural_path_type(
                &execution.structural_types(),
                root.structural_type,
                path,
            )?;
            if let Some(first) = layouts
                .group(parent, cell.field)
                .and_then(|group| group.first())
            {
                groups.push((
                    parent,
                    StructuralScalarRuntimeField::member(cell.parent.clone(), first.field),
                ));
            }
        }
        if groups.len() > 1 {
            if !groups.is_sorted() {
                groups.sort_unstable();
            }
            groups.dedup();
        }
        for (parent, key) in groups {
            self.bind_overlay_group(&key, layouts.group(parent, key.field).ok_or(malformed())?)?;
        }
        Ok(())
    }

    pub(crate) fn bind_overlay_group(
        &mut self,
        key: &StructuralScalarRuntimeField,
        group: &[OverlayField],
    ) -> Result<(), TerminalInterpretError> {
        let mut coordinates = Vec::with_capacity(group.len());
        let mut inherited = None;
        for field in group {
            let expected_bits = usize::from(encoded_bit_width(field.scalar).ok_or(malformed())?);
            if field.bits.len() != expected_bits {
                return Err(malformed());
            }
            let cell = StructuralScalarRuntimeField::member(key.parent.clone(), field.field);
            let value = self.get(&cell).ok_or(malformed())?;
            if let ScalarCell::Resident { backing, .. } = value {
                let ScalarBackingInner::Overlay(view) = backing.inner() else {
                    return Err(malformed());
                };
                if view.field != *field
                    || inherited
                        .as_ref()
                        .is_some_and(|prior| !Rc::ptr_eq(prior, &view.bits))
                {
                    return Err(malformed());
                }
                inherited = Some(view.bits.clone());
            }
            coordinates.push((cell, field, encode(field.scalar, value.read()?)?));
        }
        let extent = group
            .iter()
            .flat_map(|field| field.bits.iter())
            .max()
            .and_then(|bit_index| bit_index.checked_add(1))
            .ok_or(malformed())?;
        // Verify every field in the group agrees on all overlapping bits before
        // promoting any local cell, so contradictory initializers fail closed.
        let mut initialized = vec![false; extent];
        let mut bits = vec![false; extent];
        let mut seen_by_field = vec![0usize; extent];
        for (field_ordinal, (_, field, value)) in coordinates.iter().enumerate() {
            let field_stamp = field_ordinal + 1;
            for (bit_index, &bit) in field.bits.iter().enumerate() {
                if seen_by_field[bit] == field_stamp {
                    return Err(malformed());
                }
                seen_by_field[bit] = field_stamp;
                let next = (*value >> bit_index) & 1 != 0;
                if initialized[bit] && bits[bit] != next {
                    return Err(TerminalInterpretError::StructuralContentsResultInvalid {
                        reason: "requested overlay field values disagree on shared bits",
                    });
                }
                initialized[bit] = true;
                bits[bit] = next;
            }
        }
        let backing = match inherited {
            Some(backing) if *backing.borrow() != bits => return Err(malformed()),
            Some(backing) => backing,
            None => Rc::new(RefCell::new(bits)),
        };
        for (cell, field, _) in coordinates {
            let value = self.get_mut(&cell).ok_or(malformed())?;
            if matches!(value, ScalarCell::Local(_)) {
                *value = ScalarCell::Resident {
                    scalar_type: field.scalar,
                    backing: TerminalScalarBackingHandle::overlay(OverlayScalar {
                        field: field.clone(),
                        bits: backing.clone(),
                    }),
                };
            }
        }
        Ok(())
    }
}

impl ScalarCell {
    pub(crate) fn overlay_field(&self) -> Option<&OverlayField> {
        let Self::Resident { backing, .. } = self else {
            return None;
        };
        match backing.inner() {
            ScalarBackingInner::Overlay(view) => Some(&view.field),
            ScalarBackingInner::GuestHome(_)
            | ScalarBackingInner::ComponentView(_)
            | ScalarBackingInner::CheckedReference(_)
            | ScalarBackingInner::Invocation(_)
            | ScalarBackingInner::External(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::values::StructuralRuntimePlace;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, ScalarType, StructuralFieldId, StructuralTypeId,
    };
    use std::sync::Arc;

    #[test]
    fn overlay_group_rejects_mismatched_width_duplicate_field_bits_and_oob_backing() {
        let record = StructuralTypeId::new(1).unwrap();
        let field_a = StructuralFieldId::new(1).unwrap();
        let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let u8_scalar = ScalarType::Integer(u8_type);
        let parent = StructuralRuntimePlace {
            opaque_identity: 1,
            path: Vec::new(),
        };
        let key = StructuralScalarRuntimeField::member(parent, field_a);

        let mut rows = ScalarStorageRows::new(None);
        rows.insert(
            key.clone(),
            TerminalScalarValue::Integer {
                scalar_type: u8_type,
                value: IntegerValue::Unsigned(0x3c),
            },
        )
        .unwrap();

        let wrong_width = [OverlayField {
            record,
            field: field_a,
            scalar: u8_scalar,
            bits: Arc::from([0, 1, 2, 3]),
        }];
        assert!(rows.bind_overlay_group(&key, &wrong_width).is_err());

        let duplicate_bit = [OverlayField {
            record,
            field: field_a,
            scalar: u8_scalar,
            bits: Arc::from([0, 1, 2, 3, 4, 5, 6, 0]),
        }];
        assert!(rows.bind_overlay_group(&key, &duplicate_bit).is_err());

        let valid = [OverlayField {
            record,
            field: field_a,
            scalar: u8_scalar,
            bits: Arc::from([0, 1, 2, 3, 4, 5, 6, 7]),
        }];
        assert!(rows.bind_overlay_group(&key, &valid).is_ok());

        let oob_scalar = OverlayScalar {
            field: OverlayField {
                record,
                field: field_a,
                scalar: u8_scalar,
                bits: Arc::from([0, 1, 2, 3, 4, 5, 6, 8]),
            },
            bits: Rc::new(RefCell::new(vec![false; 8])),
        };
        assert!(oob_scalar.read().is_err());
        assert!(
            oob_scalar
                .write(TerminalScalarValue::Integer {
                    scalar_type: u8_type,
                    value: IntegerValue::Unsigned(1),
                })
                .is_err()
        );
    }
}
