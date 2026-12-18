// Binds overlaid scalar fields in a record to a shared bit-vector backing so writes through one field are visible through overlapping sibling fields, while copied records get a fresh backing.

use super::primitive_storage::encoding::{decode, encode};
use super::scalar_storage::{ScalarCell, ScalarStorageRows};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralScalarRuntimeField, TerminalScalarValue};
use crate::{TerminalEffectRejection, TerminalScalarBacking};
use psi_target_layouts::OverlayField;
use std::{cell::RefCell, rc::Rc};

#[derive(Debug)]
struct OverlayScalar {
    field: OverlayField,
    bits: Rc<RefCell<Vec<bool>>>, // Shared across every field in one overlay group; indexed by `field.bits`.
}

impl TerminalScalarBacking for OverlayScalar {
    fn read(&self) -> Result<TerminalScalarValue, TerminalEffectRejection> {
        let bits = self.bits.borrow();
        let value = self
            .field
            .bits
            .iter()
            .enumerate()
            .fold(0, |value, (i, &bit)| value | (u128::from(bits[bit]) << i));
        decode(self.field.scalar, value)
            .map_err(|_| TerminalEffectRejection::new("invalid overlay field representation"))
    }

    fn write(&self, value: TerminalScalarValue) -> Result<(), TerminalEffectRejection> {
        let value = encode(self.field.scalar, value)
            .map_err(|_| TerminalEffectRejection::new("invalid overlay field write"))?;
        let mut bits = self.bits.borrow_mut();
        for (i, &bit) in self.field.bits.iter().enumerate() {
            bits[bit] = (value >> i) & 1 != 0;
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
            if let Some(first) = layouts.group(parent, cell.field).and_then(|g| g.first()) {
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
            let cell = StructuralScalarRuntimeField::member(key.parent.clone(), field.field);
            let value = self.get(&cell).ok_or(malformed())?;
            if let ScalarCell::Resident { backing, .. } = value {
                let backing: &dyn std::any::Any = backing.as_ref();
                let view = backing.downcast_ref::<OverlayScalar>().ok_or(malformed())?;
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
            .and_then(|i| i.checked_add(1))
            .ok_or(malformed())?;
        // Verify every field in the group agrees on all overlapping bits before
        // promoting any local cell, so contradictory initializers fail closed.
        let mut initialized = vec![false; extent];
        let mut bits = vec![false; extent];
        for (_, field, value) in &coordinates {
            for (i, &bit) in field.bits.iter().enumerate() {
                let next = (*value >> i) & 1 != 0;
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
                    backing: Rc::new(OverlayScalar {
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
        let backing: &dyn std::any::Any = backing.as_ref();
        Some(&backing.downcast_ref::<OverlayScalar>()?.field)
    }
}
