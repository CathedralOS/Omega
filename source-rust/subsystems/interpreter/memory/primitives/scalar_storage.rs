// Defines `ScalarCell` (local value vs. resident `TerminalScalarBacking`), checked reference wrappers, and `ScalarStorageRows` with resident-preserving updates.

use crate::engine::scalar_operations::terminal_scalar_belongs_to_type;
use crate::storage::flat_ordered_map::FlatOrderedMap;
use crate::storage::runtime_rows::LocalAccount;
use crate::{
    boundary::effects::TerminalEffectRejection,
    boundary::errors::{TerminalInterpretError, malformed},
    boundary::values::TerminalScalarValue,
    storage::runtime_rows::RuntimeRows,
};
use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use semantic_vocabulary::ScalarType;
use std::rc::Rc;

pub(crate) use super::component_scalar_loans::{
    ScalarLoanAccess, ScalarLoanScope, is_guest_atomic_backing,
};

// The declaration owns validity on every observation of foreign storage;
// neither the initial snapshot nor the host's decoder can replace that check.
pub(crate) struct CheckedReferenceScalar {
    pub(crate) access: terminal_psi::StructuralAccess,
    pub(crate) backing: TerminalScalarBackingHandle,
    pub(crate) scalar: ScalarType,
    pub(crate) stored_scalar: ScalarType,
    pub(crate) restriction: Option<terminal_psi::StructuralFieldType>,
}
impl std::fmt::Debug for CheckedReferenceScalar {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("CheckedReferenceScalar")
            .field("scalar", &self.scalar)
            .finish_non_exhaustive()
    }
}
impl CheckedReferenceScalar {
    fn read(&self) -> Result<TerminalScalarValue, crate::TerminalEffectRejection> {
        let value = self.backing.read()?;
        self.validate(&value)?;
        Ok(value)
    }

    fn write(&self, value: TerminalScalarValue) -> Result<(), crate::TerminalEffectRejection> {
        if self.access != terminal_psi::StructuralAccess::MutableBorrow {
            return Err(crate::TerminalEffectRejection::new(
                "shared provider reference cannot be written",
            ));
        }
        self.validate(&value)?;
        self.backing.write(value)
    }

    fn validate(&self, value: &TerminalScalarValue) -> Result<(), crate::TerminalEffectRejection> {
        crate::storage::structural_storage::contents::validate_scalar_contents(
            self.scalar,
            self.restriction.as_ref(),
            self.stored_scalar,
            value.clone(),
            self.stored_scalar,
        )
        .map_err(crate::TerminalEffectRejection::new)
    }
}

/// An embedding can retain a scalar it lends for an invocation. Its contents
/// carry no program coordinates, so a checked continuation can keep the cell.
#[derive(Debug, Clone)]
pub struct TerminalInvocationScalar(std::sync::Arc<std::sync::Mutex<TerminalScalarValue>>);

impl TerminalInvocationScalar {
    /// Check the original cell lent by this invocation after guest reborrows.
    pub fn shares_storage(&self, backing: &TerminalScalarBackingHandle) -> bool {
        let mut current = backing.inner();
        // The interpreter wraps a resident result to enforce the declared
        // access and representation at every read/write. The checked view
        // keeps the same identity; callers continue using the view itself.
        loop {
            match current {
                ScalarBackingInner::CheckedReference(view) => current = view.backing.inner(),
                ScalarBackingInner::Invocation(other) => {
                    return std::sync::Arc::ptr_eq(&self.0, &other.0);
                }
                ScalarBackingInner::GuestHome(_)
                | ScalarBackingInner::ComponentView(_)
                | ScalarBackingInner::Overlay(_)
                | ScalarBackingInner::External(_) => return false,
            }
        }
    }

    pub fn new(value: TerminalScalarValue) -> Result<Self, TerminalEffectRejection> {
        if value.literal().is_none() || !terminal_scalar_belongs_to_type(&value) {
            return Err(TerminalEffectRejection::new(
                "invocation scalar requires a literal value",
            ));
        }
        Ok(Self(std::sync::Arc::new(std::sync::Mutex::new(value))))
    }
}

impl TerminalScalarBacking for TerminalInvocationScalar {
    fn read(&self) -> Result<TerminalScalarValue, TerminalEffectRejection> {
        self.0
            .lock()
            .map(|value| value.clone())
            .map_err(|_| TerminalEffectRejection::new("invocation scalar lock was poisoned"))
    }

    fn write(&self, value: TerminalScalarValue) -> Result<(), TerminalEffectRejection> {
        let mut cell = self
            .0
            .lock()
            .map_err(|_| TerminalEffectRejection::new("invocation scalar lock was poisoned"))?;
        if value.scalar_type() != cell.scalar_type()
            || value.literal().is_none()
            || !terminal_scalar_belongs_to_type(&value)
        {
            return Err(TerminalEffectRejection::new(
                "invocation scalar write changed its literal carrier",
            ));
        }
        *cell = value;
        Ok(())
    }
}

pub trait TerminalScalarBacking: std::fmt::Debug {
    fn read(&self) -> Result<TerminalScalarValue, TerminalEffectRejection>;
    fn write(&self, value: TerminalScalarValue) -> Result<(), TerminalEffectRejection>;
}

#[derive(Debug)]
pub(crate) enum ScalarBackingInner {
    GuestHome(super::component_scalar_loans::GuestScalarHome),
    ComponentView(super::component_scalar_loans::ComponentScalarView),
    CheckedReference(CheckedReferenceScalar),
    Overlay(super::overlay::OverlayScalar),
    Invocation(TerminalInvocationScalar),
    External(Rc<dyn TerminalScalarBacking>),
}

/// Thin shared handle over a resident scalar cell. Built-in interpreter and
/// invocation cells dispatch through a closed enum without `dyn Any` downcasts.
#[derive(Debug, Clone)]
pub struct TerminalScalarBackingHandle(Rc<ScalarBackingInner>);

impl TerminalScalarBackingHandle {
    pub fn external(backing: impl TerminalScalarBacking + 'static) -> Self {
        Self(Rc::new(ScalarBackingInner::External(Rc::new(backing))))
    }

    pub fn from_external_rc(backing: Rc<impl TerminalScalarBacking + 'static>) -> Self {
        Self(Rc::new(ScalarBackingInner::External(backing)))
    }

    pub fn invocation(scalar: TerminalInvocationScalar) -> Self {
        Self(Rc::new(ScalarBackingInner::Invocation(scalar)))
    }

    pub(crate) fn guest_home(home: super::component_scalar_loans::GuestScalarHome) -> Self {
        Self(Rc::new(ScalarBackingInner::GuestHome(home)))
    }

    pub(crate) fn component_view(view: super::component_scalar_loans::ComponentScalarView) -> Self {
        Self(Rc::new(ScalarBackingInner::ComponentView(view)))
    }

    pub(crate) fn checked_reference(view: CheckedReferenceScalar) -> Self {
        Self(Rc::new(ScalarBackingInner::CheckedReference(view)))
    }

    pub(crate) fn overlay(view: super::overlay::OverlayScalar) -> Self {
        Self(Rc::new(ScalarBackingInner::Overlay(view)))
    }

    pub(crate) fn inner(&self) -> &ScalarBackingInner {
        self.0.as_ref()
    }

    pub fn read(&self) -> Result<TerminalScalarValue, TerminalEffectRejection> {
        match self.0.as_ref() {
            ScalarBackingInner::GuestHome(home) => home.read(),
            ScalarBackingInner::ComponentView(view) => view.read(),
            ScalarBackingInner::CheckedReference(view) => view.read(),
            ScalarBackingInner::Overlay(view) => view.read(),
            ScalarBackingInner::Invocation(cell) => cell.read(),
            ScalarBackingInner::External(backing) => backing.read(),
        }
    }

    pub fn write(&self, value: TerminalScalarValue) -> Result<(), TerminalEffectRejection> {
        match self.0.as_ref() {
            ScalarBackingInner::GuestHome(home) => home.write(value),
            ScalarBackingInner::ComponentView(view) => view.write(value),
            ScalarBackingInner::CheckedReference(view) => view.write(value),
            ScalarBackingInner::Overlay(view) => view.write(value),
            ScalarBackingInner::Invocation(cell) => cell.write(value),
            ScalarBackingInner::External(backing) => backing.write(value),
        }
    }

    pub fn ptr_eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

#[derive(Debug, Clone)]
pub(crate) enum ScalarCell {
    Local(TerminalScalarValue),
    Resident {
        scalar_type: ScalarType,
        backing: TerminalScalarBackingHandle,
    },
}

impl PartialEq for ScalarCell {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Local(left), Self::Local(right)) => left == right,
            (
                Self::Resident {
                    scalar_type: left_type,
                    backing: left,
                },
                Self::Resident {
                    scalar_type: right_type,
                    backing: right,
                },
            ) => left_type == right_type && left.ptr_eq(right),
            _ => false,
        }
    }
}

impl Eq for ScalarCell {}

impl ScalarCell {
    pub(crate) fn resident(
        original: TerminalScalarValue,
        backing: TerminalScalarBackingHandle,
    ) -> Result<Self, TerminalInterpretError> {
        let cell = Self::Resident {
            scalar_type: original.scalar_type(),
            backing,
        };
        if cell.read()? != original {
            return Err(TerminalInterpretError::ResidentStorage(
                TerminalEffectRejection::new(
                    "resident initialization differs from original scalar contents",
                ),
            ));
        }
        Ok(cell)
    }
    pub(crate) fn scalar_type(&self) -> ScalarType {
        match self {
            Self::Local(value) => value.scalar_type(),
            Self::Resident { scalar_type, .. } => *scalar_type,
        }
    }
    pub(crate) fn read(&self) -> Result<TerminalScalarValue, TerminalInterpretError> {
        match self {
            Self::Local(value) => Ok(value.clone()),
            Self::Resident {
                scalar_type,
                backing,
            } => {
                let value = backing
                    .read()
                    .map_err(TerminalInterpretError::ResidentStorage)?;
                if value.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(&value) {
                    return Err(malformed());
                }
                Ok(value)
            }
        }
    }

    pub(crate) fn write(
        &mut self,
        value: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        match self {
            Self::Local(previous) => *previous = value,
            Self::Resident {
                scalar_type,
                backing,
            } => {
                if value.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(&value) {
                    return Err(malformed());
                }
                backing
                    .write(value)
                    .map_err(TerminalInterpretError::ResidentStorage)?;
            }
        }
        Ok(())
    }

    pub(crate) fn relocated(&self, transfer: bool) -> Result<Self, TerminalInterpretError> {
        if transfer {
            Ok(self.clone())
        } else {
            self.read().map(Self::Local)
        }
    }
}

#[derive(Debug)]
pub(crate) struct ScalarStorageRows<Key> {
    rows: RuntimeRows<Key, ScalarCell>,
    // A negative answer is exact. Mutable access can promote a local cell
    // in place, so it must invalidate the shortcut before handing it out.
    may_have_residents: bool,
    version: u64, // Wrapping counter bumped on every structural mutation so caches can detect invalidation.
}

impl<Key: Ord> ScalarStorageRows<Key> {
    pub(crate) fn new(account: Option<&EvaluationInvocationAccount>) -> Self {
        Self {
            rows: RuntimeRows::new(account),
            may_have_residents: false,
            version: 0,
        }
    }

    #[inline]
    pub(crate) fn new_local(account: Option<&LocalAccount>) -> Self {
        Self {
            rows: RuntimeRows::new_local(account),
            may_have_residents: false,
            version: 0,
        }
    }

    pub(crate) const fn new_detached() -> Self {
        Self {
            rows: RuntimeRows::new_detached(),
            may_have_residents: false,
            version: 0,
        }
    }

    #[inline]
    pub(crate) fn attach_account(&mut self, account: Option<&EvaluationInvocationAccount>) {
        self.rows.attach_account(account);
    }
    #[inline]
    pub(crate) fn version(&self) -> u64 {
        self.version
    }
    #[inline(always)]
    pub(crate) fn get_local_at(
        &self,
        chunk_index: u32,
        entry_index: u32,
    ) -> Option<&TerminalScalarValue> {
        match self.rows.get_at(chunk_index, entry_index)? {
            ScalarCell::Local(value) => Some(value),
            ScalarCell::Resident { .. } => None,
        }
    }

    #[inline(always)]
    pub(crate) fn write_local_int_at(
        &mut self,
        chunk_index: u32,
        entry_index: u32,
        scalar_type: semantic_vocabulary::IntegerType,
        value: semantic_vocabulary::IntegerValue,
    ) -> bool {
        if let Some(ScalarCell::Local(stored)) = self.rows.get_mut_at(chunk_index, entry_index) {
            if let TerminalScalarValue::Integer {
                scalar_type: existing_ty,
                value: existing_val,
            } = stored
            {
                *existing_ty = scalar_type;
                *existing_val = value;
            } else {
                *stored = TerminalScalarValue::Integer { scalar_type, value };
            }
            true
        } else {
            false
        }
    }

    #[inline(always)]
    pub(crate) fn write_local_bool_at(
        &mut self,
        chunk_index: u32,
        entry_index: u32,
        value: bool,
        width: semantic_vocabulary::BooleanWidth,
    ) -> bool {
        if let Some(ScalarCell::Local(stored)) = self.rows.get_mut_at(chunk_index, entry_index) {
            if let TerminalScalarValue::BooleanBits(existing_val, existing_width) = stored {
                *existing_val = value;
                *existing_width = width;
            } else {
                *stored = TerminalScalarValue::BooleanBits(value, width);
            }
            true
        } else {
            false
        }
    }

    #[inline]
    pub(crate) fn write_local_at(
        &mut self,
        chunk_index: u32,
        entry_index: u32,
        value: TerminalScalarValue,
    ) -> bool {
        if let Some(ScalarCell::Local(stored)) = self.rows.get_mut_at(chunk_index, entry_index) {
            *stored = value;
            true
        } else {
            false
        }
    }

    #[inline]
    pub(crate) fn find_local_index(&self, key: &Key) -> Option<(u32, u32)> {
        let (chunk_index, entry_index) = self.rows.find_index_by(|existing| existing.cmp(key))?;
        matches!(
            self.rows.get_at(chunk_index, entry_index),
            Some(ScalarCell::Local(_))
        )
        .then_some((chunk_index, entry_index))
    }

    pub(crate) fn insert(
        &mut self,
        key: Key,
        value: TerminalScalarValue,
    ) -> Result<Option<ScalarCell>, TerminalInterpretError> {
        self.version = self.version.wrapping_add(1);
        self.rows.insert_with(
            key,
            value,
            |cell, value| {
                let previous = cell.clone();
                cell.write(value)?;
                Ok(Some(previous))
            },
            |value| Ok((ScalarCell::Local(value), None)),
        )
    }
    pub(crate) fn insert_funded(
        &mut self,
        key: Key,
        value: TerminalScalarValue,
        budget: &mut Option<EvaluationStorageLease>,
    ) -> Result<Option<ScalarCell>, TerminalInterpretError> {
        self.version = self.version.wrapping_add(1);
        if let Some(existing) = self.rows.get_mut(&key) {
            let previous = existing.clone();
            existing.write(value)?;
            return Ok(Some(previous));
        }
        self.rows
            .insert_funded(key, ScalarCell::Local(value), budget)
    }
    /// Ordinary stores cannot promote a local cell to resident storage.
    pub(crate) fn write_existing(
        &mut self,
        key: &Key,
        value: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        self.version = self.version.wrapping_add(1);
        self.rows.get_mut(key).ok_or(malformed())?.write(value)
    }
    #[inline(always)]
    pub(crate) fn may_have_residents(&self) -> bool {
        self.may_have_residents && !self.rows.is_empty()
    }
    pub(crate) fn insert_cell(
        &mut self,
        key: Key,
        cell: ScalarCell,
    ) -> Result<Option<ScalarCell>, TerminalInterpretError> {
        self.version = self.version.wrapping_add(1);
        if !self.may_have_residents() {
            self.may_have_residents |= matches!(cell, ScalarCell::Resident { .. });
            return self.rows.insert(key, cell);
        }
        let incoming_resident = matches!(cell, ScalarCell::Resident { .. });
        let result = self.rows.insert_with(
            key,
            cell,
            |existing, cell| {
                if matches!(existing, ScalarCell::Resident { .. }) {
                    let value = cell.read()?;
                    let previous = existing.clone();
                    existing.write(value)?;
                    Ok(Some(previous))
                } else {
                    Ok(Some(std::mem::replace(existing, cell)))
                }
            },
            |cell| Ok((cell, None)),
        )?;
        self.may_have_residents |= incoming_resident;
        Ok(result)
    }
    pub(crate) fn extend_cells_batch(
        &mut self,
        batch: Vec<(Key, ScalarCell)>,
    ) -> Result<(), TerminalInterpretError> {
        if batch.is_empty() {
            return Ok(());
        }
        if !self.may_have_residents() {
            let incoming_resident = batch
                .iter()
                .any(|(_, cell)| matches!(cell, ScalarCell::Resident { .. }));
            self.version = self.version.wrapping_add(1);
            self.rows.extend_batch(batch)?;
            self.may_have_residents |= incoming_resident;
            return Ok(());
        }
        let mut resident_writes: Vec<(Key, TerminalScalarValue)> = Vec::new();
        let mut local_updates: Vec<(Key, ScalarCell)> = Vec::new();
        let mut new_entries: FlatOrderedMap<Key, ScalarCell> = FlatOrderedMap::new();
        for (key, cell) in batch {
            if let Some(existing) = self.rows.get(&key) {
                if let ScalarCell::Resident { scalar_type, .. } = existing {
                    let value = cell.read()?;
                    if value.scalar_type() != *scalar_type
                        || !terminal_scalar_belongs_to_type(&value)
                    {
                        return Err(malformed());
                    }
                    resident_writes.push((key, value));
                } else {
                    local_updates.push((key, cell));
                }
            } else {
                new_entries.insert(key, cell);
            }
        }
        let mut staged_new = RuntimeRows::from_rows_local(self.rows.local_account(), new_entries)?;
        self.rows.validate_append(&staged_new)?;
        let incoming_resident = local_updates
            .iter()
            .any(|(_, cell)| matches!(cell, ScalarCell::Resident { .. }))
            || staged_new
                .values()
                .any(|cell| matches!(cell, ScalarCell::Resident { .. }));
        self.version = self.version.wrapping_add(1);
        for (key, value) in resident_writes {
            self.rows
                .get_mut(&key)
                .ok_or_else(malformed)?
                .write(value)?;
        }
        for (key, cell) in local_updates {
            *self.rows.get_mut(&key).ok_or_else(malformed)? = cell;
        }
        self.rows.append(&mut staged_new)?;
        self.may_have_residents |= incoming_resident;
        Ok(())
    }
    pub(crate) fn prepare_resident_install(
        &self,
        key: &Key,
        resident: &ScalarCell,
        new_cells: &mut Self,
    ) -> Result<(), TerminalInterpretError>
    where
        Key: Clone,
    {
        if let Some(previous) = new_cells.get(key).or_else(|| self.get(key)) {
            if (matches!(previous, ScalarCell::Resident { .. }) && previous != resident)
                || previous.read()? != resident.read()?
            {
                return Err(malformed());
            }
        } else {
            new_cells.insert_cell(key.clone(), resident.clone())?;
        }
        Ok(())
    }
    pub(crate) fn prune(&mut self, root: &crate::boundary::values::StructuralRuntimePlace)
    where
        Key: crate::storage::structural_storage::StorageKey,
    {
        if self.rows.is_empty() {
            return;
        }
        let previous_len = self.rows.len();
        crate::storage::structural_storage::prune_rows(&mut self.rows, root);
        if self.rows.len() != previous_len {
            self.version = self.version.wrapping_add(1);
        }
    }
    pub(crate) fn get(&self, key: &Key) -> Option<&ScalarCell> {
        self.rows.get(key)
    }
    pub(crate) fn get_mut(&mut self, key: &Key) -> Option<&mut ScalarCell> {
        self.version = self.version.wrapping_add(1);
        let cell = self.rows.get_mut(key)?;
        self.may_have_residents = true;
        Some(cell)
    }
    pub(crate) fn remove(&mut self, key: &Key) -> Option<ScalarCell> {
        self.version = self.version.wrapping_add(1);
        self.rows.remove(key)
    }
    pub(crate) fn contains_key(&self, key: &Key) -> bool {
        self.rows.contains_key(key)
    }
    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.rows.len()
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }
    #[cfg(test)]
    pub(crate) fn keys(&self) -> impl Iterator<Item = &Key> {
        self.rows.keys()
    }
}

impl ScalarStorageRows<crate::boundary::values::StructuralRuntimePlace> {
    pub(crate) fn has_prefix(
        &self,
        opaque_identity: u64,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> bool {
        crate::boundary::values::StructuralRuntimePlace::has_prefix_in(
            self.rows.as_map(),
            opaque_identity,
            path,
        )
    }
}

impl<Key: Ord> ScalarStorageRows<Key> {
    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&Key, &ScalarCell) -> bool) {
        self.version = self.version.wrapping_add(1);
        self.rows.retain(|key, cell| keep(key, cell));
    }
    pub(crate) fn take(&mut self) -> Self {
        self.version = self.version.wrapping_add(1);
        Self {
            rows: self.rows.take(),
            may_have_residents: std::mem::take(&mut self.may_have_residents),
            version: 0,
        }
    }
    pub(crate) fn validate_append(&self, other: &Self) -> Result<(), TerminalInterpretError> {
        self.rows.validate_append(&other.rows)
    }
    pub(crate) fn append(&mut self, other: &mut Self) -> Result<(), TerminalInterpretError>
    where
        Key: crate::storage::structural_storage::StorageKey,
    {
        self.rows.validate_append(&other.rows)?;
        if other.rows.is_empty() {
            return Ok(());
        }
        if !self.rows.is_empty() {
            other
                .prepare_resident_replacement(self, None)?
                .commit(other)?;
        }
        self.version = self.version.wrapping_add(1);
        other.version = other.version.wrapping_add(1);
        self.may_have_residents |= other.may_have_residents;
        self.rows.append(&mut other.rows)?;
        other.may_have_residents = false;
        Ok(())
    }

    // Preflight all resident cell replacements before writing to any host
    // backing so a layout or carrier mismatch fails without partial mutation.
    pub(crate) fn prepare_resident_replacement(
        &self,
        original: &Self,
        root: Option<&crate::boundary::values::StructuralRuntimePlace>,
    ) -> Result<ResidentReplacementWrites<Key>, TerminalInterpretError>
    where
        Key: crate::storage::structural_storage::StorageKey,
    {
        if !original.may_have_residents()
            || (root.is_none() && (self.rows.is_empty() || original.rows.is_empty()))
        {
            return Ok(ResidentReplacementWrites(Vec::new()));
        }
        if let Some(root) = root {
            for (key, cell) in crate::storage::structural_storage::cells(original, root) {
                if matches!(cell, ScalarCell::Resident { .. }) && !self.rows.contains_key(key) {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "resident replacement needs a codec for its changed active layout",
                    ));
                }
            }
        }
        let mut writes = Vec::new();
        for (key, incoming) in self.rows.iter() {
            if let Some(
                resident @ ScalarCell::Resident {
                    scalar_type,
                    backing,
                },
            ) = original.rows.get(key)
            {
                if matches!(incoming, ScalarCell::Resident { backing: other, .. } if backing.ptr_eq(other))
                {
                    continue;
                }
                let value = incoming.read()?;
                if value.scalar_type() != *scalar_type {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "resident replacement needs a codec for its changed scalar declaration",
                    ));
                }
                if !terminal_scalar_belongs_to_type(&value) {
                    return Err(malformed());
                }
                writes.push((key.clone(), resident.clone(), value));
            }
        }
        Ok(ResidentReplacementWrites(writes))
    }
}

impl<Key> std::borrow::Borrow<FlatOrderedMap<Key, ScalarCell>> for ScalarStorageRows<Key> {
    fn borrow(&self) -> &FlatOrderedMap<Key, ScalarCell> {
        self.rows.borrow()
    }
}

impl ScalarStorageRows<crate::boundary::values::StructuralScalarRuntimeField> {
    #[inline]
    pub(crate) fn find_local_index_by_scalar_field(
        &self,
        opaque_identity: u64,
        path: &[terminal_psi::StructuralPathSegment],
        namespace: crate::boundary::values::StructuralFieldNamespace,
        field: semantic_vocabulary::StructuralFieldId,
    ) -> Option<(u32, u32)> {
        let (chunk_index, entry_index) = self.rows.find_index_by(|existing| {
            crate::storage::flat_ordered_map::cmp_scalar_runtime_field(
                existing,
                opaque_identity,
                path,
                namespace,
                field,
            )
        })?;
        matches!(
            self.rows.get_at(chunk_index, entry_index),
            Some(ScalarCell::Local(_))
        )
        .then_some((chunk_index, entry_index))
    }

    #[inline]
    pub(crate) fn get_by_scalar_field(
        &self,
        opaque_identity: u64,
        path: &[terminal_psi::StructuralPathSegment],
        namespace: crate::boundary::values::StructuralFieldNamespace,
        field: semantic_vocabulary::StructuralFieldId,
    ) -> Option<&ScalarCell> {
        self.rows.get_by(|existing| {
            crate::storage::flat_ordered_map::cmp_scalar_runtime_field(
                existing,
                opaque_identity,
                path,
                namespace,
                field,
            )
        })
    }

    #[inline]
    pub(crate) fn contains_key_by_scalar_field(
        &self,
        opaque_identity: u64,
        path: &[terminal_psi::StructuralPathSegment],
        namespace: crate::boundary::values::StructuralFieldNamespace,
        field: semantic_vocabulary::StructuralFieldId,
    ) -> bool {
        self.rows.contains_key_by(|existing| {
            crate::storage::flat_ordered_map::cmp_scalar_runtime_field(
                existing,
                opaque_identity,
                path,
                namespace,
                field,
            )
        })
    }

    #[inline]
    pub(crate) fn write_local_in_place_by_scalar_field(
        &mut self,
        opaque_identity: u64,
        path: &[terminal_psi::StructuralPathSegment],
        namespace: crate::boundary::values::StructuralFieldNamespace,
        field: semantic_vocabulary::StructuralFieldId,
        value: TerminalScalarValue,
    ) -> bool {
        if let Some(ScalarCell::Local(stored)) = self.rows.get_mut_by(|existing| {
            crate::storage::flat_ordered_map::cmp_scalar_runtime_field(
                existing,
                opaque_identity,
                path,
                namespace,
                field,
            )
        }) {
            *stored = value;
            true
        } else {
            false
        }
    }
}

pub(crate) struct ResidentReplacementWrites<Key>(Vec<(Key, ScalarCell, TerminalScalarValue)>);

impl<Key: Ord> ResidentReplacementWrites<Key> {
    pub(crate) fn commit(
        self,
        staged: &mut ScalarStorageRows<Key>,
    ) -> Result<(), TerminalInterpretError> {
        if self
            .0
            .iter()
            .any(|(key, _, _)| !staged.rows.contains_key(key))
        {
            return Err(malformed());
        }
        staged.version = staged.version.wrapping_add(1);
        for (key, mut resident, value) in self.0 {
            resident.write(value)?;
            staged.may_have_residents = true;
            staged.rows.insert(key, resident)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::IntegerType;
    use std::cell::{Cell, RefCell};

    #[derive(Debug)]
    struct Backing {
        value: RefCell<TerminalScalarValue>,
        faulted: Cell<bool>,
    }
    impl TerminalScalarBacking for Backing {
        fn read(&self) -> Result<TerminalScalarValue, TerminalEffectRejection> {
            if self.faulted.get() {
                return Err(TerminalEffectRejection::new("original home is faulted"));
            }
            Ok(self.value.borrow().clone())
        }
        fn write(&self, value: TerminalScalarValue) -> Result<(), TerminalEffectRejection> {
            if self.faulted.get() {
                return Err(TerminalEffectRejection::new("original home is faulted"));
            }
            *self.value.borrow_mut() = value;
            Ok(())
        }
    }
    fn word(value: u128) -> TerminalScalarValue {
        TerminalScalarValue::Integer {
            scalar_type: IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64).unwrap(),
            value: semantic_vocabulary::IntegerValue::Unsigned(value),
        }
    }
    fn backing() -> Rc<Backing> {
        Rc::new(Backing {
            value: RefCell::new(word(37)),
            faulted: Cell::new(false),
        })
    }

    #[test]
    fn checked_reference_preserves_the_invocation_cell_identity_and_access() {
        let value = word(37);
        let cell = TerminalInvocationScalar::new(value.clone()).unwrap();
        let other = TerminalInvocationScalar::new(value.clone()).unwrap();
        let view = TerminalScalarBackingHandle::checked_reference(CheckedReferenceScalar {
            access: terminal_psi::StructuralAccess::SharedBorrow,
            backing: TerminalScalarBackingHandle::invocation(cell.clone()),
            scalar: value.scalar_type(),
            stored_scalar: value.scalar_type(),
            restriction: None,
        });
        assert!(cell.shares_storage(&view));
        assert!(!other.shares_storage(&view));
        assert!(view.write(word(99)).is_err());
        assert_eq!(cell.read().unwrap(), value);
    }

    #[test]
    fn resident_observations_and_moves_share_one_original_but_copies_capture_values() {
        let home = backing();
        let handle = TerminalScalarBackingHandle::from_external_rc(home.clone());
        let resident = ScalarCell::resident(word(37), handle).unwrap();
        *home.value.borrow_mut() = word(91);
        assert_eq!(resident.read().unwrap(), word(91));
        let mut moved = resident.relocated(true).unwrap();
        let copied = resident.relocated(false).unwrap();
        moved.write(word(99)).unwrap();
        assert_eq!(home.read().unwrap(), word(99));
        assert_eq!(resident.read().unwrap(), word(99));
        assert_eq!(copied.read().unwrap(), word(91));
        let mut rows = ScalarStorageRows::new(None);
        rows.insert_cell(1, moved).unwrap();
        assert!(rows.may_have_residents());
        rows.insert(1, word(101)).unwrap();
        assert_eq!(home.read().unwrap(), word(101));
        assert_eq!(rows.get(&1).unwrap().read().unwrap(), word(101));
    }

    #[test]
    fn resident_hint_tracks_promotion_and_transfer() {
        let key = crate::boundary::values::StructuralRuntimePlace {
            opaque_identity: 13,
            path: Vec::new(),
        };
        let mut rows = ScalarStorageRows::new(None);
        rows.insert(key.clone(), word(10)).unwrap();
        rows.write_existing(&key, word(37)).unwrap();
        assert!(!rows.may_have_residents());
        assert!(
            rows.get_mut(&crate::boundary::values::StructuralRuntimePlace {
                opaque_identity: 14,
                path: Vec::new(),
            })
            .is_none()
        );
        assert!(!rows.may_have_residents());
        let home = backing();
        let handle = TerminalScalarBackingHandle::from_external_rc(home.clone());
        *rows.get_mut(&key).unwrap() = ScalarCell::resident(word(37), handle).unwrap();
        assert!(rows.may_have_residents());
        let mut moved = rows.take();
        assert!(moved.may_have_residents());
        assert!(!rows.may_have_residents());
        rows.append(&mut moved).unwrap();
        assert!(rows.may_have_residents());
        rows.write_existing(&key, word(91)).unwrap();
        assert_eq!(home.read().unwrap(), word(91));
        assert!(!moved.may_have_residents());
    }

    #[test]
    fn mismatched_or_faulted_original_storage_cannot_fall_back_to_local_contents() {
        let home = backing();
        let handle = TerminalScalarBackingHandle::from_external_rc(home.clone());
        assert!(ScalarCell::resident(word(91), handle.clone()).is_err());
        let mut resident = ScalarCell::resident(word(37), handle).unwrap();
        assert!(
            resident
                .write(TerminalScalarValue::BooleanBits(
                    true,
                    semantic_vocabulary::BooleanWidth::BYTE
                ))
                .is_err()
        );
        assert_eq!(home.read().unwrap(), word(37));
        home.faulted.set(true);
        assert!(matches!(
            resident.read(),
            Err(TerminalInterpretError::ResidentStorage(_))
        ));
        assert!(resident.relocated(false).is_err());
        assert!(resident.write(word(99)).is_err());
        assert_eq!(*home.value.borrow(), word(37));
    }

    #[test]
    fn aggregate_replacement_keeps_the_original_home_after_pruning_old_rows() {
        let home = backing();
        let handle = TerminalScalarBackingHandle::from_external_rc(home.clone());
        let root = crate::boundary::values::StructuralRuntimePlace {
            opaque_identity: 11,
            path: Vec::new(),
        };
        let mut original = ScalarStorageRows::new(None);
        original
            .insert_cell(
                root.clone(),
                ScalarCell::resident(word(37), handle).unwrap(),
            )
            .unwrap();
        let mut replacement = ScalarStorageRows::new(None);
        replacement.insert(root.clone(), word(91)).unwrap();
        let writes = replacement
            .prepare_resident_replacement(&original, Some(&root))
            .unwrap();
        assert_eq!(
            home.read().unwrap(),
            word(37),
            "preflight performs no writes"
        );
        writes.commit(&mut replacement).unwrap();
        original.prune(&root);
        original.append(&mut replacement).unwrap();
        assert_eq!(home.read().unwrap(), word(91));
        *home.value.borrow_mut() = word(99);
        assert_eq!(original.get(&root).unwrap().read().unwrap(), word(99));
        let mut next = ScalarStorageRows::new(None);
        next.insert(root.clone(), word(101)).unwrap();
        original.append(&mut next).unwrap();
        assert_eq!(
            home.read().unwrap(),
            word(101),
            "overlapping append retains the resident"
        );
    }

    #[test]
    fn incomplete_or_retyped_resident_replacement_refuses_before_writing() {
        let home = backing();
        let handle = TerminalScalarBackingHandle::from_external_rc(home.clone());
        let root = crate::boundary::values::StructuralRuntimePlace {
            opaque_identity: 11,
            path: Vec::new(),
        };
        let mut original = ScalarStorageRows::new(None);
        original
            .insert_cell(
                root.clone(),
                ScalarCell::resident(word(37), handle).unwrap(),
            )
            .unwrap();
        let mut replacement = ScalarStorageRows::new(None);
        assert!(
            replacement
                .prepare_resident_replacement(&original, Some(&root))
                .is_err()
        );
        replacement
            .insert(
                root.clone(),
                TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE),
            )
            .unwrap();
        assert!(
            replacement
                .prepare_resident_replacement(&original, Some(&root))
                .is_err()
        );
        assert_eq!(home.read().unwrap(), word(37));
    }

    #[test]
    fn extend_cells_batch_with_residents_is_transactional_on_type_or_budget_error() {
        use build_model::accounting::BuildEvaluationSponsor;
        use build_model::contracts::{
            BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity,
            TerminalStorageScheduleIdentity,
        };
        let measurement = EvaluationMeasurementIdentity::TerminalPsi {
            work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
            storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
        };
        let sponsor = BuildEvaluationSponsor::new_with_measurement(
            BuildEvaluationSponsorLimits::new(100, 8, 2, 2, 2, 100, 100, 100).unwrap(),
            measurement,
        )
        .unwrap();
        let account = sponsor.begin_invocation(measurement, 100).unwrap();
        let home = backing();
        let handle = TerminalScalarBackingHandle::from_external_rc(home.clone());
        let mut rows = ScalarStorageRows::new(Some(&account));
        rows.insert_cell(1u32, ScalarCell::resident(word(37), handle).unwrap())
            .unwrap();
        assert_eq!(sponsor.live_storage_cells(), 1);

        // Budget failure on second new key must not write resident key 1 or insert key 2.
        assert!(
            rows.extend_cells_batch(vec![
                (1u32, ScalarCell::Local(word(99))),
                (2u32, ScalarCell::Local(word(2))),
                (3u32, ScalarCell::Local(word(3))),
            ])
            .is_err()
        );
        assert_eq!(home.read().unwrap(), word(37));
        assert_eq!(rows.len(), 1);
        assert_eq!(sponsor.live_storage_cells(), 1);

        // Type mismatch on resident key 1 must not insert key 2 or write resident key 1.
        assert!(
            rows.extend_cells_batch(vec![
                (2u32, ScalarCell::Local(word(2))),
                (
                    1u32,
                    ScalarCell::Local(TerminalScalarValue::BooleanBits(
                        true,
                        semantic_vocabulary::BooleanWidth::BYTE
                    ))
                ),
            ])
            .is_err()
        );
        assert_eq!(home.read().unwrap(), word(37));
        assert_eq!(rows.len(), 1);
        assert_eq!(sponsor.live_storage_cells(), 1);

        // Valid batch within budget commits both resident write and new row.
        rows.extend_cells_batch(vec![
            (1u32, ScalarCell::Local(word(99))),
            (2u32, ScalarCell::Local(word(2))),
        ])
        .unwrap();
        assert_eq!(home.read().unwrap(), word(99));
        assert_eq!(rows.len(), 2);
        assert_eq!(sponsor.live_storage_cells(), 2);
    }
}
