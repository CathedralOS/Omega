// We define the declarative physical-register model (`PhysicalRegisterModel`),
// instruction operand constraint catalogs (`RegisterConstraintCatalog`),
// active register reservation profiles (`RegisterReservationProfile`),
// ABI-preserved storage groupings (`PreservationStorageCatalog`), and their
// structural validators and domain-separated SHA-256 identities.
// `validate_physical_register_model` checks sequential 0..N unit/view/class IDs (so
// lookups index directly), unique names, strictly sorted unit/view sets, bidirectional
// class membership, write-semantics footprints, complete unit coverage, and an exact
// disjoint partition of every unit into `caller_saved`, `callee_saved`, and `fixed`
// per convention before sealing a `ValidatedPhysicalRegisterModel`.
//
// We keep physical-register declarations and their structural validation separate
// from register allocation and ISA instruction encoding so every architecture
// catalog and downstream stage shares one verified vocabulary of storage units,
// views, register classes, and preservation conventions without reaching into a
// target-global registry.
//
// This root module owns `PhysicalRegisterModel`, `PhysicalModelBuilder`,
// `PreservationConvention`, and `validate_physical_register_model`. Beneath it,
// `register_vocabulary` defines units, views, and classes,
// `reservation_profiles` validates active reservation overlays,
// `constraint_catalog` validates per-instruction operand constraints and ties,
// `derived_rows` derives the system-call and scalar-float call rows shared by ISAs,
// `preservation_storage` groups callee-saved units into frame storage carriers,
// and `identities` computes canonical digests across all validated tables.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

macro_rules! invalid_display {
    ($type:ty, $message:literal) => {
        impl std::fmt::Display for $type {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(formatter, concat!($message, ": {:?}"), self)
            }
        }
    };
}

pub(crate) use ::wire::codec_bytes;
pub(crate) use ::wire::digest_encoder;

pub(crate) mod constraint_catalog;
pub(crate) mod derived_rows;
pub(crate) mod identities;
pub(crate) mod preservation_storage;
mod register_mask;
pub use register_mask::{RegisterMask, UnitBitSet};
pub(crate) mod register_vocabulary;
pub(crate) mod reservation_profiles;
#[cfg(feature = "test-support")]
pub mod test_support;
#[cfg(test)]
mod tests;
mod unit_list;

pub use constraint_catalog::{
    ConstraintCatalogBuilder, ConstraintUnitLists, PreparedRegisterConstraintCatalog,
    RegisterConstraintCatalog, RegisterConstraintCatalogValidationError, RegisterConstraintFamily,
    RegisterConstraintId, RegisterConstraintKey, RegisterInstructionConstraint,
    RegisterOperandAccess, RegisterOperandConstraint, RequiredEnvironmentConstraintKeys,
    TargetRegisterEnvironmentConstraintKeys, call_constraint_keys, encode_constraint_key,
    finalize_register_constraints, find_constraint_index_cursor, find_constraint_indices_cursor,
    find_register_constraint, find_register_constraint_mut, produce_register_constraint_catalog,
    validate_register_constraint_catalog, views_with_access,
};
pub use derived_rows::{
    FloatScalarCallRoster, SystemCallRoster, append_float_scalar_call_constraints,
    append_system_call_constraints, canonical_row_mismatch,
};
pub use identities::{
    PhysicalRegisterModelIdentity, RegisterConstraintCatalogIdentity,
    RegisterReservationProfileIdentity, TargetRegisterEnvironmentIdentity,
    infrastructure_environment_agrees, target_register_environment_identity, write_semantics_tag,
};
pub use preservation_storage::{
    FrameAbiPreservationConvention, PreservationStorageCatalog, PreservationStorageCatalogIdentity,
    PreservationStorageCatalogValidationError, PreservationStorageGroup,
    PreservationStorageGroupId, ValidatedPreservationStorageCatalog,
    build_preservation_storage_catalog, validate_preservation_storage_catalog,
};
pub use register_vocabulary::{
    RegisterClass, RegisterClassId, RegisterUnit, RegisterUnitId, RegisterUnitKind, RegisterView,
    RegisterViewId, RegisterWriteSemantics, Sha256RegisterDigest, sha256_length,
};
pub(crate) use reservation_profiles::RegisterReservationOverlay;
pub use reservation_profiles::{
    RegisterReservationProfile, RegisterReservationProfileValidationError, ReservationReason,
    ValidatedRegisterReservationProfile, reservation_overlay, sorted_units,
    validate_register_reservation_profile,
};

pub use unit_list::RegisterUnitList;

use std::sync::Arc;
use target::Architecture;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreservationConvention {
    pub name: Arc<str>,
    pub argument_views: Vec<RegisterViewId>, // Ordered ABI argument homes; non-empty, no duplicates.
    pub result_views: Vec<RegisterViewId>,   // Ordered ABI return homes; non-empty, no duplicates.
    pub caller_saved: Vec<RegisterUnitId>, // Strictly sorted; disjoint from `callee_saved` and `fixed`.
    pub callee_saved: Vec<RegisterUnitId>, // Strictly sorted; together with `caller_saved` and `fixed`, covers every unit.
    pub fixed: Vec<RegisterUnitId>, // Strictly sorted ABI-fixed units (SP, PC, zero, platform).
    pub stack_alignment: u16,       // Non-zero power of two.
    pub red_zone_bytes: u16,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalRegisterModel {
    pub architecture: Architecture,
    pub units: Vec<RegisterUnit>, // `units[i].id.0 == i` required by validation.
    pub views: Vec<RegisterView>, // `views[i].id.0 == i` required by validation.
    pub classes: Vec<RegisterClass>, // `classes[i].id.0 == i` required by validation.
    pub conventions: Vec<PreservationConvention>,
    pub reservations: Vec<RegisterReservationOverlay>,
}

impl PhysicalRegisterModel {
    pub fn view_named(&self, name: &str) -> Option<&RegisterView> {
        self.views.iter().find(|view| view.name.as_ref() == name)
    }

    // Validation requires every unit, view and class id to equal its row index,
    // so lookups index directly. A row whose id does not match its slot is
    // treated as absent, which validation refuses before any other lookup.
    pub fn view(&self, id: RegisterViewId) -> Option<&RegisterView> {
        self.views
            .get(usize::from(id.0))
            .filter(|view| view.id == id)
    }

    pub fn unit(&self, id: RegisterUnitId) -> Option<&RegisterUnit> {
        self.units
            .get(usize::from(id.0))
            .filter(|unit| unit.id == id)
    }

    pub fn class(&self, id: RegisterClassId) -> Option<&RegisterClass> {
        self.classes
            .get(usize::from(id.0))
            .filter(|class| class.id == id)
    }

    pub fn convention_named(&self, name: &str) -> Option<&PreservationConvention> {
        self.conventions
            .iter()
            .find(|convention| convention.name.as_ref() == name)
    }

    pub fn aliases(&self, left: RegisterViewId, right: RegisterViewId) -> bool {
        let Some(left) = self.view(left) else {
            return false;
        };
        let Some(right) = self.view(right) else {
            return false;
        };
        left.units.iter().any(|unit| right.units.contains(unit))
    }
}

pub struct PhysicalModelBuilder {
    units: Vec<RegisterUnit>,
    views: Vec<RegisterView>,
    classes: Vec<RegisterClass>,
}

impl PhysicalModelBuilder {
    pub fn with_classes(class_names: &[&str]) -> Self {
        Self {
            units: Vec::new(),
            views: Vec::new(),
            classes: class_names
                .iter()
                .enumerate()
                .map(|(id, name)| RegisterClass {
                    id: RegisterClassId(u16::try_from(id).expect("class id fits u16")),
                    name: (*name).into(),
                    views: Vec::new(),
                })
                .collect(),
        }
    }

    pub fn unit(&mut self, name: Arc<str>, bits: u16, kind: RegisterUnitKind) -> RegisterUnitId {
        let id = RegisterUnitId(u16::try_from(self.units.len()).expect("unit id fits u16"));
        self.units.push(RegisterUnit {
            id,
            name,
            bits,
            kind,
        });
        id
    }

    pub fn view(
        &mut self,
        name: Arc<str>,
        class: RegisterClassId,
        units: Vec<RegisterUnitId>,
        write_units: Vec<RegisterUnitId>,
        bits: u16,
        write_semantics: RegisterWriteSemantics,
        allocatable: bool,
    ) -> RegisterViewId {
        let id = RegisterViewId(u16::try_from(self.views.len()).expect("view id fits u16"));
        self.views.push(RegisterView {
            id,
            name,
            class,
            units,
            write_units,
            bits,
            write_semantics,
            allocatable,
        });
        self.classes[usize::from(class.0)].views.push(id);
        id
    }

    pub fn unit_ids(&self) -> Vec<RegisterUnitId> {
        self.units.iter().map(|unit| unit.id).collect()
    }

    pub fn finish(
        self,
        architecture: Architecture,
        conventions: Vec<PreservationConvention>,
        reservations: Vec<RegisterReservationOverlay>,
    ) -> PhysicalRegisterModel {
        PhysicalRegisterModel {
            architecture,
            units: self.units,
            views: self.views,
            classes: self.classes,
            conventions,
            reservations,
        }
    }
}

pub fn complement(
    all: &[RegisterUnitId],
    fixed: &[RegisterUnitId],
    callee: &[RegisterUnitId],
) -> Vec<RegisterUnitId> {
    all.iter()
        .copied()
        .filter(|unit| !fixed.contains(unit) && !callee.contains(unit))
        .collect()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedPhysicalRegisterModel {
    model: PhysicalRegisterModel,
    identity: PhysicalRegisterModelIdentity,
}

impl ValidatedPhysicalRegisterModel {
    pub const fn model(&self) -> &PhysicalRegisterModel {
        &self.model
    }

    pub const fn identity(&self) -> PhysicalRegisterModelIdentity {
        self.identity
    }

    #[cfg(test)]
    pub(crate) fn into_model(self) -> PhysicalRegisterModel {
        self.model
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegisterModelValidationError {
    NonCanonicalUnitIds,
    NonCanonicalViewIds,
    NonCanonicalClassIds,
    DuplicateName,
    ZeroWidthUnit,
    ZeroWidthView,
    ViewWidthExceedsUnits(RegisterViewId),
    EmptyViewUnits,
    UnknownUnit(RegisterUnitId),
    UnknownView(RegisterViewId),
    UnknownClass(RegisterClassId),
    NonCanonicalUnitSet,
    NonCanonicalViewSet,
    ClassMembershipMismatch,
    UnitNotCovered(RegisterUnitId),
    WriteFootprintMismatch(RegisterViewId),
    EmptyConvention,
    InvalidStackAlignment,
    ConventionPartitionOverlap(RegisterUnitId),
    ConventionPartitionOmission(RegisterUnitId),
    EmptyReservation,
}

invalid_display!(
    RegisterModelValidationError,
    "invalid physical register model"
);

impl std::error::Error for RegisterModelValidationError {}

pub fn validate_physical_register_model(
    model: PhysicalRegisterModel,
) -> Result<ValidatedPhysicalRegisterModel, RegisterModelValidationError> {
    validate_sequential_ids(
        model.units.iter().map(|unit| unit.id.0),
        RegisterModelValidationError::NonCanonicalUnitIds,
    )?;
    validate_sequential_ids(
        model.views.iter().map(|view| view.id.0),
        RegisterModelValidationError::NonCanonicalViewIds,
    )?;
    validate_sequential_ids(
        model.classes.iter().map(|class| class.id.0),
        RegisterModelValidationError::NonCanonicalClassIds,
    )?;
    if !unique_names(model.units.iter().map(|row| row.name.as_ref()))
        || !unique_names(model.views.iter().map(|row| row.name.as_ref()))
        || !unique_names(model.classes.iter().map(|row| row.name.as_ref()))
        || !unique_names(model.conventions.iter().map(|row| row.name.as_ref()))
        || !unique_names(model.reservations.iter().map(|row| row.name.as_ref()))
    {
        return Err(RegisterModelValidationError::DuplicateName);
    }

    if model.units.iter().any(|unit| unit.bits == 0) {
        return Err(RegisterModelValidationError::ZeroWidthUnit);
    }
    let mut covered = vec![false; model.units.len()];
    for view in &model.views {
        if view.bits == 0 {
            return Err(RegisterModelValidationError::ZeroWidthView);
        }
        if view.units.is_empty() {
            return Err(RegisterModelValidationError::EmptyViewUnits);
        }
        validate_unit_set(&view.units, &model)?;
        validate_unit_set(&view.write_units, &model)?;
        let storage_bits = view
            .units
            .iter()
            .map(|unit| u32::from(model.unit(*unit).expect("view unit validated above").bits))
            .sum::<u32>();
        if u32::from(view.bits) > storage_bits {
            return Err(RegisterModelValidationError::ViewWidthExceedsUnits(view.id));
        }
        if model.class(view.class).is_none() {
            return Err(RegisterModelValidationError::UnknownClass(view.class));
        }
        if !view
            .units
            .iter()
            .all(|unit| view.write_units.binary_search(unit).is_ok())
        {
            return Err(RegisterModelValidationError::WriteFootprintMismatch(
                view.id,
            ));
        }
        match view.write_semantics {
            RegisterWriteSemantics::ExactView => {
                if view.units != view.write_units {
                    return Err(RegisterModelValidationError::WriteFootprintMismatch(
                        view.id,
                    ));
                }
            }
            RegisterWriteSemantics::ZeroExtendsParent => {
                if view.units == view.write_units {
                    return Err(RegisterModelValidationError::WriteFootprintMismatch(
                        view.id,
                    ));
                }
            }
            RegisterWriteSemantics::Discards => {
                if view.units.iter().any(|unit| {
                    model.unit(*unit).expect("view unit validated above").kind
                        != RegisterUnitKind::Zero
                }) {
                    return Err(RegisterModelValidationError::WriteFootprintMismatch(
                        view.id,
                    ));
                }
            }
            RegisterWriteSemantics::PreservesUnwritten
            | RegisterWriteSemantics::ZeroExtendsWithinUnit
            | RegisterWriteSemantics::InstructionDefined => {}
        }
        for unit in view.units.iter().chain(&view.write_units) {
            covered[usize::from(unit.0)] = true;
        }
    }
    for class in &model.classes {
        validate_view_set(&class.views, &model)?;
        for view in &class.views {
            if model.view(*view).expect("class view validated above").class != class.id {
                return Err(RegisterModelValidationError::ClassMembershipMismatch);
            }
        }
    }
    for view in &model.views {
        if model
            .class(view.class)
            .expect("view class validated above")
            .views
            .binary_search(&view.id)
            .is_err()
        {
            return Err(RegisterModelValidationError::ClassMembershipMismatch);
        }
    }
    if let Some(unit) = model
        .units
        .iter()
        .find(|unit| !covered[usize::from(unit.id.0)])
    {
        return Err(RegisterModelValidationError::UnitNotCovered(unit.id));
    }

    let mut partition = vec![false; model.units.len()];
    for convention in &model.conventions {
        validate_convention(convention, &model, &mut partition)?;
    }
    for reservation in &model.reservations {
        if reservation.units.is_empty() {
            return Err(RegisterModelValidationError::EmptyReservation);
        }
        validate_unit_set(&reservation.units, &model)?;
    }
    let identity = identities::physical_register_model_identity(&model);
    Ok(ValidatedPhysicalRegisterModel { model, identity })
}

fn validate_sequential_ids(
    ids: impl Iterator<Item = u16>,
    error: RegisterModelValidationError,
) -> Result<(), RegisterModelValidationError> {
    for (expected, actual) in ids.enumerate() {
        if usize::from(actual) != expected {
            return Err(error);
        }
    }
    Ok(())
}

fn unique_names<'a>(names: impl Iterator<Item = &'a str> + Clone) -> bool {
    let mut count = 0usize;
    let mut previous: Option<&'a str> = None;
    let mut strictly_ascending = true;
    for name in names.clone() {
        count += 1;
        if let Some(last) = previous {
            match last.cmp(name) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => return false,
                std::cmp::Ordering::Greater => strictly_ascending = false,
            }
        }
        previous = Some(name);
    }
    if strictly_ascending || count <= 1 {
        return true;
    }
    let mut sorted: Vec<&'a str> = Vec::with_capacity(count);
    sorted.extend(names);
    sorted.sort_unstable();
    !sorted.windows(2).any(|pair| pair[0] == pair[1])
}

fn validate_unit_set(
    set: &[RegisterUnitId],
    model: &PhysicalRegisterModel,
) -> Result<(), RegisterModelValidationError> {
    if set.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err(RegisterModelValidationError::NonCanonicalUnitSet);
    }
    if let Some(unit) = set.iter().find(|unit| model.unit(**unit).is_none()) {
        return Err(RegisterModelValidationError::UnknownUnit(*unit));
    }
    Ok(())
}

fn validate_view_set(
    set: &[RegisterViewId],
    model: &PhysicalRegisterModel,
) -> Result<(), RegisterModelValidationError> {
    if set.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err(RegisterModelValidationError::NonCanonicalViewSet);
    }
    if let Some(view) = set.iter().find(|view| model.view(**view).is_none()) {
        return Err(RegisterModelValidationError::UnknownView(*view));
    }
    Ok(())
}

fn validate_convention(
    convention: &PreservationConvention,
    model: &PhysicalRegisterModel,
    partition: &mut [bool],
) -> Result<(), RegisterModelValidationError> {
    if convention.argument_views.is_empty() || convention.result_views.is_empty() {
        return Err(RegisterModelValidationError::EmptyConvention);
    }
    if convention.stack_alignment == 0 || !convention.stack_alignment.is_power_of_two() {
        return Err(RegisterModelValidationError::InvalidStackAlignment);
    }
    validate_ordered_views(&convention.argument_views, model)?;
    validate_ordered_views(&convention.result_views, model)?;
    validate_unit_set(&convention.caller_saved, model)?;
    validate_unit_set(&convention.callee_saved, model)?;
    validate_unit_set(&convention.fixed, model)?;
    partition.fill(false);
    for unit in convention
        .caller_saved
        .iter()
        .chain(&convention.callee_saved)
        .chain(&convention.fixed)
    {
        let slot = &mut partition[usize::from(unit.0)];
        if *slot {
            return Err(RegisterModelValidationError::ConventionPartitionOverlap(
                *unit,
            ));
        }
        *slot = true;
    }
    if let Some(unit) = model
        .units
        .iter()
        .map(|unit| unit.id)
        .find(|unit| !partition[usize::from(unit.0)])
    {
        return Err(RegisterModelValidationError::ConventionPartitionOmission(
            unit,
        ));
    }
    Ok(())
}

// Check for duplicates without disturbing argument/result order: use a 256-bit
// stack bitset when all view IDs fit under 256, avoiding heap allocation on every
// real ISA convention, and fall back to pairwise scan or sorting only for larger sets.
fn validate_ordered_views(
    ordered: &[RegisterViewId],
    model: &PhysicalRegisterModel,
) -> Result<(), RegisterModelValidationError> {
    let has_duplicate = if ordered.len() <= 1 || ordered.windows(2).all(|pair| pair[0] < pair[1]) {
        false
    } else if ordered.iter().all(|view| view.0 < 256) {
        let mut seen = [0u64; 4];
        let mut duplicate = false;
        for view in ordered {
            let word = usize::from(view.0 >> 6);
            let mask = 1u64 << (view.0 & 63);
            if (seen[word] & mask) != 0 {
                duplicate = true;
                break;
            }
            seen[word] |= mask;
        }
        duplicate
    } else if ordered.len() <= 32 {
        ordered
            .iter()
            .enumerate()
            .any(|(view_index, view)| ordered[view_index + 1..].contains(view))
    } else {
        let mut sorted = ordered.to_vec();
        if !sorted.is_sorted() {
            sorted.sort_unstable();
        }
        sorted.windows(2).any(|pair| pair[0] == pair[1])
    };
    if has_duplicate {
        return Err(RegisterModelValidationError::NonCanonicalViewSet);
    }
    if let Some(view) = ordered.iter().find(|view| model.view(**view).is_none()) {
        return Err(RegisterModelValidationError::UnknownView(*view));
    }
    Ok(())
}
