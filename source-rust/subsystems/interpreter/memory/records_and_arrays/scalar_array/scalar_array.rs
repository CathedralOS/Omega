// Packed scalar array representation, frame bindings, element loans, and packed
// integer/float SIMD execution in the Terminal Psi interpreter.
//
// Plain fixed-length arrays whose leaves are all scalars bypass per-element
// `BTreeMap` rows and live instead in a flat `ScalarArrayStorage` buffer
// metered by an `EvaluationStorageLease` (`storage`). We keep two carrier types:
// - `TerminalScalarArrayValue` (`Arc<ScalarArrayStorage<TerminalScalarValue>>`)
//   is `Send + Sync` and serializable across boundary snapshots and results.
// - `PackedScalarArrayValue` (`Rc<ScalarArrayStorage<ScalarCell>>`) is the
//   in-frame runtime representation: each cell is either a local scalar or a
//   resident host-backed cell, and `mutable_storage` copy-on-writes the `Rc`
//   buffer only when a second observer shares it.
//
// Submodules own the supporting lifecycles:
// - `bindings` keeps removed frame bindings allocated in place until
//   reachability collection proves no live loan still points at them.
// - `initialization` tracks zero-leaf empty arrays and bulk-zeroed subtrees
//   without materializing per-element rows.
// - `loans` captures borrowed fixed-array and element-view loans over packed
//   arrays or projected structural storage.
// - `packed_ternary_widen` handles ternary, widening, 256-bit integer, and
//   extended wave-z2 SIMD operations plus deterministic IEEE `minNum`/`maxNum`
//   and binary16 codecs.
//
// Unit tests for storage metering, resident detachment, and lane arithmetic
// live in `tests.rs` and `bindings.rs`.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::TerminalExecution;
use crate::storage::scalar_storage::ScalarCell;
use semantic_vocabulary::ScalarType;
use semantic_vocabulary::StructuralTypeId;
use semantic_vocabulary::ValueId;
use terminal_psi::StructuralAccess;
use terminal_psi::StructuralArgument;
use terminal_psi::StructuralMultiplicity;
use terminal_psi::StructuralParameterDeclaration;
use terminal_psi::StructuralPathSegment;
use terminal_psi::StructuralTypeShape;
use terminal_psi::TerminalMachine;

pub(crate) mod bindings;
pub(crate) mod initialization;
pub(crate) mod loans;
mod packed_ternary_widen;
use packed_ternary_widen::{
    ieee_max_num_f32, ieee_max_num_f64, ieee_min_num_f32, ieee_min_num_f64,
};
pub(crate) mod storage;
#[cfg(test)]
pub(crate) mod tests;

pub(crate) use bindings::ScalarArrayBindings;
pub(crate) use loans::borrowed_array_memberships_match;
use std::rc::Rc;
use std::sync::Arc;
use storage::ScalarArrayStorage;
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TerminalScalarArrayValue {
    pub(crate) storage_identity: Option<u64>, // Always `None` on detached snapshots so exported values never alias live storage.
    pub qualifications: Vec<semantic_vocabulary::StructuralDomainId>,
    pub projected_qualifications: Vec<terminal_psi::StructuralPathQualification>,
    pub structural_type: StructuralTypeId,
    elements: Arc<ScalarArrayStorage<TerminalScalarValue>>, // Flat row-major leaf buffer.
}

impl TerminalScalarArrayValue {
    pub fn elements(&self) -> &[TerminalScalarValue] {
        self.elements.elements()
    }
    pub fn len(&self) -> usize {
        self.elements().len()
    }
    pub fn is_empty(&self) -> bool {
        self.elements().is_empty()
    }

    pub(crate) fn collect(
        structural_type: StructuralTypeId,
        qualifications: Vec<semantic_vocabulary::StructuralDomainId>,
        count: u64,
        values: impl IntoIterator<Item = Result<TerminalScalarValue, TerminalInterpretError>>,
        account: Option<&build_model::accounting::EvaluationInvocationAccount>,
    ) -> Result<Self, TerminalInterpretError> {
        Ok(Self {
            storage_identity: None,
            qualifications,
            projected_qualifications: Vec::new(),
            structural_type,
            elements: Arc::new(ScalarArrayStorage::collect(count, values, account)?),
        })
    }

    fn into_runtime(self) -> Result<PackedScalarArrayValue, TerminalInterpretError> {
        let storage = match Arc::try_unwrap(self.elements) {
            Ok(storage) => storage,
            Err(shared) => shared.copy()?,
        };
        Ok(PackedScalarArrayValue {
            storage_identity: self.storage_identity,
            qualifications: self.qualifications,
            projected_qualifications: self.projected_qualifications,
            structural_type: self.structural_type,
            elements: Rc::new(storage.into_cells()?),
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackedScalarArrayValue {
    pub(crate) storage_identity: Option<u64>, // Assigned lazily when a loan or projection needs an opaque identity for this array.
    pub qualifications: Vec<semantic_vocabulary::StructuralDomainId>,
    pub projected_qualifications: Vec<terminal_psi::StructuralPathQualification>,
    pub structural_type: StructuralTypeId,
    elements: Rc<ScalarArrayStorage<ScalarCell>>, // Copy-on-write via `mutable_storage`; resident cells stay bound to their lender.
}

impl PackedScalarArrayValue {
    pub(crate) fn from_bytes(
        structural_type: StructuralTypeId,
        bytes: &[u8],
        account: Option<&build_model::accounting::EvaluationInvocationAccount>,
    ) -> Result<Self, TerminalInterpretError> {
        let scalar_type =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .map_err(|_| malformed())?;
        Self::collect(
            structural_type,
            Vec::new(),
            u64::try_from(bytes.len()).map_err(|_| malformed())?,
            bytes.iter().map(|byte| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(*byte)),
                })
            }),
            account,
        )
    }
    #[cfg(test)]
    pub fn elements(&self) -> Result<Vec<TerminalScalarValue>, TerminalInterpretError> {
        self.cells().iter().map(ScalarCell::read).collect()
    }

    pub fn len(&self) -> usize {
        self.cells().len()
    }

    pub fn is_empty(&self) -> bool {
        self.cells().is_empty()
    }

    pub fn element(
        &self,
        index: usize,
    ) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
        self.cell(index).map(ScalarCell::read).transpose()
    }

    pub(crate) fn cells(&self) -> &[ScalarCell] {
        self.elements.cells()
    }

    pub(crate) fn cell(&self, index: usize) -> Option<&ScalarCell> {
        self.cells().get(index)
    }

    pub(crate) fn set_element(
        &mut self,
        index: usize,
        value: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        if self.cell(index).ok_or(malformed())?.scalar_type() != value.scalar_type()
            || !crate::engine::scalar_operations::terminal_scalar_belongs_to_type(&value)
        {
            return Err(malformed());
        }
        self.mutable_storage()?.cells_mut()[index].write(value)
    }

    pub(crate) fn prepare_resident_install(
        &mut self,
        index: usize,
        resident: &ScalarCell,
    ) -> Result<(), TerminalInterpretError> {
        let previous = self.cell(index).ok_or(malformed())?;
        if !matches!(resident, ScalarCell::Resident { .. })
            || previous.scalar_type() != resident.scalar_type()
            || previous.read()? != resident.read()?
            || (matches!(previous, ScalarCell::Resident { .. }) && previous != resident)
        {
            return Err(malformed());
        }
        self.mutable_storage()?;
        Ok(())
    }

    pub(crate) fn install_resident(
        &mut self,
        index: usize,
        resident: ScalarCell,
    ) -> Result<(), TerminalInterpretError> {
        self.prepare_resident_install(index, &resident)?;
        Rc::get_mut(&mut self.elements)
            .ok_or(malformed())?
            .cells_mut()[index] = resident;
        Ok(())
    }

    pub(crate) fn collect(
        structural_type: StructuralTypeId,
        qualifications: Vec<semantic_vocabulary::StructuralDomainId>,
        count: u64,
        values: impl IntoIterator<Item = Result<TerminalScalarValue, TerminalInterpretError>>,
        account: Option<&build_model::accounting::EvaluationInvocationAccount>,
    ) -> Result<Self, TerminalInterpretError> {
        Ok(Self {
            storage_identity: None,
            qualifications,
            projected_qualifications: Vec::new(),
            structural_type,
            elements: Rc::new(ScalarArrayStorage::collect(
                count,
                values.into_iter().map(|value| value.map(ScalarCell::Local)),
                account,
            )?),
        })
    }

    pub(crate) fn snapshot(&self) -> Result<TerminalScalarArrayValue, TerminalInterpretError> {
        Ok(TerminalScalarArrayValue {
            storage_identity: None,
            qualifications: self.qualifications.clone(),
            projected_qualifications: self.projected_qualifications.clone(),
            structural_type: self.structural_type,
            elements: Arc::new(self.elements.observe()?),
        })
    }

    fn mutable_storage(
        &mut self,
    ) -> Result<&mut ScalarArrayStorage<ScalarCell>, TerminalInterpretError> {
        if Rc::get_mut(&mut self.elements).is_none() {
            self.elements = Rc::new(self.elements.copy_for_mutation()?);
        }
        Rc::get_mut(&mut self.elements).ok_or(malformed())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TerminalScalarArrayResult {
    pub value: TerminalScalarArrayValue,
}

impl TerminalExecution<'_> {
    pub(crate) fn prepare_scalar_array_argument(
        &self,
        machine: &TerminalMachine,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
    ) -> Result<TerminalScalarArrayValue, TerminalInterpretError> {
        if parameter.access != StructuralAccess::Owned
            || argument.access != StructuralAccess::Owned
            || parameter.multiplicity != StructuralMultiplicity::Unrestricted
            || machine
                .entry_claims
                .iter()
                .any(|claim| claim.input == parameter.place)
            || machine
                .content_entry_claims
                .iter()
                .any(|claim| claim.input.root == parameter.place)
        {
            return Err(malformed());
        }
        let mut snapshot = self.scalar_array_snapshot(argument, parameter.structural_type)?;
        self.validate_scalar_array_qualifications(&snapshot, &parameter.qualifications)?;
        snapshot.qualifications = parameter.qualifications.clone();
        snapshot.projected_qualifications = parameter.projected_qualifications.clone();
        Ok(snapshot)
    }

    pub(crate) fn validate_scalar_array_qualifications(
        &self,
        snapshot: &TerminalScalarArrayValue,
        qualifications: &[semantic_vocabulary::StructuralDomainId],
    ) -> Result<(), TerminalInterpretError> {
        self.validate_scalar_array_contents_qualifications(
            snapshot.structural_type,
            snapshot.elements().iter().map(|value| value.scalar_type()),
            qualifications,
        )
    }

    pub(crate) fn validate_scalar_array_contents_qualifications(
        &self,
        structural_type: StructuralTypeId,
        mut elements: impl ExactSizeIterator<Item = ScalarType>,
        qualifications: &[semantic_vocabulary::StructuralDomainId],
    ) -> Result<(), TerminalInterpretError> {
        let (scalar_type, count) = self
            .structural_types()
            .scalar_array_leaf_shape(structural_type)
            .ok_or(malformed())?;
        if u64::try_from(elements.len()).ok() != Some(count)
            || elements.any(|element_type| element_type != scalar_type)
        {
            return Err(malformed());
        }
        self.validate_structural_array_qualifications(structural_type, qualifications)
    }

    fn validate_structural_array_qualifications(
        &self,
        structural_type: StructuralTypeId,
        qualifications: &[semantic_vocabulary::StructuralDomainId],
    ) -> Result<(), TerminalInterpretError> {
        if qualifications.is_empty() {
            return Ok(());
        }
        let domains = &self.program.catalogs.types.structural_domains;
        if qualifications.iter().any(|domain| {
            !domains.iter().any(|declaration| {
                declaration.id == *domain && declaration.carrier == structural_type
            })
        }) {
            return Err(malformed());
        }
        Ok(())
    }

    pub(crate) fn scalar_array_snapshot(
        &self,
        argument: &StructuralArgument,
        structural_type: StructuralTypeId,
    ) -> Result<TerminalScalarArrayValue, TerminalInterpretError> {
        let (scalar_type, count) = self
            .structural_types()
            .scalar_array_leaf_shape(structural_type)
            .ok_or(malformed())?;
        let Some(value) = argument
            .path
            .is_empty()
            .then(|| self.scalar_array_values.get(&argument.place))
            .flatten()
        else {
            return self.stored_scalar_array_copy(argument, structural_type, scalar_type, count);
        };
        if value.structural_type != structural_type
            || u64::try_from(value.len()).ok() != Some(count)
            || value
                .cells()
                .iter()
                .any(|cell| cell.scalar_type() != scalar_type)
            || crate::engine::custody::place_is_claimed(&self.live_claims, argument.place)
            || self.structural_values.contains_key(&argument.place)
        {
            return Err(malformed());
        }
        value.snapshot()
    }

    pub(crate) fn publish_packed_scalar_array(
        &mut self,
        place: semantic_vocabulary::PlaceId,
        structural_type: StructuralTypeId,
        count: u64,
        values: impl IntoIterator<Item = Result<TerminalScalarValue, TerminalInterpretError>>,
    ) -> Result<(), TerminalInterpretError> {
        let packed = PackedScalarArrayValue::collect(
            structural_type,
            Vec::new(),
            count,
            values,
            self.account.as_ref(),
        )?;
        self.scalar_array_values.publish_packed(place, packed)
    }

    /// Stream elements of a scalar array directly from packed runtime cells or
    /// stored leaf storage without allocating an intermediate `TerminalScalarArrayValue`
    /// snapshot (`Arc` + `Vec` + cloned qualification lists).
    pub(crate) fn visit_scalar_array_elements(
        &self,
        argument: &StructuralArgument,
        structural_type: StructuralTypeId,
        expected_len: Option<usize>,
        mut visit: impl FnMut(usize, TerminalScalarValue) -> Result<(), TerminalInterpretError>,
    ) -> Result<usize, TerminalInterpretError> {
        let (scalar_type, count) = self
            .structural_types()
            .scalar_array_leaf_shape(structural_type)
            .ok_or(malformed())?;
        let leaf_count = usize::try_from(count).map_err(|_| malformed())?;
        if let Some(required_len) = expected_len
            && leaf_count != required_len
        {
            return Err(malformed());
        }
        if argument.path.is_empty()
            && let Some(value) = self.scalar_array_values.get(&argument.place)
        {
            if value.structural_type != structural_type
                || value.len() != leaf_count
                || value
                    .cells()
                    .iter()
                    .any(|cell| cell.scalar_type() != scalar_type)
                || crate::engine::custody::place_is_claimed(&self.live_claims, argument.place)
                || self.structural_values.contains_key(&argument.place)
            {
                return Err(malformed());
            }
            for (element_index, cell) in value.cells().iter().enumerate() {
                visit(element_index, cell.read()?)?;
            }
            return Ok(leaf_count);
        }
        self.visit_stored_scalar_array_elements(
            argument,
            structural_type,
            scalar_type,
            count,
            visit,
        )?;
        Ok(leaf_count)
    }

    fn verify_stored_empty_scalar_array(
        &self,
        argument: &StructuralArgument,
        root_type: StructuralTypeId,
        structural_type: StructuralTypeId,
    ) -> Result<(), TerminalInterpretError> {
        let types = self.structural_types();
        let initialized = if let Some(array) = self.scalar_array_values.get(&argument.place) {
            array.structural_type == root_type
                && types
                    .scalar_array_leaf_shape(root_type)
                    .is_some_and(|(_, count)| count == 0 && array.is_empty())
        } else {
            let selected = self.resolve_live_storage_projection(
                argument.place,
                &argument.path,
                StructuralAccess::SharedBorrow,
            )?;
            if let Some(loan) = selected.array_loan {
                loan.initialized_empty_scalar_array(self, &[], structural_type)?
            } else {
                if selected.value.structural_type != structural_type {
                    return Err(malformed());
                }
                self.initialized_empty_scalar_array(
                    &crate::boundary::values::StructuralRuntimePlace::from(&selected.value),
                    structural_type,
                )?
            }
        };
        if !initialized {
            return Err(malformed());
        }
        Ok(())
    }

    fn visit_stored_scalar_array_elements(
        &self,
        argument: &StructuralArgument,
        structural_type: StructuralTypeId,
        scalar_type: ScalarType,
        count: u64,
        mut visit: impl FnMut(usize, TerminalScalarValue) -> Result<(), TerminalInterpretError>,
    ) -> Result<(), TerminalInterpretError> {
        let types = self.structural_types();
        let root_type = self.live_structural_type(argument.place)?;
        if crate::engine::custody::resolve_structural_path_type(&types, root_type, &argument.path)?
            != structural_type
        {
            return Err(malformed());
        }
        if count == 0 {
            return self.verify_stored_empty_scalar_array(argument, root_type, structural_type);
        }
        let mut dimensions = Vec::new();
        let mut current = structural_type;
        while let Some(StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        }) = types.get(&current).map(|declaration| &declaration.shape)
        {
            dimensions.push(*length);
            current = *element;
        }
        let mut path = argument.path.clone();
        let prefix = path.len();
        for leaf in 0..count {
            path.truncate(prefix);
            let mut remainder = leaf;
            let mut stride = count;
            for length in &dimensions {
                stride /= length;
                path.push(StructuralPathSegment::FixedIndex(remainder / stride));
                remainder %= stride;
            }
            let value = self.read_primitive_place(argument.place, &path, scalar_type)?;
            visit(usize::try_from(leaf).map_err(|_| malformed())?, value)?;
        }
        Ok(())
    }

    fn stored_scalar_array_copy(
        &self,
        argument: &StructuralArgument,
        structural_type: StructuralTypeId,
        scalar_type: ScalarType,
        count: u64,
    ) -> Result<TerminalScalarArrayValue, TerminalInterpretError> {
        let types = self.structural_types();
        let root_type = self.live_structural_type(argument.place)?;
        if crate::engine::custody::resolve_structural_path_type(&types, root_type, &argument.path)?
            != structural_type
        {
            return Err(malformed());
        }
        if count == 0 {
            self.verify_stored_empty_scalar_array(argument, root_type, structural_type)?;
            return TerminalScalarArrayValue::collect(
                structural_type,
                Vec::new(),
                0,
                std::iter::empty(),
                self.account.as_ref(),
            );
        }
        let mut dimensions = Vec::new();
        let mut current = structural_type;
        while let Some(StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        }) = types.get(&current).map(|declaration| &declaration.shape)
        {
            dimensions.push(*length);
            current = *element;
        }
        let mut path = argument.path.clone();
        let prefix = path.len();
        let elements = (0..count).map(|leaf| {
            path.truncate(prefix);
            let mut remainder = leaf;
            let mut stride = count;
            for length in &dimensions {
                stride /= length;
                path.push(StructuralPathSegment::FixedIndex(remainder / stride));
                remainder %= stride;
            }
            self.read_primitive_place(argument.place, &path, scalar_type)
        });
        TerminalScalarArrayValue::collect(
            structural_type,
            Vec::new(),
            count,
            elements,
            self.account.as_ref(),
        )
    }

    pub(crate) fn initialized_empty_scalar_array(
        &self,
        home: &crate::boundary::values::StructuralRuntimePlace,
        structural_type: StructuralTypeId,
    ) -> Result<bool, TerminalInterpretError> {
        self.array_initialization.initialized(
            &self.structural_types(),
            &self.structural_byte_storage,
            home,
            structural_type,
        )
    }

    fn packed_input_lanes<const N: usize>(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<semantic_vocabulary::IntegerType>,
    ) -> Result<[i16; N], TerminalInterpretError> {
        if source.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let root = self.live_structural_type(source.place)?;
        let source_type = crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root,
            &source.path,
        )?;
        let integer = valid_type(source_type).ok_or(malformed())?;
        let mut lanes = [0_i16; N];
        self.visit_scalar_array_elements(source, source_type, None, |lane_index, value| {
            let lane = lanes.get_mut(lane_index).ok_or(malformed())?;
            let TerminalScalarValue::Integer { scalar_type, value } = value else {
                return Err(malformed());
            };
            if scalar_type != integer {
                return Err(malformed());
            }
            *lane = match (integer.sign(), value) {
                (
                    semantic_vocabulary::IntegerSign::Signed,
                    semantic_vocabulary::IntegerValue::Signed(value),
                ) => i16::try_from(value).map_err(|_| malformed())?,
                (
                    semantic_vocabulary::IntegerSign::Unsigned,
                    semantic_vocabulary::IntegerValue::Unsigned(value),
                ) => i16::from(u8::try_from(value).map_err(|_| malformed())?),
                _ => return Err(malformed()),
            };
            Ok(())
        })?;
        Ok(lanes)
    }

    fn packed_input_u64_lanes<const N: usize>(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<semantic_vocabulary::IntegerType>,
    ) -> Result<[u64; N], TerminalInterpretError> {
        if source.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let root = self.live_structural_type(source.place)?;
        let source_type = crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root,
            &source.path,
        )?;
        let integer = valid_type(source_type).ok_or(malformed())?;
        let mut lanes = [0_u64; N];
        self.visit_scalar_array_elements(source, source_type, Some(N), |lane_index, value| {
            let TerminalScalarValue::Integer { scalar_type, value } = value else {
                return Err(malformed());
            };
            if scalar_type != integer {
                return Err(malformed());
            }
            let semantic_vocabulary::IntegerValue::Unsigned(v) = value else {
                return Err(malformed());
            };
            lanes[lane_index] = u64::try_from(v).map_err(|_| malformed())?;
            Ok(())
        })?;
        Ok(lanes)
    }

    fn packed_input_f32_vec(
        &self,
        source: &StructuralArgument,
        expected_len: usize,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<semantic_vocabulary::ScalarType>,
    ) -> Result<Vec<f32>, TerminalInterpretError> {
        if source.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let root = self.live_structural_type(source.place)?;
        let source_type = crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root,
            &source.path,
        )?;
        valid_type(source_type).ok_or(malformed())?;
        let mut lanes = Vec::with_capacity(expected_len);
        self.visit_scalar_array_elements(
            source,
            source_type,
            Some(expected_len),
            |_, value| {
                let TerminalScalarValue::IeeeFloat(
                    semantic_vocabulary::IeeeFloatValue::Binary32(bits),
                ) = value
                else {
                    return Err(malformed());
                };
                lanes.push(f32::from_bits(bits));
                Ok(())
            },
        )?;
        Ok(lanes)
    }

    fn packed_input_f32_lanes(
        &self,
        source: &StructuralArgument,
    ) -> Result<[f32; 4], TerminalInterpretError> {
        if source.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let root = self.live_structural_type(source.place)?;
        let source_type = crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root,
            &source.path,
        )?;
        terminal_semantics::packed_float_array_type(self.structural_types(), source_type)
            .ok_or(malformed())?;
        let mut lanes = [0.0_f32; 4];
        self.visit_scalar_array_elements(source, source_type, Some(4), |lane_index, value| {
            let TerminalScalarValue::IeeeFloat(semantic_vocabulary::IeeeFloatValue::Binary32(bits)) =
                value
            else {
                return Err(malformed());
            };
            lanes[lane_index] = f32::from_bits(bits);
            Ok(())
        })?;
        Ok(lanes)
    }

    fn packed_input_f64_lanes(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<semantic_vocabulary::ScalarType>,
    ) -> Result<[f64; 2], TerminalInterpretError> {
        if source.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let root = self.live_structural_type(source.place)?;
        let source_type = crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root,
            &source.path,
        )?;
        valid_type(source_type).ok_or(malformed())?;
        let mut lanes = [0.0_f64; 2];
        self.visit_scalar_array_elements(source, source_type, Some(2), |lane_index, value| {
            let TerminalScalarValue::IeeeFloat(semantic_vocabulary::IeeeFloatValue::Binary64(bits)) =
                value
            else {
                return Err(malformed());
            };
            lanes[lane_index] = f64::from_bits(bits);
            Ok(())
        })?;
        Ok(lanes)
    }

    fn packed_input_i64_lanes<const N: usize>(
        &self,
        source: &StructuralArgument,
        valid_type: impl FnOnce(StructuralTypeId) -> Option<semantic_vocabulary::IntegerType>,
    ) -> Result<[i64; N], TerminalInterpretError> {
        if source.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let root = self.live_structural_type(source.place)?;
        let source_type = crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root,
            &source.path,
        )?;
        let integer = valid_type(source_type).ok_or(malformed())?;
        let mut lanes = [0_i64; N];
        self.visit_scalar_array_elements(source, source_type, Some(N), |lane_index, value| {
            let TerminalScalarValue::Integer { scalar_type, value } = value else {
                return Err(malformed());
            };
            if scalar_type != integer {
                return Err(malformed());
            }
            let semantic_vocabulary::IntegerValue::Signed(v) = value else {
                return Err(malformed());
            };
            lanes[lane_index] = i64::try_from(v).map_err(|_| malformed())?;
            Ok(())
        })?;
        Ok(lanes)
    }

    pub(crate) fn execute_packed_float(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<(), TerminalInterpretError> {
        use semantic_vocabulary::{
            PackedFloatBinaryOperation, PackedFloatTernaryOperation, PackedFloatUnaryOperation,
        };
        use terminal_psi::OperationKind;
        use terminal_semantics::PackedFloatRole;
        let result = operation.result.structural().ok_or(malformed())?;
        if !result.is_unrestricted_plain()
            || !result.additional_input_qualifications.is_empty()
            || !result.qualification_establishments.is_empty()
            || self.structural_values.contains_key(&result.place)
            || self.scalar_array_values.contains_key(&result.place)
        {
            return Err(malformed());
        }
        if let OperationKind::PackedFloatBinary {
            operation:
                op @ (PackedFloatBinaryOperation::AddF64x2
                | PackedFloatBinaryOperation::SubF64x2
                | PackedFloatBinaryOperation::MulF64x2
                | PackedFloatBinaryOperation::DivF64x2
                | PackedFloatBinaryOperation::MinF64x2
                | PackedFloatBinaryOperation::MaxF64x2),
            left,
            right,
        } = &operation.kind
        {
            terminal_semantics::packed_float_binary_operand_type(
                self.structural_types(),
                result.structural_type,
                *op,
                PackedFloatRole::Result,
            )
            .ok_or(malformed())?;
            let l = self.packed_input_f64_lanes(left, |ty| {
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::FirstInput,
                )
            })?;
            let r = self.packed_input_f64_lanes(right, |ty| {
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::SecondInput,
                )
            })?;
            let out_vals = [0usize, 1].map(|i| match op {
                PackedFloatBinaryOperation::AddF64x2 => l[i] + r[i],
                PackedFloatBinaryOperation::SubF64x2 => l[i] - r[i],
                PackedFloatBinaryOperation::MulF64x2 => l[i] * r[i],
                PackedFloatBinaryOperation::DivF64x2 => l[i] / r[i],
                PackedFloatBinaryOperation::MinF64x2 => ieee_min_num_f64(l[i], r[i]),
                PackedFloatBinaryOperation::MaxF64x2 => ieee_max_num_f64(l[i], r[i]),
                PackedFloatBinaryOperation::AddF32x4
                | PackedFloatBinaryOperation::SubF32x4
                | PackedFloatBinaryOperation::MulF32x4
                | PackedFloatBinaryOperation::AddF32x8
                | PackedFloatBinaryOperation::AddF32x16
                | PackedFloatBinaryOperation::SubF32x8
                | PackedFloatBinaryOperation::MulF32x8
                | PackedFloatBinaryOperation::MulF32x16
                | PackedFloatBinaryOperation::DivF32x4
                | PackedFloatBinaryOperation::CmpEqF32x4
                | PackedFloatBinaryOperation::CmpLtF32x4
                | PackedFloatBinaryOperation::CmpLeF32x4
                | PackedFloatBinaryOperation::CmpEqF64x2
                | PackedFloatBinaryOperation::CmpLtF64x2
                | PackedFloatBinaryOperation::CmpLeF64x2
                | PackedFloatBinaryOperation::MinF32x4
                | PackedFloatBinaryOperation::MaxF32x4
                | PackedFloatBinaryOperation::MinF32x8
                | PackedFloatBinaryOperation::MaxF32x8
                | PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8
                | PackedFloatBinaryOperation::CmpEqF32x8
                | PackedFloatBinaryOperation::CmpLtF32x8
                | PackedFloatBinaryOperation::CmpLeF32x8 => unreachable!(),
            });
            let elements = out_vals.into_iter().map(|v| {
                Ok(TerminalScalarValue::IeeeFloat(
                    semantic_vocabulary::IeeeFloatValue::Binary64(v.to_bits()),
                ))
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                2,
                elements,
            );
        }
        if let OperationKind::PackedFloatBinary {
            operation:
                op @ (PackedFloatBinaryOperation::CmpEqF32x4
                | PackedFloatBinaryOperation::CmpLtF32x4
                | PackedFloatBinaryOperation::CmpLeF32x4
                | PackedFloatBinaryOperation::CmpEqF32x8
                | PackedFloatBinaryOperation::CmpLtF32x8
                | PackedFloatBinaryOperation::CmpLeF32x8),
            left,
            right,
        } = &operation.kind
        {
            let lane_count = if matches!(
                op,
                PackedFloatBinaryOperation::CmpEqF32x8
                    | PackedFloatBinaryOperation::CmpLtF32x8
                    | PackedFloatBinaryOperation::CmpLeF32x8
            ) {
                8
            } else {
                4
            };
            let ScalarType::Integer(result_int) =
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    result.structural_type,
                    *op,
                    PackedFloatRole::Result,
                )
                .ok_or(malformed())?
            else {
                return Err(malformed());
            };
            let l = self.packed_input_f32_vec(left, lane_count, |ty| {
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::FirstInput,
                )
            })?;
            let r = self.packed_input_f32_vec(right, lane_count, |ty| {
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::SecondInput,
                )
            })?;
            let elements = (0..lane_count).map(|i| {
                let matched = match op {
                    PackedFloatBinaryOperation::CmpEqF32x4
                    | PackedFloatBinaryOperation::CmpEqF32x8 => l[i] == r[i],
                    PackedFloatBinaryOperation::CmpLtF32x4
                    | PackedFloatBinaryOperation::CmpLtF32x8 => l[i] < r[i],
                    PackedFloatBinaryOperation::CmpLeF32x4
                    | PackedFloatBinaryOperation::CmpLeF32x8 => l[i] <= r[i],
                    PackedFloatBinaryOperation::AddF32x4
                    | PackedFloatBinaryOperation::SubF32x4
                    | PackedFloatBinaryOperation::MulF32x4
                    | PackedFloatBinaryOperation::AddF32x8
                    | PackedFloatBinaryOperation::AddF32x16
                    | PackedFloatBinaryOperation::SubF32x8
                    | PackedFloatBinaryOperation::MulF32x8
                    | PackedFloatBinaryOperation::MulF32x16
                    | PackedFloatBinaryOperation::DivF32x4
                    | PackedFloatBinaryOperation::AddF64x2
                    | PackedFloatBinaryOperation::SubF64x2
                    | PackedFloatBinaryOperation::MulF64x2
                    | PackedFloatBinaryOperation::DivF64x2
                    | PackedFloatBinaryOperation::CmpEqF64x2
                    | PackedFloatBinaryOperation::CmpLtF64x2
                    | PackedFloatBinaryOperation::CmpLeF64x2
                    | PackedFloatBinaryOperation::MinF32x4
                    | PackedFloatBinaryOperation::MaxF32x4
                    | PackedFloatBinaryOperation::MinF64x2
                    | PackedFloatBinaryOperation::MaxF64x2
                    | PackedFloatBinaryOperation::MinF32x8
                    | PackedFloatBinaryOperation::MaxF32x8
                    | PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8 => unreachable!(),
                };
                let bits = if matched { u128::from(u32::MAX) } else { 0 };
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(bits),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                lane_count as u64,
                elements,
            );
        }
        if let OperationKind::PackedFloatBinary {
            operation:
                op @ (PackedFloatBinaryOperation::CmpEqF64x2
                | PackedFloatBinaryOperation::CmpLtF64x2
                | PackedFloatBinaryOperation::CmpLeF64x2),
            left,
            right,
        } = &operation.kind
        {
            let ScalarType::Integer(result_int) =
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    result.structural_type,
                    *op,
                    PackedFloatRole::Result,
                )
                .ok_or(malformed())?
            else {
                return Err(malformed());
            };
            let l = self.packed_input_f64_lanes(left, |ty| {
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::FirstInput,
                )
            })?;
            let r = self.packed_input_f64_lanes(right, |ty| {
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::SecondInput,
                )
            })?;
            let elements = (0..2).map(|i| {
                let matched = match op {
                    PackedFloatBinaryOperation::CmpEqF64x2 => l[i] == r[i],
                    PackedFloatBinaryOperation::CmpLtF64x2 => l[i] < r[i],
                    PackedFloatBinaryOperation::CmpLeF64x2 => l[i] <= r[i],
                    PackedFloatBinaryOperation::AddF32x4
                    | PackedFloatBinaryOperation::SubF32x4
                    | PackedFloatBinaryOperation::MulF32x4
                    | PackedFloatBinaryOperation::AddF32x8
                    | PackedFloatBinaryOperation::AddF32x16
                    | PackedFloatBinaryOperation::SubF32x8
                    | PackedFloatBinaryOperation::MulF32x8
                    | PackedFloatBinaryOperation::MulF32x16
                    | PackedFloatBinaryOperation::DivF32x4
                    | PackedFloatBinaryOperation::AddF64x2
                    | PackedFloatBinaryOperation::SubF64x2
                    | PackedFloatBinaryOperation::MulF64x2
                    | PackedFloatBinaryOperation::DivF64x2
                    | PackedFloatBinaryOperation::CmpEqF32x4
                    | PackedFloatBinaryOperation::CmpLtF32x4
                    | PackedFloatBinaryOperation::CmpLeF32x4
                    | PackedFloatBinaryOperation::MinF32x4
                    | PackedFloatBinaryOperation::MaxF32x4
                    | PackedFloatBinaryOperation::MinF64x2
                    | PackedFloatBinaryOperation::MaxF64x2
                    | PackedFloatBinaryOperation::MinF32x8
                    | PackedFloatBinaryOperation::MaxF32x8
                    | PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8
                    | PackedFloatBinaryOperation::CmpEqF32x8
                    | PackedFloatBinaryOperation::CmpLtF32x8
                    | PackedFloatBinaryOperation::CmpLeF32x8 => unreachable!(),
                };
                let bits = if matched { u128::from(u64::MAX) } else { 0 };
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(bits),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                2,
                elements,
            );
        }
        if let Some(outcome) = self.try_execute_packed_wave_z2_float(result, &operation.kind) {
            return outcome;
        }
        if let OperationKind::PackedFloatUnary {
            operation:
                op @ (PackedFloatUnaryOperation::ConvertF32x4ToI32x4Saturating
                | PackedFloatUnaryOperation::ConvertF32x8ToI32x8Saturating),
            source,
        } = &operation.kind
        {
            let lanes = if matches!(op, PackedFloatUnaryOperation::ConvertF32x8ToI32x8Saturating) {
                8
            } else {
                4
            };
            let ScalarType::Integer(result_int) =
                terminal_semantics::packed_float_unary_operand_type(
                    self.structural_types(),
                    result.structural_type,
                    *op,
                    PackedFloatRole::Result,
                )
                .ok_or(malformed())?
            else {
                return Err(malformed());
            };
            let s = self.packed_input_f32_vec(source, lanes, |ty| {
                terminal_semantics::packed_float_unary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::FirstInput,
                )
            })?;
            let elements = (0..lanes).map(|i| {
                let v = s[i];
                let lane: i32 = if v.is_nan() {
                    0
                } else if v >= 2_147_483_648.0_f32 {
                    i32::MAX
                } else if v <= -2_147_483_648.0_f32 {
                    i32::MIN
                } else {
                    v as i32
                };
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(lane)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                lanes as u64,
                elements,
            );
        }
        if let OperationKind::PackedFloatUnary {
            operation: op @ PackedFloatUnaryOperation::SqrtF64x2,
            source,
        } = &operation.kind
        {
            terminal_semantics::packed_float_unary_operand_type(
                self.structural_types(),
                result.structural_type,
                *op,
                PackedFloatRole::Result,
            )
            .ok_or(malformed())?;
            let s = self.packed_input_f64_lanes(source, |ty| {
                terminal_semantics::packed_float_unary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::FirstInput,
                )
            })?;
            let out_vals = [s[0].sqrt(), s[1].sqrt()];
            let elements = out_vals.into_iter().map(|v| {
                Ok(TerminalScalarValue::IeeeFloat(
                    semantic_vocabulary::IeeeFloatValue::Binary64(v.to_bits()),
                ))
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                2,
                elements,
            );
        }
        if let OperationKind::PackedFloatTernary {
            operation: op @ PackedFloatTernaryOperation::FmaF64x2,
            a,
            b,
            c,
        } = &operation.kind
        {
            terminal_semantics::packed_float_ternary_operand_type(
                self.structural_types(),
                result.structural_type,
                *op,
                PackedFloatRole::Result,
            )
            .ok_or(malformed())?;
            let va = self.packed_input_f64_lanes(a, |ty| {
                terminal_semantics::packed_float_ternary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::FirstInput,
                )
            })?;
            let vb = self.packed_input_f64_lanes(b, |ty| {
                terminal_semantics::packed_float_ternary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::SecondInput,
                )
            })?;
            let vc = self.packed_input_f64_lanes(c, |ty| {
                terminal_semantics::packed_float_ternary_operand_type(
                    self.structural_types(),
                    ty,
                    *op,
                    PackedFloatRole::ThirdInput,
                )
            })?;
            let out_vals = [va[0].mul_add(vb[0], vc[0]), va[1].mul_add(vb[1], vc[1])];
            let elements = out_vals.into_iter().map(|v| {
                Ok(TerminalScalarValue::IeeeFloat(
                    semantic_vocabulary::IeeeFloatValue::Binary64(v.to_bits()),
                ))
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                2,
                elements,
            );
        }
        let out_vals: Vec<f32> = match &operation.kind {
            OperationKind::PackedFloatBinary {
                operation: op,
                left,
                right,
            } => {
                terminal_semantics::packed_float_binary_operand_type(
                    self.structural_types(),
                    result.structural_type,
                    *op,
                    PackedFloatRole::Result,
                )
                .ok_or(malformed())?;
                match op {
                    PackedFloatBinaryOperation::AddF64x2
                    | PackedFloatBinaryOperation::SubF64x2
                    | PackedFloatBinaryOperation::MulF64x2
                    | PackedFloatBinaryOperation::DivF64x2
                    | PackedFloatBinaryOperation::CmpEqF32x4
                    | PackedFloatBinaryOperation::CmpLtF32x4
                    | PackedFloatBinaryOperation::CmpLeF32x4
                    | PackedFloatBinaryOperation::CmpEqF64x2
                    | PackedFloatBinaryOperation::CmpLtF64x2
                    | PackedFloatBinaryOperation::CmpLeF64x2
                    | PackedFloatBinaryOperation::MinF64x2
                    | PackedFloatBinaryOperation::MaxF64x2 => unreachable!(),
                    PackedFloatBinaryOperation::AddF32x4
                    | PackedFloatBinaryOperation::SubF32x4
                    | PackedFloatBinaryOperation::MulF32x4
                    | PackedFloatBinaryOperation::DivF32x4
                    | PackedFloatBinaryOperation::MinF32x4
                    | PackedFloatBinaryOperation::MaxF32x4 => {
                        let l = self.packed_input_f32_lanes(left)?;
                        let r = self.packed_input_f32_lanes(right)?;
                        let mut out = Vec::with_capacity(4);
                        for i in 0..4 {
                            out.push(match op {
                                PackedFloatBinaryOperation::AddF32x4 => l[i] + r[i],
                                PackedFloatBinaryOperation::SubF32x4 => l[i] - r[i],
                                PackedFloatBinaryOperation::MulF32x4 => l[i] * r[i],
                                PackedFloatBinaryOperation::DivF32x4 => l[i] / r[i],
                                PackedFloatBinaryOperation::MinF32x4 => {
                                    ieee_min_num_f32(l[i], r[i])
                                }
                                PackedFloatBinaryOperation::MaxF32x4 => {
                                    ieee_max_num_f32(l[i], r[i])
                                }
                                PackedFloatBinaryOperation::AddF32x8
                                | PackedFloatBinaryOperation::AddF32x16
                                | PackedFloatBinaryOperation::SubF32x8
                                | PackedFloatBinaryOperation::MulF32x8
                                | PackedFloatBinaryOperation::MulF32x16
                                | PackedFloatBinaryOperation::AddF64x2
                                | PackedFloatBinaryOperation::SubF64x2
                                | PackedFloatBinaryOperation::MulF64x2
                                | PackedFloatBinaryOperation::DivF64x2
                                | PackedFloatBinaryOperation::CmpEqF32x4
                                | PackedFloatBinaryOperation::CmpLtF32x4
                                | PackedFloatBinaryOperation::CmpLeF32x4
                                | PackedFloatBinaryOperation::CmpEqF64x2
                                | PackedFloatBinaryOperation::CmpLtF64x2
                                | PackedFloatBinaryOperation::CmpLeF64x2
                                | PackedFloatBinaryOperation::MinF64x2
                                | PackedFloatBinaryOperation::MaxF64x2
                                | PackedFloatBinaryOperation::MinF32x8
                                | PackedFloatBinaryOperation::MaxF32x8
                                | PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8
                                | PackedFloatBinaryOperation::CmpEqF32x8
                                | PackedFloatBinaryOperation::CmpLtF32x8
                                | PackedFloatBinaryOperation::CmpLeF32x8 => unreachable!(),
                            });
                        }
                        out
                    }
                    PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8 => {
                        let left_lanes = self.packed_input_f32_vec(left, 4, |ty| {
                            terminal_semantics::packed_float_binary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        let right_lanes = self.packed_input_f32_vec(right, 4, |ty| {
                            terminal_semantics::packed_float_binary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::SecondInput,
                            )
                        })?;
                        let mut result_lanes = Vec::with_capacity(8);
                        result_lanes.extend_from_slice(&left_lanes);
                        result_lanes.extend_from_slice(&right_lanes);
                        result_lanes
                    }
                    PackedFloatBinaryOperation::AddF32x16
                    | PackedFloatBinaryOperation::MulF32x16
                    | PackedFloatBinaryOperation::AddF32x8
                    | PackedFloatBinaryOperation::SubF32x8
                    | PackedFloatBinaryOperation::MulF32x8
                    | PackedFloatBinaryOperation::MinF32x8
                    | PackedFloatBinaryOperation::MaxF32x8 => {
                        let lane_count = if matches!(
                            op,
                            PackedFloatBinaryOperation::AddF32x16
                                | PackedFloatBinaryOperation::MulF32x16
                        ) {
                            16
                        } else {
                            8
                        };
                        let left_lanes = self.packed_input_f32_vec(left, lane_count, |ty| {
                            terminal_semantics::packed_float_binary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        let right_lanes = self.packed_input_f32_vec(right, lane_count, |ty| {
                            terminal_semantics::packed_float_binary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::SecondInput,
                            )
                        })?;
                        let mut result_lanes = Vec::with_capacity(lane_count);
                        for lane_index in 0..lane_count {
                            result_lanes.push(match op {
                                PackedFloatBinaryOperation::AddF32x16
                                | PackedFloatBinaryOperation::AddF32x8 => {
                                    left_lanes[lane_index] + right_lanes[lane_index]
                                }
                                PackedFloatBinaryOperation::SubF32x8 => {
                                    left_lanes[lane_index] - right_lanes[lane_index]
                                }
                                PackedFloatBinaryOperation::MulF32x16
                                | PackedFloatBinaryOperation::MulF32x8 => {
                                    left_lanes[lane_index] * right_lanes[lane_index]
                                }
                                PackedFloatBinaryOperation::MinF32x8 => ieee_min_num_f32(
                                    left_lanes[lane_index],
                                    right_lanes[lane_index],
                                ),
                                PackedFloatBinaryOperation::MaxF32x8 => ieee_max_num_f32(
                                    left_lanes[lane_index],
                                    right_lanes[lane_index],
                                ),
                                PackedFloatBinaryOperation::AddF32x4
                                | PackedFloatBinaryOperation::SubF32x4
                                | PackedFloatBinaryOperation::MulF32x4
                                | PackedFloatBinaryOperation::DivF32x4
                                | PackedFloatBinaryOperation::AddF64x2
                                | PackedFloatBinaryOperation::SubF64x2
                                | PackedFloatBinaryOperation::MulF64x2
                                | PackedFloatBinaryOperation::DivF64x2
                                | PackedFloatBinaryOperation::CmpEqF32x4
                                | PackedFloatBinaryOperation::CmpLtF32x4
                                | PackedFloatBinaryOperation::CmpLeF32x4
                                | PackedFloatBinaryOperation::CmpEqF64x2
                                | PackedFloatBinaryOperation::CmpLtF64x2
                                | PackedFloatBinaryOperation::CmpLeF64x2
                                | PackedFloatBinaryOperation::MinF32x4
                                | PackedFloatBinaryOperation::MaxF32x4
                                | PackedFloatBinaryOperation::MinF64x2
                                | PackedFloatBinaryOperation::MaxF64x2
                                | PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8
                                | PackedFloatBinaryOperation::CmpEqF32x8
                                | PackedFloatBinaryOperation::CmpLtF32x8
                                | PackedFloatBinaryOperation::CmpLeF32x8 => unreachable!(),
                            });
                        }
                        result_lanes
                    }
                    PackedFloatBinaryOperation::CmpEqF32x8
                    | PackedFloatBinaryOperation::CmpLtF32x8
                    | PackedFloatBinaryOperation::CmpLeF32x8 => return Err(malformed()),
                }
            }
            OperationKind::PackedFloatUnary {
                operation: op,
                source,
            } => {
                terminal_semantics::packed_float_unary_operand_type(
                    self.structural_types(),
                    result.structural_type,
                    *op,
                    PackedFloatRole::Result,
                )
                .ok_or(malformed())?;
                match op {
                    PackedFloatUnaryOperation::SplatF32x8 => {
                        let x = self.packed_input_f32_vec(source, 1, |ty| {
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        vec![x[0]; 8]
                    }
                    PackedFloatUnaryOperation::HsumF32x8 => {
                        let a = self.packed_input_f32_vec(source, 8, |ty| {
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        let s = [a[0] + a[4], a[1] + a[5], a[2] + a[6], a[3] + a[7]];
                        vec![(s[0] + s[1]) + (s[2] + s[3])]
                    }
                    PackedFloatUnaryOperation::SqrtF32x4 => {
                        let a = self.packed_input_f32_vec(source, 4, |ty| {
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        vec![a[0].sqrt(), a[1].sqrt(), a[2].sqrt(), a[3].sqrt()]
                    }
                    PackedFloatUnaryOperation::NegF32x4 | PackedFloatUnaryOperation::NegF32x8 => {
                        let lanes = if matches!(op, PackedFloatUnaryOperation::NegF32x8) {
                            8
                        } else {
                            4
                        };
                        let a = self.packed_input_f32_vec(source, lanes, |ty| {
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        a.into_iter()
                            .map(|lane| f32::from_bits(lane.to_bits() ^ 0x8000_0000))
                            .collect()
                    }
                    PackedFloatUnaryOperation::LowHalfF32x8 => {
                        let a = self.packed_input_f32_vec(source, 8, |ty| {
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        a[0..4].to_vec()
                    }
                    PackedFloatUnaryOperation::HighHalfF32x8 => {
                        let a = self.packed_input_f32_vec(source, 8, |ty| {
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        a[4..8].to_vec()
                    }
                    PackedFloatUnaryOperation::ShuffleF32x4 { control } => {
                        let a = self.packed_input_f32_vec(source, 4, |ty| {
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        vec![
                            a[usize::from(control & 3)],
                            a[usize::from((control >> 2) & 3)],
                            a[usize::from((control >> 4) & 3)],
                            a[usize::from((control >> 6) & 3)],
                        ]
                    }
                    PackedFloatUnaryOperation::ConvertI32x4ToF32x4
                    | PackedFloatUnaryOperation::ConvertI32x8ToF32x8 => {
                        let lanes = if matches!(op, PackedFloatUnaryOperation::ConvertI32x8ToF32x8)
                        {
                            8
                        } else {
                            4
                        };
                        if source.access != StructuralAccess::SharedBorrow {
                            return Err(malformed());
                        }
                        let root = self.live_structural_type(source.place)?;
                        let source_type = crate::engine::custody::resolve_structural_path_type(
                            &self.structural_types(),
                            root,
                            &source.path,
                        )?;
                        let Some(ScalarType::Integer(integer)) =
                            terminal_semantics::packed_float_unary_operand_type(
                                self.structural_types(),
                                source_type,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        else {
                            return Err(malformed());
                        };
                        let mut out = Vec::with_capacity(lanes);
                        self.visit_scalar_array_elements(
                            source,
                            source_type,
                            Some(lanes),
                            |_, value| {
                                let TerminalScalarValue::Integer {
                                    scalar_type,
                                    value: semantic_vocabulary::IntegerValue::Signed(raw),
                                } = value
                                else {
                                    return Err(malformed());
                                };
                                if scalar_type != integer {
                                    return Err(malformed());
                                }
                                let lane = i32::try_from(raw).map_err(|_| malformed())?;
                                out.push(lane as f32);
                                Ok(())
                            },
                        )?;
                        out
                    }
                    PackedFloatUnaryOperation::SqrtF64x2
                    | PackedFloatUnaryOperation::ConvertF32x4ToI32x4Saturating
                    | PackedFloatUnaryOperation::ConvertF32x8ToI32x8Saturating
                    | PackedFloatUnaryOperation::ConvertF16x4ToF32x4
                    | PackedFloatUnaryOperation::ConvertF32x4ToF16x4
                    | PackedFloatUnaryOperation::ConvertF16x8ToF32x8
                    | PackedFloatUnaryOperation::ConvertF32x8ToF16x8
                    | PackedFloatUnaryOperation::AbsF32x4
                    | PackedFloatUnaryOperation::AbsF64x2
                    | PackedFloatUnaryOperation::NegF64x2
                    | PackedFloatUnaryOperation::HsumF32x4
                    | PackedFloatUnaryOperation::HminF32x4
                    | PackedFloatUnaryOperation::HmaxF32x4
                    | PackedFloatUnaryOperation::HsumF64x2
                    | PackedFloatUnaryOperation::HminF64x2
                    | PackedFloatUnaryOperation::HmaxF64x2
                    | PackedFloatUnaryOperation::LoadLeF32x4
                    | PackedFloatUnaryOperation::StoreLeF32x4
                    | PackedFloatUnaryOperation::LoadLeF64x2
                    | PackedFloatUnaryOperation::StoreLeF64x2 => unreachable!(),
                }
            }
            OperationKind::PackedFloatTernary {
                operation: op,
                a,
                b,
                c,
            } => {
                terminal_semantics::packed_float_ternary_operand_type(
                    self.structural_types(),
                    result.structural_type,
                    *op,
                    PackedFloatRole::Result,
                )
                .ok_or(malformed())?;
                match op {
                    PackedFloatTernaryOperation::FmaF32x4 => {
                        let va = self.packed_input_f32_lanes(a)?;
                        let vb = self.packed_input_f32_lanes(b)?;
                        let vc = self.packed_input_f32_lanes(c)?;
                        let mut out = Vec::with_capacity(4);
                        for i in 0..4 {
                            out.push(va[i].mul_add(vb[i], vc[i]));
                        }
                        out
                    }
                    PackedFloatTernaryOperation::FmaF32x8
                    | PackedFloatTernaryOperation::FmaF32x16 => {
                        let lane_count = if *op == PackedFloatTernaryOperation::FmaF32x16 {
                            16
                        } else {
                            8
                        };
                        let accumulator_lanes = self.packed_input_f32_vec(a, lane_count, |ty| {
                            terminal_semantics::packed_float_ternary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        })?;
                        let left_lanes = self.packed_input_f32_vec(b, lane_count, |ty| {
                            terminal_semantics::packed_float_ternary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::SecondInput,
                            )
                        })?;
                        let right_lanes = self.packed_input_f32_vec(c, lane_count, |ty| {
                            terminal_semantics::packed_float_ternary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::ThirdInput,
                            )
                        })?;
                        let mut result_lanes = Vec::with_capacity(lane_count);
                        for lane_index in 0..lane_count {
                            result_lanes.push(
                                left_lanes[lane_index].mul_add(
                                    right_lanes[lane_index],
                                    accumulator_lanes[lane_index],
                                ),
                            );
                        }
                        result_lanes
                    }
                    PackedFloatTernaryOperation::BitSelectF32x4
                    | PackedFloatTernaryOperation::BitSelectF32x8 => {
                        let lane_count =
                            if matches!(op, PackedFloatTernaryOperation::BitSelectF32x8) {
                                8
                            } else {
                                4
                            };
                        if a.access != StructuralAccess::SharedBorrow {
                            return Err(malformed());
                        }
                        let root = self.live_structural_type(a.place)?;
                        let mask_type = crate::engine::custody::resolve_structural_path_type(
                            &self.structural_types(),
                            root,
                            &a.path,
                        )?;
                        let Some(ScalarType::Integer(integer)) =
                            terminal_semantics::packed_float_ternary_operand_type(
                                self.structural_types(),
                                mask_type,
                                *op,
                                PackedFloatRole::FirstInput,
                            )
                        else {
                            return Err(malformed());
                        };
                        let mut mask_bits = vec![0u32; lane_count];
                        self.visit_scalar_array_elements(
                            a,
                            mask_type,
                            Some(lane_count),
                            |lane_index, value| {
                                let TerminalScalarValue::Integer {
                                    scalar_type,
                                    value: semantic_vocabulary::IntegerValue::Unsigned(raw),
                                } = value
                                else {
                                    return Err(malformed());
                                };
                                if scalar_type != integer {
                                    return Err(malformed());
                                }
                                mask_bits[lane_index] =
                                    u32::try_from(raw).map_err(|_| malformed())?;
                                Ok(())
                            },
                        )?;
                        let vt = self.packed_input_f32_vec(b, lane_count, |ty| {
                            terminal_semantics::packed_float_ternary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::SecondInput,
                            )
                        })?;
                        let vf = self.packed_input_f32_vec(c, lane_count, |ty| {
                            terminal_semantics::packed_float_ternary_operand_type(
                                self.structural_types(),
                                ty,
                                *op,
                                PackedFloatRole::ThirdInput,
                            )
                        })?;
                        let mut out = Vec::with_capacity(lane_count);
                        for i in 0..lane_count {
                            let m = mask_bits[i];
                            let bits = (vt[i].to_bits() & m) | (vf[i].to_bits() & !m);
                            out.push(f32::from_bits(bits));
                        }
                        out
                    }
                    PackedFloatTernaryOperation::FmaF64x2 => return Err(malformed()),
                }
            }
            OperationKind::CpuSupports { .. }
            | OperationKind::ActivateTaskRegister { .. }
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReloadSegmentDescriptors { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::BorrowAt { .. }
            | OperationKind::UpgradeMutability { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::GlobalDescriptorTable { .. }
            | OperationKind::FxState { .. }
            | OperationKind::EstablishAccessReference { .. }
            | OperationKind::EstablishReference { .. }
            | OperationKind::ReleaseReference { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::WriteOnlyPrimitiveStore { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteViewFieldStore { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::StructuralScalarFieldStore { .. }
            | OperationKind::MoveStructuralField { .. }
            | OperationKind::StoreStructuralField { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | OperationKind::MoveStructuralValue { .. }
            | OperationKind::DecomposeStructuralValue { .. }
            | OperationKind::TransformContent { .. }
            | OperationKind::StructuralLeafCopy { .. }
            | OperationKind::StructuralCaseLeafCopy { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::EstablishByteSequenceLiteral { .. }
            | OperationKind::ByteSequenceLength { .. }
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewRead { .. }
            | OperationKind::ElementViewSubslice { .. }
            | OperationKind::ElementViewFixedArray { .. }
            | OperationKind::ElementViewWrite { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::BooleanStructuralField { .. }
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::TrappingInteger { .. }
            | OperationKind::AtomicAccess { .. }
            | OperationKind::AtomicFence { .. } => return Err(malformed()),
        };
        let out_len = out_vals.len() as u64;
        let elements = out_vals.into_iter().map(|v| {
            Ok(TerminalScalarValue::IeeeFloat(
                semantic_vocabulary::IeeeFloatValue::Binary32(v.to_bits()),
            ))
        });
        self.publish_packed_scalar_array(result.place, result.structural_type, out_len, elements)
    }

    pub(crate) fn execute_packed_integer(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<(), TerminalInterpretError> {
        use semantic_vocabulary::{PackedIntegerBinaryOperation, PackedIntegerUnaryOperation};
        use terminal_psi::OperationKind;
        use terminal_semantics::PackedArrayRole;
        let result = operation.result.structural().ok_or(malformed())?;
        if !result.is_unrestricted_plain()
            || !result.additional_input_qualifications.is_empty()
            || !result.qualification_establishments.is_empty()
            || self.structural_values.contains_key(&result.place)
            || self.scalar_array_values.contains_key(&result.place)
        {
            return Err(malformed());
        }
        if let OperationKind::PackedIntegerTernary {
            operation: op,
            a,
            b,
            c,
        } = &operation.kind
        {
            return self.execute_packed_integer_ternary(result, *op, a, b, c);
        }
        if let Some(outcome) = self.try_execute_packed_int256(result, &operation.kind) {
            return outcome;
        }
        if let Some(outcome) = self.try_execute_packed_wave_z2_integer(result, &operation.kind) {
            return outcome;
        }
        let types = self.structural_types();
        if let OperationKind::PackedIntegerBinary {
            operation:
                op @ (PackedIntegerBinaryOperation::WrappingAddU32x4
                | PackedIntegerBinaryOperation::UdotU8x16ToU32x4
                | PackedIntegerBinaryOperation::BitXorU64x2
                | PackedIntegerBinaryOperation::ClmulStepU64x2
                | PackedIntegerBinaryOperation::ShuffleBytesU8x16
                | PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. }
                | PackedIntegerBinaryOperation::BitOrU8x16
                | PackedIntegerBinaryOperation::CmpEqU8x16
                | PackedIntegerBinaryOperation::CmpGtI8x16
                | PackedIntegerBinaryOperation::BitAndU8x16
                | PackedIntegerBinaryOperation::BitAndNotU8x16
                | PackedIntegerBinaryOperation::BitAndU16x8
                | PackedIntegerBinaryOperation::BitAndNotU16x8
                | PackedIntegerBinaryOperation::BitOrU16x8
                | PackedIntegerBinaryOperation::BitXorU16x8
                | PackedIntegerBinaryOperation::BitAndU32x4
                | PackedIntegerBinaryOperation::BitAndNotU32x4
                | PackedIntegerBinaryOperation::BitXorU32x4
                | PackedIntegerBinaryOperation::BitOrU32x4
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4
                | PackedIntegerBinaryOperation::UnpackLowBytesU8x16
                | PackedIntegerBinaryOperation::UnpackHighBytesU8x16
                | PackedIntegerBinaryOperation::UnpackLowWordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighWordsU8x16
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16
                | PackedIntegerBinaryOperation::WrappingSubU8x16
                | PackedIntegerBinaryOperation::MinU8x16
                | PackedIntegerBinaryOperation::MaxU8x16
                | PackedIntegerBinaryOperation::CmpEqU32x4
                | PackedIntegerBinaryOperation::WrappingAddU64x2
                | PackedIntegerBinaryOperation::WrappingSubU64x2
                | PackedIntegerBinaryOperation::WrappingSubU32x4
                | PackedIntegerBinaryOperation::SaturatingAddU8x16
                | PackedIntegerBinaryOperation::SaturatingSubU8x16
                | PackedIntegerBinaryOperation::SaturatingAddI8x16
                | PackedIntegerBinaryOperation::SaturatingSubI8x16
                | PackedIntegerBinaryOperation::MinI8x16
                | PackedIntegerBinaryOperation::MaxI8x16
                | PackedIntegerBinaryOperation::MinU32x4
                | PackedIntegerBinaryOperation::MaxU32x4
                | PackedIntegerBinaryOperation::AvgU8x16
                | PackedIntegerBinaryOperation::AvgU8x8
                | PackedIntegerBinaryOperation::CmpEqU64x2
                | PackedIntegerBinaryOperation::CmpGtI64x2),
            left,
            right,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_array_type(
                types,
                result.structural_type,
                *op,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let input_check = |ty| {
                terminal_semantics::packed_integer_array_type(
                    types,
                    ty,
                    *op,
                    PackedArrayRole::Input,
                )
            };
            let out_vals: Vec<u64> = match op {
                PackedIntegerBinaryOperation::WrappingAddU32x4 => {
                    let l: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|i| u64::from((l[i] as u32).wrapping_add(r[i] as u32)))
                        .collect()
                }
                PackedIntegerBinaryOperation::WrappingSubU32x4 => {
                    let l: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|i| u64::from((l[i] as u32).wrapping_sub(r[i] as u32)))
                        .collect()
                }
                PackedIntegerBinaryOperation::WrappingAddU64x2 => {
                    let l: [u64; 2] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 2] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..2).map(|i| l[i].wrapping_add(r[i])).collect()
                }
                PackedIntegerBinaryOperation::WrappingSubU64x2 => {
                    let l: [u64; 2] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 2] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..2).map(|i| l[i].wrapping_sub(r[i])).collect()
                }
                PackedIntegerBinaryOperation::SaturatingAddU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|i| u64::from((l[i] as u8).saturating_add(r[i] as u8)))
                        .collect()
                }
                PackedIntegerBinaryOperation::SaturatingSubU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|i| u64::from((l[i] as u8).saturating_sub(r[i] as u8)))
                        .collect()
                }
                PackedIntegerBinaryOperation::SaturatingAddI8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|i| {
                            u64::from((l[i] as u8 as i8).saturating_add(r[i] as u8 as i8) as u8)
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::SaturatingSubI8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|i| {
                            u64::from((l[i] as u8 as i8).saturating_sub(r[i] as u8 as i8) as u8)
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::MinI8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|i| u64::from((l[i] as u8 as i8).min(r[i] as u8 as i8) as u8))
                        .collect()
                }
                PackedIntegerBinaryOperation::MaxI8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|i| u64::from((l[i] as u8 as i8).max(r[i] as u8 as i8) as u8))
                        .collect()
                }
                PackedIntegerBinaryOperation::MinU32x4 => {
                    let l: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|i| u64::from((l[i] as u32).min(r[i] as u32)))
                        .collect()
                }
                PackedIntegerBinaryOperation::MaxU32x4 => {
                    let l: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|i| u64::from((l[i] as u32).max(r[i] as u32)))
                        .collect()
                }
                PackedIntegerBinaryOperation::AvgU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|i| {
                            u64::from(
                                ((u16::from(l[i] as u8) + u16::from(r[i] as u8) + 1) >> 1) as u8,
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::AvgU8x8 => {
                    let l: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 8] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..8)
                        .map(|i| {
                            u64::from(
                                ((u16::from(l[i] as u8) + u16::from(r[i] as u8) + 1) >> 1) as u8,
                            )
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::CmpEqU64x2 => {
                    let l: [u64; 2] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 2] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..2)
                        .map(|i| if l[i] == r[i] { u64::MAX } else { 0 })
                        .collect()
                }
                PackedIntegerBinaryOperation::CmpGtI64x2 => {
                    let l: [u64; 2] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 2] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..2)
                        .map(|i| {
                            if (l[i] as i64) > (r[i] as i64) {
                                u64::MAX
                            } else {
                                0
                            }
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::UdotU8x16ToU32x4 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|j| {
                            let base = j * 4;
                            let sum: u32 = (0..4)
                                .map(|k| (l[base + k] as u32) * (r[base + k] as u32))
                                .fold(0u32, u32::wrapping_add);
                            u64::from(sum)
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::BitXorU64x2 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16).map(|i| (l[i] ^ r[i]) & 0xff).collect()
                }
                PackedIntegerBinaryOperation::BitOrU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16).map(|i| (l[i] | r[i]) & 0xff).collect()
                }
                PackedIntegerBinaryOperation::CmpEqU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|i| {
                            if (l[i] as u8) == (r[i] as u8) {
                                0xff
                            } else {
                                0
                            }
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::CmpGtI8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|i| {
                            if (l[i] as u8 as i8) > (r[i] as u8 as i8) {
                                0xff
                            } else {
                                0
                            }
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::BitAndU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16).map(|i| (l[i] & r[i]) & 0xff).collect()
                }
                PackedIntegerBinaryOperation::BitAndNotU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16).map(|i| ((!l[i]) & r[i]) & 0xff).collect()
                }
                PackedIntegerBinaryOperation::BitAndU16x8 => {
                    let l: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 8] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..8)
                        .map(|i| u64::from((l[i] as u16) & (r[i] as u16)))
                        .collect()
                }
                PackedIntegerBinaryOperation::BitAndNotU16x8 => {
                    let l: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 8] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..8)
                        .map(|i| u64::from((!(l[i] as u16)) & (r[i] as u16)))
                        .collect()
                }
                PackedIntegerBinaryOperation::BitOrU16x8 => {
                    let l: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 8] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..8)
                        .map(|i| u64::from((l[i] as u16) | (r[i] as u16)))
                        .collect()
                }
                PackedIntegerBinaryOperation::BitXorU16x8 => {
                    let l: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 8] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..8)
                        .map(|i| u64::from((l[i] as u16) ^ (r[i] as u16)))
                        .collect()
                }
                PackedIntegerBinaryOperation::BitAndU32x4 => {
                    let l: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|i| u64::from((l[i] as u32) & (r[i] as u32)))
                        .collect()
                }
                PackedIntegerBinaryOperation::BitAndNotU32x4 => {
                    let l: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|i| u64::from((!(l[i] as u32)) & (r[i] as u32)))
                        .collect()
                }
                PackedIntegerBinaryOperation::BitXorU32x4 => {
                    let l: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|i| u64::from((l[i] as u32) ^ (r[i] as u32)))
                        .collect()
                }
                PackedIntegerBinaryOperation::BitOrU32x4 => {
                    let l: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|i| u64::from((l[i] as u32) | (r[i] as u32)))
                        .collect()
                }
                PackedIntegerBinaryOperation::UnpackLowBytesU8x16
                | PackedIntegerBinaryOperation::UnpackHighBytesU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    let base = if matches!(op, PackedIntegerBinaryOperation::UnpackLowBytesU8x16) {
                        0
                    } else {
                        8
                    };
                    let mut out = Vec::with_capacity(16);
                    for i in 0..8 {
                        out.push(u64::from(l[base + i] as u8));
                        out.push(u64::from(r[base + i] as u8));
                    }
                    out
                }
                PackedIntegerBinaryOperation::UnpackLowWordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighWordsU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    let base = if matches!(op, PackedIntegerBinaryOperation::UnpackLowWordsU8x16) {
                        0
                    } else {
                        8
                    };
                    let mut out = Vec::with_capacity(16);
                    for i in 0..4 {
                        let o = base + i * 2;
                        out.push(u64::from(l[o] as u8));
                        out.push(u64::from(l[o + 1] as u8));
                        out.push(u64::from(r[o] as u8));
                        out.push(u64::from(r[o + 1] as u8));
                    }
                    out
                }
                PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    let base =
                        if matches!(op, PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16) {
                            0
                        } else {
                            8
                        };
                    let mut out = Vec::with_capacity(16);
                    for i in 0..2 {
                        let o = base + i * 4;
                        for k in 0..4 {
                            out.push(u64::from(l[o + k] as u8));
                        }
                        for k in 0..4 {
                            out.push(u64::from(r[o + k] as u8));
                        }
                    }
                    out
                }
                PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    let base =
                        if matches!(op, PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16) {
                            0
                        } else {
                            8
                        };
                    let mut out = Vec::with_capacity(16);
                    for k in 0..8 {
                        out.push(u64::from(l[base + k] as u8));
                    }
                    for k in 0..8 {
                        out.push(u64::from(r[base + k] as u8));
                    }
                    out
                }
                PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4 => {
                    let l: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    vec![
                        u64::from(l[0] as u32),
                        u64::from(r[0] as u32),
                        u64::from(l[1] as u32),
                        u64::from(r[1] as u32),
                    ]
                }
                PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4 => {
                    let l: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    vec![
                        u64::from(l[2] as u32),
                        u64::from(r[2] as u32),
                        u64::from(l[3] as u32),
                        u64::from(r[3] as u32),
                    ]
                }
                PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4 => {
                    let l: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    vec![
                        u64::from(l[0] as u32),
                        u64::from(l[1] as u32),
                        u64::from(r[0] as u32),
                        u64::from(r[1] as u32),
                    ]
                }
                PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4 => {
                    let l: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    vec![
                        u64::from(l[2] as u32),
                        u64::from(l[3] as u32),
                        u64::from(r[2] as u32),
                        u64::from(r[3] as u32),
                    ]
                }
                PackedIntegerBinaryOperation::WrappingSubU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|i| u64::from((l[i] as u8).wrapping_sub(r[i] as u8)))
                        .collect()
                }
                PackedIntegerBinaryOperation::MinU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|i| u64::from((l[i] as u8).min(r[i] as u8)))
                        .collect()
                }
                PackedIntegerBinaryOperation::MaxU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|i| u64::from((l[i] as u8).max(r[i] as u8)))
                        .collect()
                }
                PackedIntegerBinaryOperation::CmpEqU32x4 => {
                    let l: [u64; 4] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 4] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..4)
                        .map(|i| {
                            if (l[i] as u32) == (r[i] as u32) {
                                u64::from(u32::MAX)
                            } else {
                                0
                            }
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::ShuffleBytesU8x16 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    (0..16)
                        .map(|i| {
                            let idx = (r[i] & 0xff) as usize;
                            if idx < 16 { l[idx] & 0xff } else { 0 }
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::AlignRightBytesU8x16 { count: c @ 0..=15 } => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    let shift = usize::from(*c);
                    (0..16)
                        .map(|i| {
                            let idx = i + shift;
                            (if idx < 16 { r[idx] } else { l[idx - 16] }) & 0xff
                        })
                        .collect()
                }
                PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. } => {
                    return Err(malformed());
                }
                PackedIntegerBinaryOperation::ClmulStepU64x2 => {
                    let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                    let r: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
                    let mut lb = [0u8; 16];
                    let mut rb = [0u8; 16];
                    for i in 0..16 {
                        lb[i] = l[i] as u8;
                        rb[i] = r[i] as u8;
                    }
                    let l0 = u64::from_le_bytes(lb[0..8].try_into().unwrap());
                    let l1 = u64::from_le_bytes(lb[8..16].try_into().unwrap());
                    let r0 = u64::from_le_bytes(rb[0..8].try_into().unwrap());
                    let r1 = u64::from_le_bytes(rb[8..16].try_into().unwrap());
                    let prod = clmul64(l0, r0) ^ clmul64(l1, r1);
                    prod.to_le_bytes().into_iter().map(u64::from).collect()
                }
                PackedIntegerBinaryOperation::WrappingAddI16x8
                | PackedIntegerBinaryOperation::WrappingSubI16x8
                | PackedIntegerBinaryOperation::ShuffleI16x8 { .. }
                | PackedIntegerBinaryOperation::WrappingAddU8x16
                | PackedIntegerBinaryOperation::MinI16x8
                | PackedIntegerBinaryOperation::CmpGtI16x8
                | PackedIntegerBinaryOperation::BitAndI16x8
                | PackedIntegerBinaryOperation::BitAndNotI16x8
                | PackedIntegerBinaryOperation::AbsDiffI16x8
                | PackedIntegerBinaryOperation::WrappingMulI16x8
                | PackedIntegerBinaryOperation::WrappingAddI32x4
                | PackedIntegerBinaryOperation::WrappingMulI32x4
                | PackedIntegerBinaryOperation::WrappingSubI32x4
                | PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating
                | PackedIntegerBinaryOperation::ConcatU8x8
                | PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating
                | PackedIntegerBinaryOperation::CmpGtI32x4
                | PackedIntegerBinaryOperation::MulHighI16x8
                | PackedIntegerBinaryOperation::MulHighRoundScaleI16x8
                | PackedIntegerBinaryOperation::MaxI16x8
                | PackedIntegerBinaryOperation::CmpEqI16x8
                | PackedIntegerBinaryOperation::SaturatingAddI16x8
                | PackedIntegerBinaryOperation::SaturatingSubI16x8
                | PackedIntegerBinaryOperation::SaturatingAddU16x8
                | PackedIntegerBinaryOperation::SaturatingSubU16x8
                | PackedIntegerBinaryOperation::MinU16x8
                | PackedIntegerBinaryOperation::MaxU16x8
                | PackedIntegerBinaryOperation::MinI32x4
                | PackedIntegerBinaryOperation::MaxI32x4
                | PackedIntegerBinaryOperation::AvgU16x8
                | PackedIntegerBinaryOperation::MulHighU16x8
                | PackedIntegerBinaryOperation::MulAddWordsToI32x4
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4
                | PackedIntegerBinaryOperation::BitAndI32x4
                | PackedIntegerBinaryOperation::BitAndNotI32x4
                | PackedIntegerBinaryOperation::BitOrI32x4
                | PackedIntegerBinaryOperation::BitXorI32x4
                | PackedIntegerBinaryOperation::BitOrI16x8
                | PackedIntegerBinaryOperation::BitXorI16x8
                | PackedIntegerBinaryOperation::BitAndI8x16
                | PackedIntegerBinaryOperation::BitAndNotI8x16
                | PackedIntegerBinaryOperation::BitOrI8x16
                | PackedIntegerBinaryOperation::BitXorI8x16
                | PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8
                | PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8
                | PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8
                | PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8
                | PackedIntegerBinaryOperation::WrappingAddI16x16
                | PackedIntegerBinaryOperation::WrappingSubI16x16
                | PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8
                | PackedIntegerBinaryOperation::WrappingAddI32x8
                | PackedIntegerBinaryOperation::WrappingSubI32x8
                | PackedIntegerBinaryOperation::WrappingMulI32x8
                | PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating
                | PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating
                | PackedIntegerBinaryOperation::WrappingAddU8x32
                | PackedIntegerBinaryOperation::WrappingSubU8x32
                | PackedIntegerBinaryOperation::SaturatingAddU8x32
                | PackedIntegerBinaryOperation::SaturatingAddI8x32
                | PackedIntegerBinaryOperation::WrappingAddU16x16
                | PackedIntegerBinaryOperation::WrappingSubU16x16
                | PackedIntegerBinaryOperation::WrappingMulU16x16
                | PackedIntegerBinaryOperation::SaturatingAddU16x16
                | PackedIntegerBinaryOperation::SaturatingSubU16x16
                | PackedIntegerBinaryOperation::MinU16x16
                | PackedIntegerBinaryOperation::MaxU16x16
                | PackedIntegerBinaryOperation::CmpEqU16x16
                | PackedIntegerBinaryOperation::BitAndU16x16
                | PackedIntegerBinaryOperation::BitOrU16x16
                | PackedIntegerBinaryOperation::BitXorU16x16
                | PackedIntegerBinaryOperation::WrappingAddI64x4
                | PackedIntegerBinaryOperation::WrappingSubI64x4
                | PackedIntegerBinaryOperation::CmpEqI64x4
                | PackedIntegerBinaryOperation::CmpGtI64x4
                | PackedIntegerBinaryOperation::BitAndI64x4
                | PackedIntegerBinaryOperation::BitOrI64x4
                | PackedIntegerBinaryOperation::BitXorI64x4
                | PackedIntegerBinaryOperation::WrappingAddU16x32
                | PackedIntegerBinaryOperation::WrappingSubU16x32
                | PackedIntegerBinaryOperation::WrappingMulU16x32
                | PackedIntegerBinaryOperation::SaturatingAddU16x32
                | PackedIntegerBinaryOperation::SaturatingSubU16x32
                | PackedIntegerBinaryOperation::MinU16x32
                | PackedIntegerBinaryOperation::MaxU16x32
                | PackedIntegerBinaryOperation::BitAndU16x32
                | PackedIntegerBinaryOperation::BitOrU16x32
                | PackedIntegerBinaryOperation::BitXorU16x32
                | PackedIntegerBinaryOperation::WrappingAddI64x8
                | PackedIntegerBinaryOperation::WrappingSubI64x8
                | PackedIntegerBinaryOperation::BitAndI64x8
                | PackedIntegerBinaryOperation::BitOrI64x8
                | PackedIntegerBinaryOperation::BitXorI64x8
                | PackedIntegerBinaryOperation::WrappingAddI8x64
                | PackedIntegerBinaryOperation::WrappingSubI8x64
                | PackedIntegerBinaryOperation::SaturatingAddI8x64
                | PackedIntegerBinaryOperation::SaturatingSubI8x64
                | PackedIntegerBinaryOperation::MinI8x64
                | PackedIntegerBinaryOperation::MaxI8x64
                | PackedIntegerBinaryOperation::BitAndI8x64
                | PackedIntegerBinaryOperation::BitOrI8x64
                | PackedIntegerBinaryOperation::BitXorI8x64
                | PackedIntegerBinaryOperation::SaturatingSubI8x32
                | PackedIntegerBinaryOperation::MinI8x32
                | PackedIntegerBinaryOperation::MaxI8x32
                | PackedIntegerBinaryOperation::CmpGtI8x32
                | PackedIntegerBinaryOperation::BitAndNotU8x32
                | PackedIntegerBinaryOperation::SaturatingSubU8x32
                | PackedIntegerBinaryOperation::BitXorU8x32
                | PackedIntegerBinaryOperation::BitAndU8x32
                | PackedIntegerBinaryOperation::BitOrU8x32
                | PackedIntegerBinaryOperation::MinU8x32
                | PackedIntegerBinaryOperation::ShuffleBytesU8x32
                | PackedIntegerBinaryOperation::MaxU8x32
                | PackedIntegerBinaryOperation::EqualU8x32
                | PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16
                | PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16
                | PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating
                | PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16
                | PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32
                | PackedIntegerBinaryOperation::CmpGeU16x8
                | PackedIntegerBinaryOperation::CmpGtU16x8
                | PackedIntegerBinaryOperation::SubHalvingU16x8
                | PackedIntegerBinaryOperation::ShiftLanesI16x8
                | PackedIntegerBinaryOperation::ShiftLanesU16x8
                | PackedIntegerBinaryOperation::WrappingMulI16x16
                | PackedIntegerBinaryOperation::MulHighRoundScaleI16x16
                | PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8
                | PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8
                | PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32
                | PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32
                | PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32
                | PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32
                | PackedIntegerBinaryOperation::MinI32x8
                | PackedIntegerBinaryOperation::MaxI32x8
                | PackedIntegerBinaryOperation::BitAndI32x8
                | PackedIntegerBinaryOperation::BitOrI32x8
                | PackedIntegerBinaryOperation::PermuteVarI32x8
                | PackedIntegerBinaryOperation::MinI16x16
                | PackedIntegerBinaryOperation::MaxI16x16
                | PackedIntegerBinaryOperation::BitOrI16x16
                | PackedIntegerBinaryOperation::CmpGtI16x16
                | PackedIntegerBinaryOperation::BitAndI16x16
                | PackedIntegerBinaryOperation::BitAndNotI16x16
                | PackedIntegerBinaryOperation::AbsDiffI16x16
                | PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16
                | PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8
                | PackedIntegerBinaryOperation::MulHighI16x16
                | PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8
                | PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16
                | PackedIntegerBinaryOperation::AlignRightBytesU8x32 { .. }
                | PackedIntegerBinaryOperation::Permute2x128I16x16 { .. } => unreachable!(),
            };
            let count = out_vals.len() as u64;
            let elements = out_vals.into_iter().map(|v| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(v)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                count,
                elements,
            );
        }
        if let OperationKind::PackedIntegerBinary {
            operation: op @ PackedIntegerBinaryOperation::MulAddWordsToI32x4,
            left,
            right,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_array_type(
                types,
                result.structural_type,
                *op,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let input_check = |ty| {
                terminal_semantics::packed_integer_array_type(
                    types,
                    ty,
                    *op,
                    PackedArrayRole::Input,
                )
            };
            let l_arr = self.packed_input_i64_lanes::<8>(left, input_check)?;
            let r_arr = self.packed_input_i64_lanes::<8>(right, input_check)?;
            let elements = (0..4).map(|j| {
                let p0 = (l_arr[2 * j] as i16 as i32).wrapping_mul(r_arr[2 * j] as i16 as i32);
                let p1 =
                    (l_arr[2 * j + 1] as i16 as i32).wrapping_mul(r_arr[2 * j + 1] as i16 as i32);
                let v = p0.wrapping_add(p1);
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(v)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                4,
                elements,
            );
        }
        if let OperationKind::PackedIntegerBinary {
            operation:
                op @ (PackedIntegerBinaryOperation::BitAndI8x16
                | PackedIntegerBinaryOperation::BitAndNotI8x16
                | PackedIntegerBinaryOperation::BitOrI8x16
                | PackedIntegerBinaryOperation::BitXorI8x16),
            left,
            right,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_array_type(
                types,
                result.structural_type,
                *op,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let l_arr = self.packed_input_i64_lanes::<16>(left, |ty| {
                (ty == result.structural_type).then_some(result_int)
            })?;
            let r_arr = self.packed_input_i64_lanes::<16>(right, |ty| {
                (ty == result.structural_type).then_some(result_int)
            })?;
            let elements = (0..16).map(|i| {
                let lv = l_arr[i] as i8;
                let rv = r_arr[i] as i8;
                let v = match op {
                    PackedIntegerBinaryOperation::BitAndI8x16 => lv & rv,
                    PackedIntegerBinaryOperation::BitAndNotI8x16 => (!lv) & rv,
                    PackedIntegerBinaryOperation::BitOrI8x16 => lv | rv,
                    PackedIntegerBinaryOperation::BitXorI8x16 => lv ^ rv,
                    PackedIntegerBinaryOperation::WrappingAddI16x8
                    | PackedIntegerBinaryOperation::WrappingSubI16x8
                    | PackedIntegerBinaryOperation::ShuffleI16x8 { .. }
                    | PackedIntegerBinaryOperation::WrappingAddU8x16
                    | PackedIntegerBinaryOperation::MinI16x8
                    | PackedIntegerBinaryOperation::CmpGtI16x8
                    | PackedIntegerBinaryOperation::BitAndI16x8
                    | PackedIntegerBinaryOperation::BitAndNotI16x8
                    | PackedIntegerBinaryOperation::WrappingAddU32x4
                    | PackedIntegerBinaryOperation::UdotU8x16ToU32x4
                    | PackedIntegerBinaryOperation::BitXorU64x2
                    | PackedIntegerBinaryOperation::ClmulStepU64x2
                    | PackedIntegerBinaryOperation::AbsDiffI16x8
                    | PackedIntegerBinaryOperation::WrappingMulI16x8
                    | PackedIntegerBinaryOperation::ShuffleBytesU8x16
                    | PackedIntegerBinaryOperation::BitOrU8x16
                    | PackedIntegerBinaryOperation::WrappingAddI32x4
                    | PackedIntegerBinaryOperation::WrappingMulI32x4
                    | PackedIntegerBinaryOperation::WrappingSubI32x4
                    | PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating
                    | PackedIntegerBinaryOperation::ConcatU8x8
                    | PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating
                    | PackedIntegerBinaryOperation::CmpEqU8x16
                    | PackedIntegerBinaryOperation::CmpGtI8x16
                    | PackedIntegerBinaryOperation::BitAndU8x16
                    | PackedIntegerBinaryOperation::BitAndU32x4
                    | PackedIntegerBinaryOperation::BitAndNotU32x4
                    | PackedIntegerBinaryOperation::BitXorU32x4
                    | PackedIntegerBinaryOperation::BitOrU32x4
                    | PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4
                    | PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4
                    | PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4
                    | PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4
                    | PackedIntegerBinaryOperation::WrappingSubU8x16
                    | PackedIntegerBinaryOperation::MinU8x16
                    | PackedIntegerBinaryOperation::MaxU8x16
                    | PackedIntegerBinaryOperation::CmpEqU32x4
                    | PackedIntegerBinaryOperation::CmpGtI32x4
                    | PackedIntegerBinaryOperation::MulHighI16x8
                    | PackedIntegerBinaryOperation::MulHighRoundScaleI16x8
                    | PackedIntegerBinaryOperation::WrappingAddU64x2
                    | PackedIntegerBinaryOperation::WrappingSubU64x2
                    | PackedIntegerBinaryOperation::MaxI16x8
                    | PackedIntegerBinaryOperation::CmpEqI16x8
                    | PackedIntegerBinaryOperation::WrappingSubU32x4
                    | PackedIntegerBinaryOperation::SaturatingAddU8x16
                    | PackedIntegerBinaryOperation::SaturatingSubU8x16
                    | PackedIntegerBinaryOperation::SaturatingAddI8x16
                    | PackedIntegerBinaryOperation::SaturatingSubI8x16
                    | PackedIntegerBinaryOperation::SaturatingAddI16x8
                    | PackedIntegerBinaryOperation::SaturatingSubI16x8
                    | PackedIntegerBinaryOperation::SaturatingAddU16x8
                    | PackedIntegerBinaryOperation::SaturatingSubU16x8
                    | PackedIntegerBinaryOperation::MinI8x16
                    | PackedIntegerBinaryOperation::MaxI8x16
                    | PackedIntegerBinaryOperation::MinU16x8
                    | PackedIntegerBinaryOperation::MaxU16x8
                    | PackedIntegerBinaryOperation::MinI32x4
                    | PackedIntegerBinaryOperation::MaxI32x4
                    | PackedIntegerBinaryOperation::MinU32x4
                    | PackedIntegerBinaryOperation::MaxU32x4
                    | PackedIntegerBinaryOperation::AvgU8x16
                    | PackedIntegerBinaryOperation::AvgU8x8
                    | PackedIntegerBinaryOperation::AvgU16x8
                    | PackedIntegerBinaryOperation::MulHighU16x8
                    | PackedIntegerBinaryOperation::MulAddWordsToI32x4
                    | PackedIntegerBinaryOperation::CmpEqU64x2
                    | PackedIntegerBinaryOperation::CmpGtI64x2
                    | PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. }
                    | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4
                    | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4
                    | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4
                    | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4
                    | PackedIntegerBinaryOperation::BitAndI32x4
                    | PackedIntegerBinaryOperation::BitAndNotI32x4
                    | PackedIntegerBinaryOperation::BitOrI32x4
                    | PackedIntegerBinaryOperation::BitXorI32x4
                    | PackedIntegerBinaryOperation::BitOrI16x8
                    | PackedIntegerBinaryOperation::BitXorI16x8
                    | PackedIntegerBinaryOperation::BitAndU16x8
                    | PackedIntegerBinaryOperation::BitAndNotU16x8
                    | PackedIntegerBinaryOperation::BitOrU16x8
                    | PackedIntegerBinaryOperation::BitXorU16x8
                    | PackedIntegerBinaryOperation::BitAndNotU8x16
                    | PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8
                    | PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8
                    | PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8
                    | PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8
                    | PackedIntegerBinaryOperation::WrappingAddI16x16
                    | PackedIntegerBinaryOperation::WrappingSubI16x16
                    | PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8
                    | PackedIntegerBinaryOperation::WrappingAddI32x8
                    | PackedIntegerBinaryOperation::WrappingSubI32x8
                    | PackedIntegerBinaryOperation::WrappingMulI32x8
                    | PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating
                    | PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating
                    | PackedIntegerBinaryOperation::WrappingAddU8x32
                    | PackedIntegerBinaryOperation::WrappingSubU8x32
                    | PackedIntegerBinaryOperation::SaturatingAddU8x32
                    | PackedIntegerBinaryOperation::SaturatingAddI8x32
                    | PackedIntegerBinaryOperation::WrappingAddU16x16
                    | PackedIntegerBinaryOperation::WrappingSubU16x16
                    | PackedIntegerBinaryOperation::WrappingMulU16x16
                    | PackedIntegerBinaryOperation::SaturatingAddU16x16
                    | PackedIntegerBinaryOperation::SaturatingSubU16x16
                    | PackedIntegerBinaryOperation::MinU16x16
                    | PackedIntegerBinaryOperation::MaxU16x16
                    | PackedIntegerBinaryOperation::CmpEqU16x16
                    | PackedIntegerBinaryOperation::BitAndU16x16
                    | PackedIntegerBinaryOperation::BitOrU16x16
                    | PackedIntegerBinaryOperation::BitXorU16x16
                    | PackedIntegerBinaryOperation::WrappingAddI64x4
                    | PackedIntegerBinaryOperation::WrappingSubI64x4
                    | PackedIntegerBinaryOperation::CmpEqI64x4
                    | PackedIntegerBinaryOperation::CmpGtI64x4
                    | PackedIntegerBinaryOperation::BitAndI64x4
                    | PackedIntegerBinaryOperation::BitOrI64x4
                    | PackedIntegerBinaryOperation::BitXorI64x4
                    | PackedIntegerBinaryOperation::WrappingAddU16x32
                    | PackedIntegerBinaryOperation::WrappingSubU16x32
                    | PackedIntegerBinaryOperation::WrappingMulU16x32
                    | PackedIntegerBinaryOperation::SaturatingAddU16x32
                    | PackedIntegerBinaryOperation::SaturatingSubU16x32
                    | PackedIntegerBinaryOperation::MinU16x32
                    | PackedIntegerBinaryOperation::MaxU16x32
                    | PackedIntegerBinaryOperation::BitAndU16x32
                    | PackedIntegerBinaryOperation::BitOrU16x32
                    | PackedIntegerBinaryOperation::BitXorU16x32
                    | PackedIntegerBinaryOperation::WrappingAddI64x8
                    | PackedIntegerBinaryOperation::WrappingSubI64x8
                    | PackedIntegerBinaryOperation::BitAndI64x8
                    | PackedIntegerBinaryOperation::BitOrI64x8
                    | PackedIntegerBinaryOperation::BitXorI64x8
                    | PackedIntegerBinaryOperation::WrappingAddI8x64
                    | PackedIntegerBinaryOperation::WrappingSubI8x64
                    | PackedIntegerBinaryOperation::SaturatingAddI8x64
                    | PackedIntegerBinaryOperation::SaturatingSubI8x64
                    | PackedIntegerBinaryOperation::MinI8x64
                    | PackedIntegerBinaryOperation::MaxI8x64
                    | PackedIntegerBinaryOperation::BitAndI8x64
                    | PackedIntegerBinaryOperation::BitOrI8x64
                    | PackedIntegerBinaryOperation::BitXorI8x64
                    | PackedIntegerBinaryOperation::SaturatingSubI8x32
                    | PackedIntegerBinaryOperation::MinI8x32
                    | PackedIntegerBinaryOperation::MaxI8x32
                    | PackedIntegerBinaryOperation::CmpGtI8x32
                    | PackedIntegerBinaryOperation::BitAndNotU8x32
                    | PackedIntegerBinaryOperation::SaturatingSubU8x32
                    | PackedIntegerBinaryOperation::BitXorU8x32
                    | PackedIntegerBinaryOperation::BitAndU8x32
                    | PackedIntegerBinaryOperation::BitOrU8x32
                    | PackedIntegerBinaryOperation::MinU8x32
                    | PackedIntegerBinaryOperation::ShuffleBytesU8x32
                    | PackedIntegerBinaryOperation::MaxU8x32
                    | PackedIntegerBinaryOperation::EqualU8x32
                    | PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16
                    | PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16
                    | PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating
                    | PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16
                    | PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16
                    | PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16
                    | PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16
                    | PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating
                    | PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16
                    | PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32
                    | PackedIntegerBinaryOperation::CmpGeU16x8
                    | PackedIntegerBinaryOperation::CmpGtU16x8
                    | PackedIntegerBinaryOperation::SubHalvingU16x8
                    | PackedIntegerBinaryOperation::ShiftLanesI16x8
                    | PackedIntegerBinaryOperation::ShiftLanesU16x8
                    | PackedIntegerBinaryOperation::WrappingMulI16x16
                    | PackedIntegerBinaryOperation::MulHighRoundScaleI16x16
                    | PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8
                    | PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8
                    | PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32
                    | PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32
                    | PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32
                    | PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32
                    | PackedIntegerBinaryOperation::MinI32x8
                    | PackedIntegerBinaryOperation::MaxI32x8
                    | PackedIntegerBinaryOperation::BitAndI32x8
                    | PackedIntegerBinaryOperation::BitOrI32x8
                    | PackedIntegerBinaryOperation::PermuteVarI32x8
                    | PackedIntegerBinaryOperation::MinI16x16
                    | PackedIntegerBinaryOperation::MaxI16x16
                    | PackedIntegerBinaryOperation::BitOrI16x16
                    | PackedIntegerBinaryOperation::CmpGtI16x16
                    | PackedIntegerBinaryOperation::BitAndI16x16
                    | PackedIntegerBinaryOperation::BitAndNotI16x16
                    | PackedIntegerBinaryOperation::AbsDiffI16x16
                    | PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16
                    | PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8
                    | PackedIntegerBinaryOperation::MulHighI16x16
                    | PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8
                    | PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16
                    | PackedIntegerBinaryOperation::AlignRightBytesU8x32 { .. }
                    | PackedIntegerBinaryOperation::Permute2x128I16x16 { .. }
                    | PackedIntegerBinaryOperation::UnpackLowBytesU8x16
                    | PackedIntegerBinaryOperation::UnpackHighBytesU8x16
                    | PackedIntegerBinaryOperation::UnpackLowWordsU8x16
                    | PackedIntegerBinaryOperation::UnpackHighWordsU8x16
                    | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16
                    | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16
                    | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16
                    | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => unreachable!(),
                };
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(v)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                16,
                elements,
            );
        }
        if let OperationKind::PackedIntegerBinary {
            operation:
                op @ (PackedIntegerBinaryOperation::WrappingAddI32x4
                | PackedIntegerBinaryOperation::WrappingMulI32x4
                | PackedIntegerBinaryOperation::WrappingSubI32x4
                | PackedIntegerBinaryOperation::CmpGtI32x4
                | PackedIntegerBinaryOperation::MinI32x4
                | PackedIntegerBinaryOperation::MaxI32x4
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4
                | PackedIntegerBinaryOperation::BitAndI32x4
                | PackedIntegerBinaryOperation::BitAndNotI32x4
                | PackedIntegerBinaryOperation::BitOrI32x4
                | PackedIntegerBinaryOperation::BitXorI32x4),
            left,
            right,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_array_type(
                types,
                result.structural_type,
                *op,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let l_arr = self.packed_input_i64_lanes::<4>(left, |ty| {
                (ty == result.structural_type).then_some(result_int)
            })?;
            let r_arr = self.packed_input_i64_lanes::<4>(right, |ty| {
                (ty == result.structural_type).then_some(result_int)
            })?;
            let lanes: [i32; 4] = match op {
                PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4 => [
                    l_arr[0] as i32,
                    r_arr[0] as i32,
                    l_arr[1] as i32,
                    r_arr[1] as i32,
                ],
                PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4 => [
                    l_arr[2] as i32,
                    r_arr[2] as i32,
                    l_arr[3] as i32,
                    r_arr[3] as i32,
                ],
                PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4 => [
                    l_arr[0] as i32,
                    l_arr[1] as i32,
                    r_arr[0] as i32,
                    r_arr[1] as i32,
                ],
                PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4 => [
                    l_arr[2] as i32,
                    l_arr[3] as i32,
                    r_arr[2] as i32,
                    r_arr[3] as i32,
                ],
                PackedIntegerBinaryOperation::WrappingAddI16x8
                | PackedIntegerBinaryOperation::WrappingSubI16x8
                | PackedIntegerBinaryOperation::ShuffleI16x8 { .. }
                | PackedIntegerBinaryOperation::WrappingAddU8x16
                | PackedIntegerBinaryOperation::MinI16x8
                | PackedIntegerBinaryOperation::CmpGtI16x8
                | PackedIntegerBinaryOperation::BitAndI16x8
                | PackedIntegerBinaryOperation::BitAndNotI16x8
                | PackedIntegerBinaryOperation::WrappingAddU32x4
                | PackedIntegerBinaryOperation::UdotU8x16ToU32x4
                | PackedIntegerBinaryOperation::BitXorU64x2
                | PackedIntegerBinaryOperation::ClmulStepU64x2
                | PackedIntegerBinaryOperation::AbsDiffI16x8
                | PackedIntegerBinaryOperation::WrappingMulI16x8
                | PackedIntegerBinaryOperation::ShuffleBytesU8x16
                | PackedIntegerBinaryOperation::BitOrU8x16
                | PackedIntegerBinaryOperation::WrappingAddI32x4
                | PackedIntegerBinaryOperation::WrappingMulI32x4
                | PackedIntegerBinaryOperation::WrappingSubI32x4
                | PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating
                | PackedIntegerBinaryOperation::ConcatU8x8
                | PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating
                | PackedIntegerBinaryOperation::CmpEqU8x16
                | PackedIntegerBinaryOperation::CmpGtI8x16
                | PackedIntegerBinaryOperation::BitAndU8x16
                | PackedIntegerBinaryOperation::BitAndU32x4
                | PackedIntegerBinaryOperation::BitAndNotU32x4
                | PackedIntegerBinaryOperation::BitXorU32x4
                | PackedIntegerBinaryOperation::BitOrU32x4
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4
                | PackedIntegerBinaryOperation::WrappingSubU8x16
                | PackedIntegerBinaryOperation::MinU8x16
                | PackedIntegerBinaryOperation::MaxU8x16
                | PackedIntegerBinaryOperation::CmpEqU32x4
                | PackedIntegerBinaryOperation::CmpGtI32x4
                | PackedIntegerBinaryOperation::MulHighI16x8
                | PackedIntegerBinaryOperation::MulHighRoundScaleI16x8
                | PackedIntegerBinaryOperation::WrappingAddU64x2
                | PackedIntegerBinaryOperation::WrappingSubU64x2
                | PackedIntegerBinaryOperation::MaxI16x8
                | PackedIntegerBinaryOperation::CmpEqI16x8
                | PackedIntegerBinaryOperation::WrappingSubU32x4
                | PackedIntegerBinaryOperation::SaturatingAddU8x16
                | PackedIntegerBinaryOperation::SaturatingSubU8x16
                | PackedIntegerBinaryOperation::SaturatingAddI8x16
                | PackedIntegerBinaryOperation::SaturatingSubI8x16
                | PackedIntegerBinaryOperation::SaturatingAddI16x8
                | PackedIntegerBinaryOperation::SaturatingSubI16x8
                | PackedIntegerBinaryOperation::SaturatingAddU16x8
                | PackedIntegerBinaryOperation::SaturatingSubU16x8
                | PackedIntegerBinaryOperation::MinI8x16
                | PackedIntegerBinaryOperation::MaxI8x16
                | PackedIntegerBinaryOperation::MinU16x8
                | PackedIntegerBinaryOperation::MaxU16x8
                | PackedIntegerBinaryOperation::MinI32x4
                | PackedIntegerBinaryOperation::MaxI32x4
                | PackedIntegerBinaryOperation::MinU32x4
                | PackedIntegerBinaryOperation::MaxU32x4
                | PackedIntegerBinaryOperation::AvgU8x16
                | PackedIntegerBinaryOperation::AvgU8x8
                | PackedIntegerBinaryOperation::AvgU16x8
                | PackedIntegerBinaryOperation::MulHighU16x8
                | PackedIntegerBinaryOperation::MulAddWordsToI32x4
                | PackedIntegerBinaryOperation::CmpEqU64x2
                | PackedIntegerBinaryOperation::CmpGtI64x2
                | PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. }
                | PackedIntegerBinaryOperation::BitAndI32x4
                | PackedIntegerBinaryOperation::BitAndNotI32x4
                | PackedIntegerBinaryOperation::BitOrI32x4
                | PackedIntegerBinaryOperation::BitXorI32x4
                | PackedIntegerBinaryOperation::BitOrI16x8
                | PackedIntegerBinaryOperation::BitXorI16x8
                | PackedIntegerBinaryOperation::BitAndU16x8
                | PackedIntegerBinaryOperation::BitAndNotU16x8
                | PackedIntegerBinaryOperation::BitOrU16x8
                | PackedIntegerBinaryOperation::BitXorU16x8
                | PackedIntegerBinaryOperation::BitAndI8x16
                | PackedIntegerBinaryOperation::BitAndNotI8x16
                | PackedIntegerBinaryOperation::BitOrI8x16
                | PackedIntegerBinaryOperation::BitXorI8x16
                | PackedIntegerBinaryOperation::BitAndNotU8x16
                | PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8
                | PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8
                | PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8
                | PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8
                | PackedIntegerBinaryOperation::WrappingAddI16x16
                | PackedIntegerBinaryOperation::WrappingSubI16x16
                | PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8
                | PackedIntegerBinaryOperation::WrappingAddI32x8
                | PackedIntegerBinaryOperation::WrappingSubI32x8
                | PackedIntegerBinaryOperation::WrappingMulI32x8
                | PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating
                | PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating
                | PackedIntegerBinaryOperation::WrappingAddU8x32
                | PackedIntegerBinaryOperation::WrappingSubU8x32
                | PackedIntegerBinaryOperation::SaturatingAddU8x32
                | PackedIntegerBinaryOperation::SaturatingAddI8x32
                | PackedIntegerBinaryOperation::WrappingAddU16x16
                | PackedIntegerBinaryOperation::WrappingSubU16x16
                | PackedIntegerBinaryOperation::WrappingMulU16x16
                | PackedIntegerBinaryOperation::SaturatingAddU16x16
                | PackedIntegerBinaryOperation::SaturatingSubU16x16
                | PackedIntegerBinaryOperation::MinU16x16
                | PackedIntegerBinaryOperation::MaxU16x16
                | PackedIntegerBinaryOperation::CmpEqU16x16
                | PackedIntegerBinaryOperation::BitAndU16x16
                | PackedIntegerBinaryOperation::BitOrU16x16
                | PackedIntegerBinaryOperation::BitXorU16x16
                | PackedIntegerBinaryOperation::WrappingAddI64x4
                | PackedIntegerBinaryOperation::WrappingSubI64x4
                | PackedIntegerBinaryOperation::CmpEqI64x4
                | PackedIntegerBinaryOperation::CmpGtI64x4
                | PackedIntegerBinaryOperation::BitAndI64x4
                | PackedIntegerBinaryOperation::BitOrI64x4
                | PackedIntegerBinaryOperation::BitXorI64x4
                | PackedIntegerBinaryOperation::WrappingAddU16x32
                | PackedIntegerBinaryOperation::WrappingSubU16x32
                | PackedIntegerBinaryOperation::WrappingMulU16x32
                | PackedIntegerBinaryOperation::SaturatingAddU16x32
                | PackedIntegerBinaryOperation::SaturatingSubU16x32
                | PackedIntegerBinaryOperation::MinU16x32
                | PackedIntegerBinaryOperation::MaxU16x32
                | PackedIntegerBinaryOperation::BitAndU16x32
                | PackedIntegerBinaryOperation::BitOrU16x32
                | PackedIntegerBinaryOperation::BitXorU16x32
                | PackedIntegerBinaryOperation::WrappingAddI64x8
                | PackedIntegerBinaryOperation::WrappingSubI64x8
                | PackedIntegerBinaryOperation::BitAndI64x8
                | PackedIntegerBinaryOperation::BitOrI64x8
                | PackedIntegerBinaryOperation::BitXorI64x8
                | PackedIntegerBinaryOperation::WrappingAddI8x64
                | PackedIntegerBinaryOperation::WrappingSubI8x64
                | PackedIntegerBinaryOperation::SaturatingAddI8x64
                | PackedIntegerBinaryOperation::SaturatingSubI8x64
                | PackedIntegerBinaryOperation::MinI8x64
                | PackedIntegerBinaryOperation::MaxI8x64
                | PackedIntegerBinaryOperation::BitAndI8x64
                | PackedIntegerBinaryOperation::BitOrI8x64
                | PackedIntegerBinaryOperation::BitXorI8x64
                | PackedIntegerBinaryOperation::SaturatingSubI8x32
                | PackedIntegerBinaryOperation::MinI8x32
                | PackedIntegerBinaryOperation::MaxI8x32
                | PackedIntegerBinaryOperation::CmpGtI8x32
                | PackedIntegerBinaryOperation::BitAndNotU8x32
                | PackedIntegerBinaryOperation::SaturatingSubU8x32
                | PackedIntegerBinaryOperation::BitXorU8x32
                | PackedIntegerBinaryOperation::BitAndU8x32
                | PackedIntegerBinaryOperation::BitOrU8x32
                | PackedIntegerBinaryOperation::MinU8x32
                | PackedIntegerBinaryOperation::ShuffleBytesU8x32
                | PackedIntegerBinaryOperation::MaxU8x32
                | PackedIntegerBinaryOperation::EqualU8x32
                | PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16
                | PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16
                | PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating
                | PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16
                | PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32
                | PackedIntegerBinaryOperation::CmpGeU16x8
                | PackedIntegerBinaryOperation::CmpGtU16x8
                | PackedIntegerBinaryOperation::SubHalvingU16x8
                | PackedIntegerBinaryOperation::ShiftLanesI16x8
                | PackedIntegerBinaryOperation::ShiftLanesU16x8
                | PackedIntegerBinaryOperation::WrappingMulI16x16
                | PackedIntegerBinaryOperation::MulHighRoundScaleI16x16
                | PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8
                | PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8
                | PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32
                | PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32
                | PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32
                | PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32
                | PackedIntegerBinaryOperation::MinI32x8
                | PackedIntegerBinaryOperation::MaxI32x8
                | PackedIntegerBinaryOperation::BitAndI32x8
                | PackedIntegerBinaryOperation::BitOrI32x8
                | PackedIntegerBinaryOperation::PermuteVarI32x8
                | PackedIntegerBinaryOperation::MinI16x16
                | PackedIntegerBinaryOperation::MaxI16x16
                | PackedIntegerBinaryOperation::BitOrI16x16
                | PackedIntegerBinaryOperation::CmpGtI16x16
                | PackedIntegerBinaryOperation::BitAndI16x16
                | PackedIntegerBinaryOperation::BitAndNotI16x16
                | PackedIntegerBinaryOperation::AbsDiffI16x16
                | PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16
                | PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8
                | PackedIntegerBinaryOperation::MulHighI16x16
                | PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8
                | PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16
                | PackedIntegerBinaryOperation::AlignRightBytesU8x32 { .. }
                | PackedIntegerBinaryOperation::Permute2x128I16x16 { .. }
                | PackedIntegerBinaryOperation::UnpackLowBytesU8x16
                | PackedIntegerBinaryOperation::UnpackHighBytesU8x16
                | PackedIntegerBinaryOperation::UnpackLowWordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighWordsU8x16
                | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16
                | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16
                | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => {
                    std::array::from_fn(|i| {
                        let lv = l_arr[i] as i32;
                        let rv = r_arr[i] as i32;
                        match op {
                        PackedIntegerBinaryOperation::WrappingAddI32x4 => lv.wrapping_add(rv),
                        PackedIntegerBinaryOperation::WrappingMulI32x4 => lv.wrapping_mul(rv),
                        PackedIntegerBinaryOperation::WrappingSubI32x4 => lv.wrapping_sub(rv),
                        PackedIntegerBinaryOperation::CmpGtI32x4 => {
                            if lv > rv {
                                -1
                            } else {
                                0
                            }
                        }
                        PackedIntegerBinaryOperation::MinI32x4 => lv.min(rv),
                        PackedIntegerBinaryOperation::MaxI32x4 => lv.max(rv),
                        PackedIntegerBinaryOperation::BitAndI32x4 => lv & rv,
                        PackedIntegerBinaryOperation::BitAndNotI32x4 => (!lv) & rv,
                        PackedIntegerBinaryOperation::BitOrI32x4 => lv | rv,
                        PackedIntegerBinaryOperation::BitXorI32x4 => lv ^ rv,
                        PackedIntegerBinaryOperation::WrappingAddI16x8 | PackedIntegerBinaryOperation::WrappingSubI16x8 | PackedIntegerBinaryOperation::ShuffleI16x8 { .. } | PackedIntegerBinaryOperation::WrappingAddU8x16 | PackedIntegerBinaryOperation::MinI16x8 | PackedIntegerBinaryOperation::CmpGtI16x8 | PackedIntegerBinaryOperation::BitAndI16x8 | PackedIntegerBinaryOperation::BitAndNotI16x8 | PackedIntegerBinaryOperation::WrappingAddU32x4 | PackedIntegerBinaryOperation::UdotU8x16ToU32x4 | PackedIntegerBinaryOperation::BitXorU64x2 | PackedIntegerBinaryOperation::ClmulStepU64x2 | PackedIntegerBinaryOperation::AbsDiffI16x8 | PackedIntegerBinaryOperation::WrappingMulI16x8 | PackedIntegerBinaryOperation::ShuffleBytesU8x16 | PackedIntegerBinaryOperation::BitOrU8x16 | PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating | PackedIntegerBinaryOperation::ConcatU8x8 | PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating | PackedIntegerBinaryOperation::CmpEqU8x16 | PackedIntegerBinaryOperation::CmpGtI8x16 | PackedIntegerBinaryOperation::BitAndU8x16 | PackedIntegerBinaryOperation::BitAndU32x4 | PackedIntegerBinaryOperation::BitAndNotU32x4 | PackedIntegerBinaryOperation::BitXorU32x4 | PackedIntegerBinaryOperation::BitOrU32x4 | PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4 | PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4 | PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4 | PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4 | PackedIntegerBinaryOperation::WrappingSubU8x16 | PackedIntegerBinaryOperation::MinU8x16 | PackedIntegerBinaryOperation::MaxU8x16 | PackedIntegerBinaryOperation::CmpEqU32x4 | PackedIntegerBinaryOperation::MulHighI16x8 | PackedIntegerBinaryOperation::MulHighRoundScaleI16x8 | PackedIntegerBinaryOperation::WrappingAddU64x2 | PackedIntegerBinaryOperation::WrappingSubU64x2 | PackedIntegerBinaryOperation::MaxI16x8 | PackedIntegerBinaryOperation::CmpEqI16x8 | PackedIntegerBinaryOperation::WrappingSubU32x4 | PackedIntegerBinaryOperation::SaturatingAddU8x16 | PackedIntegerBinaryOperation::SaturatingSubU8x16 | PackedIntegerBinaryOperation::SaturatingAddI8x16 | PackedIntegerBinaryOperation::SaturatingSubI8x16 | PackedIntegerBinaryOperation::SaturatingAddI16x8 | PackedIntegerBinaryOperation::SaturatingSubI16x8 | PackedIntegerBinaryOperation::SaturatingAddU16x8 | PackedIntegerBinaryOperation::SaturatingSubU16x8 | PackedIntegerBinaryOperation::MinI8x16 | PackedIntegerBinaryOperation::MaxI8x16 | PackedIntegerBinaryOperation::MinU16x8 | PackedIntegerBinaryOperation::MaxU16x8 | PackedIntegerBinaryOperation::MinU32x4 | PackedIntegerBinaryOperation::MaxU32x4 | PackedIntegerBinaryOperation::AvgU8x16 | PackedIntegerBinaryOperation::AvgU8x8 | PackedIntegerBinaryOperation::AvgU16x8 | PackedIntegerBinaryOperation::MulHighU16x8 | PackedIntegerBinaryOperation::MulAddWordsToI32x4 | PackedIntegerBinaryOperation::CmpEqU64x2 | PackedIntegerBinaryOperation::CmpGtI64x2 | PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. } | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4 | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4 | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4 | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4 | PackedIntegerBinaryOperation::BitOrI16x8 | PackedIntegerBinaryOperation::BitXorI16x8 | PackedIntegerBinaryOperation::BitAndU16x8 | PackedIntegerBinaryOperation::BitAndNotU16x8 | PackedIntegerBinaryOperation::BitOrU16x8 | PackedIntegerBinaryOperation::BitXorU16x8 | PackedIntegerBinaryOperation::BitAndI8x16 | PackedIntegerBinaryOperation::BitAndNotI8x16 | PackedIntegerBinaryOperation::BitOrI8x16 | PackedIntegerBinaryOperation::BitXorI8x16 | PackedIntegerBinaryOperation::BitAndNotU8x16 | PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 | PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 | PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 | PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8 | PackedIntegerBinaryOperation::WrappingAddI16x16 | PackedIntegerBinaryOperation::WrappingSubI16x16 | PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8 | PackedIntegerBinaryOperation::WrappingAddI32x8 | PackedIntegerBinaryOperation::WrappingSubI32x8 | PackedIntegerBinaryOperation::WrappingMulI32x8 | PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating | PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating | PackedIntegerBinaryOperation::WrappingAddU8x32 | PackedIntegerBinaryOperation::WrappingSubU8x32 | PackedIntegerBinaryOperation::SaturatingAddU8x32 | PackedIntegerBinaryOperation::WrappingAddU16x16 | PackedIntegerBinaryOperation::WrappingSubU16x16 | PackedIntegerBinaryOperation::WrappingMulU16x16 | PackedIntegerBinaryOperation::SaturatingAddU16x16 | PackedIntegerBinaryOperation::SaturatingSubU16x16 | PackedIntegerBinaryOperation::MinU16x16 | PackedIntegerBinaryOperation::MaxU16x16 | PackedIntegerBinaryOperation::CmpEqU16x16 | PackedIntegerBinaryOperation::BitAndU16x16 | PackedIntegerBinaryOperation::BitOrU16x16 | PackedIntegerBinaryOperation::BitXorU16x16 | PackedIntegerBinaryOperation::WrappingAddI64x4 | PackedIntegerBinaryOperation::WrappingSubI64x4 | PackedIntegerBinaryOperation::CmpEqI64x4 | PackedIntegerBinaryOperation::CmpGtI64x4 | PackedIntegerBinaryOperation::BitAndI64x4 | PackedIntegerBinaryOperation::BitOrI64x4 | PackedIntegerBinaryOperation::BitXorI64x4 | PackedIntegerBinaryOperation::WrappingAddU16x32 | PackedIntegerBinaryOperation::WrappingSubU16x32 | PackedIntegerBinaryOperation::WrappingMulU16x32 | PackedIntegerBinaryOperation::SaturatingAddU16x32 | PackedIntegerBinaryOperation::SaturatingSubU16x32 | PackedIntegerBinaryOperation::MinU16x32 | PackedIntegerBinaryOperation::MaxU16x32 | PackedIntegerBinaryOperation::BitAndU16x32 | PackedIntegerBinaryOperation::BitOrU16x32 | PackedIntegerBinaryOperation::BitXorU16x32 | PackedIntegerBinaryOperation::WrappingAddI64x8 | PackedIntegerBinaryOperation::WrappingSubI64x8 | PackedIntegerBinaryOperation::BitAndI64x8 | PackedIntegerBinaryOperation::BitOrI64x8 | PackedIntegerBinaryOperation::BitXorI64x8 | PackedIntegerBinaryOperation::WrappingAddI8x64 | PackedIntegerBinaryOperation::WrappingSubI8x64 | PackedIntegerBinaryOperation::SaturatingAddI8x64 | PackedIntegerBinaryOperation::SaturatingSubI8x64 | PackedIntegerBinaryOperation::MinI8x64 | PackedIntegerBinaryOperation::MaxI8x64 | PackedIntegerBinaryOperation::BitAndI8x64 | PackedIntegerBinaryOperation::BitOrI8x64 | PackedIntegerBinaryOperation::BitXorI8x64 | PackedIntegerBinaryOperation::SaturatingAddI8x32 | PackedIntegerBinaryOperation::SaturatingSubI8x32 | PackedIntegerBinaryOperation::MinI8x32 | PackedIntegerBinaryOperation::MaxI8x32 | PackedIntegerBinaryOperation::CmpGtI8x32 | PackedIntegerBinaryOperation::BitAndNotU8x32 | PackedIntegerBinaryOperation::SaturatingSubU8x32 | PackedIntegerBinaryOperation::BitXorU8x32 | PackedIntegerBinaryOperation::BitAndU8x32 | PackedIntegerBinaryOperation::BitOrU8x32 | PackedIntegerBinaryOperation::MinU8x32 | PackedIntegerBinaryOperation::ShuffleBytesU8x32 | PackedIntegerBinaryOperation::MaxU8x32 | PackedIntegerBinaryOperation::EqualU8x32 | PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16 | PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating | PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16 | PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating | PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16 | PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32 | PackedIntegerBinaryOperation::CmpGeU16x8 | PackedIntegerBinaryOperation::CmpGtU16x8 | PackedIntegerBinaryOperation::SubHalvingU16x8 | PackedIntegerBinaryOperation::ShiftLanesI16x8 | PackedIntegerBinaryOperation::ShiftLanesU16x8 | PackedIntegerBinaryOperation::WrappingMulI16x16 | PackedIntegerBinaryOperation::MulHighRoundScaleI16x16 | PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8 | PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8 | PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32 | PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32 | PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32 | PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32 | PackedIntegerBinaryOperation::MinI32x8 | PackedIntegerBinaryOperation::MaxI32x8 | PackedIntegerBinaryOperation::BitAndI32x8 | PackedIntegerBinaryOperation::BitOrI32x8 | PackedIntegerBinaryOperation::PermuteVarI32x8 | PackedIntegerBinaryOperation::MinI16x16 | PackedIntegerBinaryOperation::MaxI16x16 | PackedIntegerBinaryOperation::BitOrI16x16 | PackedIntegerBinaryOperation::CmpGtI16x16 | PackedIntegerBinaryOperation::BitAndI16x16 | PackedIntegerBinaryOperation::BitAndNotI16x16 | PackedIntegerBinaryOperation::AbsDiffI16x16 | PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16 | PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8 | PackedIntegerBinaryOperation::MulHighI16x16 | PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8 | PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16 | PackedIntegerBinaryOperation::AlignRightBytesU8x32 { .. } | PackedIntegerBinaryOperation::Permute2x128I16x16 { .. } | PackedIntegerBinaryOperation::UnpackLowBytesU8x16 | PackedIntegerBinaryOperation::UnpackHighBytesU8x16 | PackedIntegerBinaryOperation::UnpackLowWordsU8x16 | PackedIntegerBinaryOperation::UnpackHighWordsU8x16 | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16 | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16 | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16 | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => unreachable!(),
                    }
                    })
                }
            };
            let elements = lanes.into_iter().map(|v| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(v)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                4,
                elements,
            );
        }
        if let OperationKind::PackedIntegerBinary {
            operation: PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating,
            left,
            right,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_array_type(
                types,
                result.structural_type,
                PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let input_check = |ty| {
                terminal_semantics::packed_integer_array_type(
                    types,
                    ty,
                    PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating,
                    PackedArrayRole::Input,
                )
            };
            let l_arr = self.packed_input_i64_lanes::<4>(left, input_check)?;
            let r_arr = self.packed_input_i64_lanes::<4>(right, input_check)?;
            let elements = l_arr.into_iter().chain(r_arr).map(|v| {
                let c = (v as i32).clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16;
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(c)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                8,
                elements,
            );
        }
        if let OperationKind::PackedIntegerBinary {
            operation: op @ PackedIntegerBinaryOperation::ConcatU8x8,
            left,
            right,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_array_type(
                types,
                result.structural_type,
                *op,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let input_check = |ty| {
                terminal_semantics::packed_integer_array_type(
                    types,
                    ty,
                    *op,
                    PackedArrayRole::Input,
                )
            };
            let right_check = |ty| {
                terminal_semantics::packed_integer_array_type(
                    types,
                    ty,
                    *op,
                    PackedArrayRole::RightInput,
                )
            };
            let l: [u64; 8] = self.packed_input_u64_lanes(left, input_check)?;
            let r: [u64; 8] = self.packed_input_u64_lanes(right, right_check)?;
            let out_vals: Vec<u64> = l.into_iter().chain(r).collect();
            let count = out_vals.len() as u64;
            let elements = out_vals.into_iter().map(|v| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(v)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                count,
                elements,
            );
        }
        if let OperationKind::PackedIntegerBinary {
            operation: PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating,
            left,
            right,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_array_type(
                    types,
                    ty,
                    PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating,
                    role,
                )
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let lhs =
                self.packed_input_i64_lanes::<8>(left, |ty| check(ty, PackedArrayRole::Input))?;
            let rhs =
                self.packed_input_i64_lanes::<8>(right, |ty| check(ty, PackedArrayRole::Input))?;
            let mut out = [0u64; 16];
            for i in 0..8 {
                out[i] = (lhs[i] as i16).clamp(0, 255) as u64;
                out[8 + i] = (rhs[i] as i16).clamp(0, 255) as u64;
            }
            let elements = out.into_iter().map(|v| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(v)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                16,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                op @ (PackedIntegerUnaryOperation::MovemaskU8x16
                | PackedIntegerUnaryOperation::MovemaskU8x32
                | PackedIntegerUnaryOperation::MovemaskU32x4
                | PackedIntegerUnaryOperation::MovemaskU64x2),
            source,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_unary_array_type(
                types,
                result.structural_type,
                *op,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let mask = match *op {
                PackedIntegerUnaryOperation::MovemaskU8x16 => {
                    let src: [u64; 16] = self.packed_input_u64_lanes(source, |ty| {
                        terminal_semantics::packed_integer_unary_array_type(
                            types,
                            ty,
                            *op,
                            PackedArrayRole::Input,
                        )
                    })?;
                    let mut mask = 0u32;
                    for (i, &lane) in src.iter().enumerate() {
                        if ((lane as u8) & 0x80) != 0 {
                            mask |= 1u32 << i;
                        }
                    }
                    mask
                }
                PackedIntegerUnaryOperation::MovemaskU8x32 => {
                    let src: [u64; 32] = self.packed_input_u64_lanes(source, |ty| {
                        terminal_semantics::packed_integer_unary_array_type(
                            types,
                            ty,
                            *op,
                            PackedArrayRole::Input,
                        )
                    })?;
                    let mut mask = 0u32;
                    for (i, &lane) in src.iter().enumerate() {
                        if ((lane as u8) & 0x80) != 0 {
                            mask |= 1u32 << i;
                        }
                    }
                    mask
                }
                PackedIntegerUnaryOperation::MovemaskU32x4 => {
                    let src: [u64; 4] = self.packed_input_u64_lanes(source, |ty| {
                        terminal_semantics::packed_integer_unary_array_type(
                            types,
                            ty,
                            *op,
                            PackedArrayRole::Input,
                        )
                    })?;
                    let mut mask = 0u32;
                    for (i, &lane) in src.iter().enumerate() {
                        if ((lane as u32) & 0x8000_0000) != 0 {
                            mask |= 1u32 << i;
                        }
                    }
                    mask
                }
                PackedIntegerUnaryOperation::MovemaskU64x2 => {
                    let src: [u64; 2] = self.packed_input_u64_lanes(source, |ty| {
                        terminal_semantics::packed_integer_unary_array_type(
                            types,
                            ty,
                            *op,
                            PackedArrayRole::Input,
                        )
                    })?;
                    let mut mask = 0u32;
                    for (i, &lane) in src.iter().enumerate() {
                        if (lane & 0x8000_0000_0000_0000) != 0 {
                            mask |= 1u32 << i;
                        }
                    }
                    mask
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenI16x4ToI32x4 | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating | PackedIntegerUnaryOperation::Deinterleave3U8x16 | PackedIntegerUnaryOperation::Interleave3U8x16 | PackedIntegerUnaryOperation::Deinterleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x8 | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } | PackedIntegerUnaryOperation::AbsI8x16 | PackedIntegerUnaryOperation::AbsI32x4 | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShuffleU32x4 { .. } | PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => unreachable!(),
            };
            let elements = [Ok(TerminalScalarValue::Integer {
                scalar_type: result_int,
                value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(mask)),
            })];
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                1,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                op @ (PackedIntegerUnaryOperation::Deinterleave3U8x16
                | PackedIntegerUnaryOperation::Interleave3U8x16
                | PackedIntegerUnaryOperation::Deinterleave4U8x16
                | PackedIntegerUnaryOperation::Interleave4U8x16
                | PackedIntegerUnaryOperation::Interleave4U8x8),
            source: input,
        } = &operation.kind
        {
            let result_int = terminal_semantics::packed_integer_unary_array_type(
                types,
                result.structural_type,
                *op,
                PackedArrayRole::Result,
            )
            .ok_or(malformed())?;
            let input_check = |ty| {
                terminal_semantics::packed_integer_unary_array_type(
                    types,
                    ty,
                    *op,
                    PackedArrayRole::Input,
                )
            };
            let result_lanes: Vec<u64> = match op {
                PackedIntegerUnaryOperation::Deinterleave3U8x16 => {
                    let input_lanes: [u64; 48] = self.packed_input_u64_lanes(input, input_check)?;
                    let mut output_lanes = Vec::with_capacity(48);
                    for channel_index in 0..3 {
                        for sample_index in 0..16 {
                            output_lanes.push(input_lanes[sample_index * 3 + channel_index] & 0xFF);
                        }
                    }
                    output_lanes
                }
                PackedIntegerUnaryOperation::Interleave3U8x16 => {
                    let input_lanes: [u64; 48] = self.packed_input_u64_lanes(input, input_check)?;
                    let mut output_lanes = Vec::with_capacity(48);
                    for sample_index in 0..16 {
                        for channel_index in 0..3 {
                            output_lanes
                                .push(input_lanes[channel_index * 16 + sample_index] & 0xFF);
                        }
                    }
                    output_lanes
                }
                PackedIntegerUnaryOperation::Deinterleave4U8x16 => {
                    let input_lanes: [u64; 64] = self.packed_input_u64_lanes(input, input_check)?;
                    let mut output_lanes = Vec::with_capacity(64);
                    for channel_index in 0..4 {
                        for sample_index in 0..16 {
                            output_lanes.push(input_lanes[sample_index * 4 + channel_index] & 0xFF);
                        }
                    }
                    output_lanes
                }
                PackedIntegerUnaryOperation::Interleave4U8x16 => {
                    let input_lanes: [u64; 64] = self.packed_input_u64_lanes(input, input_check)?;
                    let mut output_lanes = Vec::with_capacity(64);
                    for sample_index in 0..16 {
                        for channel_index in 0..4 {
                            output_lanes
                                .push(input_lanes[channel_index * 16 + sample_index] & 0xFF);
                        }
                    }
                    output_lanes
                }
                PackedIntegerUnaryOperation::Interleave4U8x8 => {
                    let input_lanes: [u64; 32] = self.packed_input_u64_lanes(input, input_check)?;
                    let mut output_lanes = Vec::with_capacity(32);
                    for sample_index in 0..8 {
                        for channel_index in 0..4 {
                            output_lanes.push(input_lanes[channel_index * 8 + sample_index] & 0xFF);
                        }
                    }
                    output_lanes
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenI16x4ToI32x4 | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::MovemaskU8x16 | PackedIntegerUnaryOperation::MovemaskU8x32 | PackedIntegerUnaryOperation::MovemaskU32x4 | PackedIntegerUnaryOperation::MovemaskU64x2 | PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } | PackedIntegerUnaryOperation::AbsI8x16 | PackedIntegerUnaryOperation::AbsI32x4 | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShuffleU32x4 { .. } | PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => unreachable!(),
            };
            let count = result_lanes.len() as u64;
            let elements = result_lanes.into_iter().map(|lane_value| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(lane_value)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                count,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                op @ (PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4
                | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4),
            source,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_unary_array_type(types, ty, *op, role)
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let in_arr =
                self.packed_input_i64_lanes::<8>(source, |ty| check(ty, PackedArrayRole::Input))?;
            let base = if matches!(op, PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4) {
                4
            } else {
                0
            };
            let elements = (0..4).map(|i| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(
                        in_arr[base + i] as i16 as i32,
                    )),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                4,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation: PackedIntegerUnaryOperation::LoadLeU32x4,
            source,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_unary_array_type(
                    types,
                    ty,
                    PackedIntegerUnaryOperation::LoadLeU32x4,
                    role,
                )
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let bytes: [u64; 16] =
                self.packed_input_u64_lanes(source, |ty| check(ty, PackedArrayRole::Input))?;
            let elements = (0..4).map(|j| {
                let base = j * 4;
                let word = u32::from_le_bytes([
                    bytes[base] as u8,
                    bytes[base + 1] as u8,
                    bytes[base + 2] as u8,
                    bytes[base + 3] as u8,
                ]);
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(word)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                4,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating {
                    count,
                },
            source,
        } = &operation.kind
        {
            return self.execute_packed_uqrshrn_u16x8_to_u8x8(result, *count, source);
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                op @ (PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. }
                | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. }),
            source,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_unary_array_type(types, ty, *op, role)
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let in_arr: [i64; 4] =
                self.packed_input_i64_lanes(source, |ty| check(ty, PackedArrayRole::Input))?;
            let out_vals: [i32; 4] = match *op {
                PackedIntegerUnaryOperation::ShiftLeftI32x4 { count: c @ 0..=31 } => {
                    std::array::from_fn(|i| ((in_arr[i] as i32 as u32) << c) as i32)
                }
                PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { count: c @ 0..=31 } => {
                    std::array::from_fn(|i| ((in_arr[i] as i32 as u32) >> c) as i32)
                }
                PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. }
                | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } => {
                    return Err(malformed());
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenI16x4ToI32x4 | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating | PackedIntegerUnaryOperation::Deinterleave3U8x16 | PackedIntegerUnaryOperation::Interleave3U8x16 | PackedIntegerUnaryOperation::Deinterleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x8 | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::MovemaskU8x16 | PackedIntegerUnaryOperation::MovemaskU8x32 | PackedIntegerUnaryOperation::MovemaskU32x4 | PackedIntegerUnaryOperation::MovemaskU64x2 | PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } | PackedIntegerUnaryOperation::AbsI8x16 | PackedIntegerUnaryOperation::AbsI32x4 | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShuffleU32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => unreachable!(),
            };
            let elements = out_vals.into_iter().map(|v| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(i128::from(v)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                4,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                op @ (PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. }
                | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. }
                | PackedIntegerUnaryOperation::ShuffleU32x4 { .. }),
            source,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_unary_array_type(types, ty, *op, role)
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let in_arr: [u64; 4] =
                self.packed_input_u64_lanes(source, |ty| check(ty, PackedArrayRole::Input))?;
            let out_vals: [u64; 4] = match *op {
                PackedIntegerUnaryOperation::ShiftLeftU32x4 { count: c @ 0..=31 } => {
                    std::array::from_fn(|i| u64::from((in_arr[i] as u32) << c))
                }
                PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { count: c @ 0..=31 } => {
                    std::array::from_fn(|i| u64::from((in_arr[i] as u32) >> c))
                }
                PackedIntegerUnaryOperation::ShuffleU32x4 { control } => {
                    std::array::from_fn(|i| in_arr[usize::from((control >> (i * 2)) & 3)])
                }
                PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. }
                | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } => {
                    return Err(malformed());
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenI16x4ToI32x4 | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating | PackedIntegerUnaryOperation::Deinterleave3U8x16 | PackedIntegerUnaryOperation::Interleave3U8x16 | PackedIntegerUnaryOperation::Deinterleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x8 | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::MovemaskU8x16 | PackedIntegerUnaryOperation::MovemaskU8x32 | PackedIntegerUnaryOperation::MovemaskU32x4 | PackedIntegerUnaryOperation::MovemaskU64x2 | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } | PackedIntegerUnaryOperation::AbsI8x16 | PackedIntegerUnaryOperation::AbsI32x4 | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => unreachable!(),
            };
            let elements = out_vals.into_iter().map(|v| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(v)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                4,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                op @ (PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. }
                | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. }),
            source,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_unary_array_type(types, ty, *op, role)
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let in_arr: [u64; 2] =
                self.packed_input_u64_lanes(source, |ty| check(ty, PackedArrayRole::Input))?;
            let out_vals: [u64; 2] = match *op {
                PackedIntegerUnaryOperation::ShiftLeftU64x2 { count: c @ 0..=63 } => {
                    std::array::from_fn(|i| in_arr[i] << c)
                }
                PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { count: c @ 0..=63 } => {
                    std::array::from_fn(|i| in_arr[i] >> c)
                }
                PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. }
                | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } => {
                    return Err(malformed());
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenI16x4ToI32x4 | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating | PackedIntegerUnaryOperation::Deinterleave3U8x16 | PackedIntegerUnaryOperation::Interleave3U8x16 | PackedIntegerUnaryOperation::Deinterleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x8 | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::MovemaskU8x16 | PackedIntegerUnaryOperation::MovemaskU8x32 | PackedIntegerUnaryOperation::MovemaskU32x4 | PackedIntegerUnaryOperation::MovemaskU64x2 | PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::AbsI8x16 | PackedIntegerUnaryOperation::AbsI32x4 | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShuffleU32x4 { .. } | PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => unreachable!(),
            };
            let elements = out_vals.into_iter().map(|v| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(v)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                2,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                op @ (PackedIntegerUnaryOperation::AbsI8x16
                | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. }
                | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. }),
            source,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_unary_array_type(types, ty, *op, role)
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let in_arr: [i16; 16] =
                self.packed_input_lanes(source, |ty| check(ty, PackedArrayRole::Input))?;
            let out_bytes: [u8; 16] = match *op {
                PackedIntegerUnaryOperation::AbsI8x16 => {
                    std::array::from_fn(|i| (in_arr[i] as u8 as i8).wrapping_abs() as u8)
                }
                PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { count: c @ 0..=15 } => {
                    let shift = usize::from(c);
                    std::array::from_fn(|i| {
                        if i >= shift {
                            in_arr[i - shift] as u8
                        } else {
                            0u8
                        }
                    })
                }
                PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { count: c @ 0..=15 } => {
                    let shift = usize::from(c);
                    std::array::from_fn(|i| {
                        if i + shift < 16 {
                            in_arr[i + shift] as u8
                        } else {
                            0u8
                        }
                    })
                }
                PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. }
                | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } => {
                    return Err(malformed());
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenI16x4ToI32x4 | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating | PackedIntegerUnaryOperation::Deinterleave3U8x16 | PackedIntegerUnaryOperation::Interleave3U8x16 | PackedIntegerUnaryOperation::Deinterleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x8 | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::MovemaskU8x16 | PackedIntegerUnaryOperation::MovemaskU8x32 | PackedIntegerUnaryOperation::MovemaskU32x4 | PackedIntegerUnaryOperation::MovemaskU64x2 | PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } | PackedIntegerUnaryOperation::AbsI32x4 | PackedIntegerUnaryOperation::ShuffleU32x4 { .. } | PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => unreachable!(),
            };
            let elements = out_bytes.into_iter().map(|byte| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(byte)),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                16,
                elements,
            );
        }
        if let OperationKind::PackedIntegerUnary {
            operation:
                op @ (PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. }
                | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. }
                | PackedIntegerUnaryOperation::WidenI16x4ToI32x4
                | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating
                | PackedIntegerUnaryOperation::AbsI32x4),
            source,
        } = &operation.kind
        {
            let check = |ty, role| {
                terminal_semantics::packed_integer_unary_array_type(types, ty, *op, role)
            };
            let result_int =
                check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
            let in_arr =
                self.packed_input_i64_lanes::<4>(source, |ty| check(ty, PackedArrayRole::Input))?;
            let out_vals: [i128; 4] = match *op {
                PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { count: c @ 0..=31 } => {
                    std::array::from_fn(|i| i128::from((in_arr[i] as i32) >> c))
                }
                PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { count: 0 } => {
                    std::array::from_fn(|i| i128::from(in_arr[i] as i32))
                }
                PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 {
                    count: c @ 1..=31,
                } => {
                    let round = 1i64 << (c - 1);
                    std::array::from_fn(|i| {
                        i128::from(((i64::from(in_arr[i] as i32) + round) >> c) as i32)
                    })
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. }
                | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } => {
                    return Err(malformed());
                }
                PackedIntegerUnaryOperation::WidenI16x4ToI32x4 => {
                    std::array::from_fn(|i| i128::from(in_arr[i] as i16 as i32))
                }
                PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating => {
                    std::array::from_fn(|i| {
                        i128::from(
                            (in_arr[i] as i32).clamp(i32::from(i16::MIN), i32::from(i16::MAX))
                                as i16,
                        )
                    })
                }
                PackedIntegerUnaryOperation::AbsI32x4 => {
                    std::array::from_fn(|i| i128::from((in_arr[i] as i32).wrapping_abs()))
                }
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::Deinterleave3U8x16 | PackedIntegerUnaryOperation::Interleave3U8x16 | PackedIntegerUnaryOperation::Deinterleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x8 | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::MovemaskU8x16 | PackedIntegerUnaryOperation::MovemaskU8x32 | PackedIntegerUnaryOperation::MovemaskU32x4 | PackedIntegerUnaryOperation::MovemaskU64x2 | PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } | PackedIntegerUnaryOperation::AbsI8x16 | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShuffleU32x4 { .. } | PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => unreachable!(),
            };
            let elements = out_vals.into_iter().map(|v| {
                Ok(TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: semantic_vocabulary::IntegerValue::Signed(v),
                })
            });
            return self.publish_packed_scalar_array(
                result.place,
                result.structural_type,
                4,
                elements,
            );
        }
        let (integer, result_count, lanes): (_, usize, [i16; 16]) = match &operation.kind {
            OperationKind::PackedIntegerBinary {
                operation: PackedIntegerBinaryOperation::WrappingAddU8x16,
                left,
                right,
            } => {
                let check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        PackedIntegerBinaryOperation::WrappingAddU8x16,
                        PackedArrayRole::Result,
                    )
                };
                let integer = check(result.structural_type).ok_or(malformed())?;
                let input = |ty| (ty == result.structural_type).then_some(integer);
                let left: [i16; 16] = self.packed_input_lanes(left, input)?;
                let right: [i16; 16] = self.packed_input_lanes(right, input)?;
                let out = std::array::from_fn(|i| {
                    i16::from((left[i] as u8).wrapping_add(right[i] as u8))
                });
                (integer, 16usize, out)
            }
            OperationKind::PackedIntegerBinary {
                operation,
                left,
                right,
            } => {
                let check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        *operation,
                        PackedArrayRole::Result,
                    )
                };
                let integer = check(result.structural_type).ok_or(malformed())?;
                let input = |ty| (ty == result.structural_type).then_some(integer);
                let left: [i16; 8] = self.packed_input_lanes(left, input)?;
                let right: [i16; 8] = self.packed_input_lanes(right, input)?;
                let out8 = packed_binary_lanes(*operation, left, right)?;
                (
                    integer,
                    8usize,
                    std::array::from_fn(|i| if i < 8 { out8[i] } else { 0 }),
                )
            }
            OperationKind::PackedIntegerUnary { operation, source } => {
                let check = |ty, role| {
                    terminal_semantics::packed_integer_unary_array_type(types, ty, *operation, role)
                };
                let integer =
                    check(result.structural_type, PackedArrayRole::Result).ok_or(malformed())?;
                let input: [i16; 8] =
                    self.packed_input_lanes(source, |ty| check(ty, PackedArrayRole::Input))?;
                let count = match operation {
                    PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating => 4,
                    PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { .. } | PackedIntegerUnaryOperation::WidenU8x8ToI16x8 | PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating | PackedIntegerUnaryOperation::LoadI16x4ZeroExtend | PackedIntegerUnaryOperation::WidenU8x4ToI16x8 | PackedIntegerUnaryOperation::AbsI16x8 | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenI16x4ToI32x4 | PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating | PackedIntegerUnaryOperation::Deinterleave3U8x16 | PackedIntegerUnaryOperation::Interleave3U8x16 | PackedIntegerUnaryOperation::Deinterleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x16 | PackedIntegerUnaryOperation::Interleave4U8x8 | PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 | PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 { .. } | PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 | PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 | PackedIntegerUnaryOperation::MovemaskU8x16 | PackedIntegerUnaryOperation::MovemaskU8x32 | PackedIntegerUnaryOperation::MovemaskU32x4 | PackedIntegerUnaryOperation::MovemaskU64x2 | PackedIntegerUnaryOperation::ShiftLeftU32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { .. } | PackedIntegerUnaryOperation::LoadLeU32x4 | PackedIntegerUnaryOperation::ShiftLeftI16x8 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { .. } | PackedIntegerUnaryOperation::ShiftLeftU64x2 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { .. } | PackedIntegerUnaryOperation::AbsI8x16 | PackedIntegerUnaryOperation::AbsI32x4 | PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { .. } | PackedIntegerUnaryOperation::ShuffleU32x4 { .. } | PackedIntegerUnaryOperation::ShiftLeftI32x4 { .. } | PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { .. } | PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { .. } | PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { .. } | PackedIntegerUnaryOperation::WidenU8x16ToI16x16 | PackedIntegerUnaryOperation::WidenI16x8ToI32x8 | PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. } | PackedIntegerUnaryOperation::ReduceAddU8x16 | PackedIntegerUnaryOperation::ReduceMinU8x16 | PackedIntegerUnaryOperation::ReduceMaxU8x16 | PackedIntegerUnaryOperation::ReduceAddI16x8 | PackedIntegerUnaryOperation::ReduceMinI16x8 | PackedIntegerUnaryOperation::ReduceMaxI16x8 | PackedIntegerUnaryOperation::ReduceMinU16x8 | PackedIntegerUnaryOperation::ReduceMaxU16x8 | PackedIntegerUnaryOperation::ReduceAddI32x4 | PackedIntegerUnaryOperation::ReduceMinI32x4 | PackedIntegerUnaryOperation::ReduceMaxI32x4 | PackedIntegerUnaryOperation::ReduceMinU32x4 | PackedIntegerUnaryOperation::ReduceMaxU32x4 | PackedIntegerUnaryOperation::LoadLeI16x8 | PackedIntegerUnaryOperation::StoreLeI16x8 | PackedIntegerUnaryOperation::LoadLeU16x8 | PackedIntegerUnaryOperation::StoreLeU16x8 | PackedIntegerUnaryOperation::LoadLeI32x4 | PackedIntegerUnaryOperation::StoreLeI32x4 | PackedIntegerUnaryOperation::StoreLeU32x4 | PackedIntegerUnaryOperation::CastU16x8ToI16x8 | PackedIntegerUnaryOperation::CastI16x8ToU16x8 | PackedIntegerUnaryOperation::CastU32x4ToI32x4 | PackedIntegerUnaryOperation::CastI32x4ToU32x4 | PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 | PackedIntegerUnaryOperation::LowHalfU8x32 | PackedIntegerUnaryOperation::HighHalfU8x32 | PackedIntegerUnaryOperation::LowHalfI16x16 | PackedIntegerUnaryOperation::HighHalfI16x16 | PackedIntegerUnaryOperation::LowHalfI32x8 | PackedIntegerUnaryOperation::HighHalfI32x8 | PackedIntegerUnaryOperation::WidenU8x8ToI32x8 | PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { .. } | PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 | PackedIntegerUnaryOperation::ShiftLeftI16x16 { .. } | PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 | PackedIntegerUnaryOperation::AbsI8x32 | PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 | PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 | PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { .. } | PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 | PackedIntegerUnaryOperation::LoadLeI32x8 | PackedIntegerUnaryOperation::CastU64x2ToU8x16 | PackedIntegerUnaryOperation::CastU8x16ToU64x2 => 8,
                };
                let out8 = packed_unary_lanes(*operation, input)?;
                (
                    integer,
                    count,
                    std::array::from_fn(|i| if i < 8 { out8[i] } else { 0 }),
                )
            }
            OperationKind::CpuSupports { .. }
            | OperationKind::ActivateTaskRegister { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReloadSegmentDescriptors { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::BorrowAt { .. }
            | OperationKind::UpgradeMutability { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::GlobalDescriptorTable { .. }
            | OperationKind::FxState { .. }
            | OperationKind::EstablishAccessReference { .. }
            | OperationKind::EstablishReference { .. }
            | OperationKind::ReleaseReference { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::WriteOnlyPrimitiveStore { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteViewFieldStore { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::StructuralScalarFieldStore { .. }
            | OperationKind::MoveStructuralField { .. }
            | OperationKind::StoreStructuralField { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | OperationKind::MoveStructuralValue { .. }
            | OperationKind::DecomposeStructuralValue { .. }
            | OperationKind::TransformContent { .. }
            | OperationKind::StructuralLeafCopy { .. }
            | OperationKind::StructuralCaseLeafCopy { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::EstablishByteSequenceLiteral { .. }
            | OperationKind::ByteSequenceLength { .. }
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewRead { .. }
            | OperationKind::ElementViewSubslice { .. }
            | OperationKind::ElementViewFixedArray { .. }
            | OperationKind::ElementViewWrite { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::BooleanStructuralField { .. }
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::TrappingInteger { .. }
            | OperationKind::AtomicAccess { .. }
            | OperationKind::AtomicFence { .. } => return Err(malformed()),
        };
        let elements = lanes.into_iter().take(result_count).map(|value| {
            let value = match integer.sign() {
                semantic_vocabulary::IntegerSign::Signed => {
                    semantic_vocabulary::IntegerValue::Signed(i128::from(value))
                }
                semantic_vocabulary::IntegerSign::Unsigned => {
                    semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                        u8::try_from(value).map_err(|_| malformed())?,
                    ))
                }
            };
            Ok(TerminalScalarValue::Integer {
                scalar_type: integer,
                value,
            })
        });
        self.publish_packed_scalar_array(
            result.place,
            result.structural_type,
            result_count as u64,
            elements,
        )
    }

    pub(crate) fn execute_scalar_array_establishment(
        &mut self,
        operation: &terminal_psi::Operation,
        elements: &[ValueId],
    ) -> Result<(), TerminalInterpretError> {
        let result = operation.result.structural().ok_or(malformed())?;
        let (scalar_type, count) = self
            .structural_types()
            .scalar_array_leaf_shape(result.structural_type)
            .ok_or(malformed())?;
        if result.multiplicity != StructuralMultiplicity::Unrestricted
            || !result.claims.is_empty()
            || !result.qualification_establishments.is_empty()
            || u64::try_from(elements.len()).ok() != Some(count)
            || self.structural_values.contains_key(&result.place)
            || self.scalar_array_values.contains_key(&result.place)
        {
            return Err(malformed());
        }
        let contents = elements.iter().map(|element| {
            let value = self.scalar_value(*element)?;
            if value.scalar_type() != scalar_type {
                return Err(malformed());
            }
            Ok(value)
        });
        let mut packed = PackedScalarArrayValue::collect(
            result.structural_type,
            result.qualifications.clone(),
            count,
            contents,
            self.account.as_ref(),
        )?;
        packed.projected_qualifications = result.projected_qualifications.clone();
        self.validate_structural_array_qualifications(
            packed.structural_type,
            &result.qualifications,
        )?;
        self.scalar_array_values
            .publish_packed(result.place, packed)?;
        Ok(())
    }
}

fn packed_binary_lanes(
    operation: semantic_vocabulary::PackedIntegerBinaryOperation,
    left: [i16; 8],
    right: [i16; 8],
) -> Result<[i16; 8], TerminalInterpretError> {
    use semantic_vocabulary::PackedIntegerBinaryOperation::*;
    Ok(match operation {
        WrappingAddI16x8 => std::array::from_fn(|i| left[i].wrapping_add(right[i])),
        WrappingSubI16x8 => std::array::from_fn(|i| left[i].wrapping_sub(right[i])),
        ShuffleI16x8 { lanes } => {
            let inputs = [left, right];
            let mut shuffled = [0; 8];
            for (out, index) in shuffled.iter_mut().zip(lanes.map(usize::from)) {
                *out = inputs.get(index / 8).ok_or(malformed())?[index % 8];
            }
            shuffled
        }
        MinI16x8 => std::array::from_fn(|i| left[i].min(right[i])),
        MaxI16x8 => std::array::from_fn(|i| left[i].max(right[i])),
        CmpEqI16x8 => std::array::from_fn(|i| if left[i] == right[i] { -1 } else { 0 }),
        SaturatingAddI16x8 => std::array::from_fn(|i| left[i].saturating_add(right[i])),
        SaturatingSubI16x8 => std::array::from_fn(|i| left[i].saturating_sub(right[i])),
        SaturatingAddU16x8 => {
            std::array::from_fn(|i| (left[i] as u16).saturating_add(right[i] as u16) as i16)
        }
        SaturatingSubU16x8 => {
            std::array::from_fn(|i| (left[i] as u16).saturating_sub(right[i] as u16) as i16)
        }
        MinU16x8 => std::array::from_fn(|i| (left[i] as u16).min(right[i] as u16) as i16),
        MaxU16x8 => std::array::from_fn(|i| (left[i] as u16).max(right[i] as u16) as i16),
        AvgU16x8 => std::array::from_fn(|i| {
            ((u32::from(left[i] as u16) + u32::from(right[i] as u16) + 1) >> 1) as u16 as i16
        }),
        MulHighU16x8 => std::array::from_fn(|i| {
            ((u32::from(left[i] as u16) * u32::from(right[i] as u16)) >> 16) as u16 as i16
        }),
        CmpGtI16x8 => std::array::from_fn(|i| if left[i] > right[i] { -1 } else { 0 }),
        BitAndI16x8 => std::array::from_fn(|i| left[i] & right[i]),
        BitAndNotI16x8 => std::array::from_fn(|i| (!left[i]) & right[i]),
        BitOrI16x8 => std::array::from_fn(|i| left[i] | right[i]),
        BitXorI16x8 => std::array::from_fn(|i| left[i] ^ right[i]),
        AbsDiffI16x8 => std::array::from_fn(|i| {
            (i32::from(left[i]) - i32::from(right[i])).unsigned_abs() as u16 as i16
        }),
        WrappingMulI16x8 => std::array::from_fn(|i| left[i].wrapping_mul(right[i])),
        MulHighI16x8 => {
            std::array::from_fn(|i| ((i32::from(left[i]) * i32::from(right[i])) >> 16) as i16)
        }
        MulHighRoundScaleI16x8 => std::array::from_fn(|i| {
            let scaled = (((i32::from(left[i]) * i32::from(right[i])) >> 14) + 1) >> 1;
            scaled.clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16
        }),
        WrappingAddU8x16
        | WrappingAddU32x4
        | UdotU8x16ToU32x4
        | BitXorU64x2
        | ClmulStepU64x2
        | ShuffleBytesU8x16
        | AlignRightBytesU8x16 { .. }
        | BitOrU8x16
        | CmpEqU8x16
        | CmpGtI8x16
        | BitAndU8x16
        | BitAndNotU8x16
        | BitAndU16x8
        | BitAndNotU16x8
        | BitOrU16x8
        | BitXorU16x8
        | BitAndI8x16
        | BitAndNotI8x16
        | BitOrI8x16
        | BitXorI8x16
        | BitAndI32x4
        | BitAndNotI32x4
        | BitOrI32x4
        | BitXorI32x4
        | BitAndU32x4
        | BitAndNotU32x4
        | BitXorU32x4
        | BitOrU32x4
        | UnpackLowDoublewordsU32x4
        | UnpackHighDoublewordsU32x4
        | UnpackLowQuadwordsU32x4
        | UnpackHighQuadwordsU32x4
        | UnpackLowDoublewordsI32x4
        | UnpackHighDoublewordsI32x4
        | UnpackLowQuadwordsI32x4
        | UnpackHighQuadwordsI32x4
        | UnpackLowBytesU8x16
        | UnpackHighBytesU8x16
        | UnpackLowWordsU8x16
        | UnpackHighWordsU8x16
        | UnpackLowDoublewordsU8x16
        | UnpackHighDoublewordsU8x16
        | UnpackLowQuadwordsU8x16
        | UnpackHighQuadwordsU8x16
        | WrappingSubU8x16
        | MinU8x16
        | MaxU8x16
        | CmpEqU32x4
        | CmpGtI32x4
        | WrappingAddI32x4
        | WrappingMulI32x4
        | WrappingSubI32x4
        | WrappingSubU32x4
        | WrappingAddU64x2
        | WrappingSubU64x2
        | SaturatingAddU8x16
        | SaturatingSubU8x16
        | SaturatingAddI8x16
        | SaturatingSubI8x16
        | MinI8x16
        | MaxI8x16
        | MinI32x4
        | MaxI32x4
        | MinU32x4
        | MaxU32x4
        | AvgU8x16
        | AvgU8x8
        | WidenAddU8x8ToI16x8
        | WidenAddLowU8x16ToI16x8
        | WidenAddHighU8x16ToI16x8
        | WidenMulU8x8ToU16x8
        | WrappingAddI16x16
        | WrappingSubI16x16
        | MulAddWordsI16x16ToI32x8
        | WrappingAddI32x8
        | WrappingSubI32x8
        | WrappingMulI32x8
        | PackI32x8PairToI16x16Saturating
        | NarrowPairI16x16ToU8x32Saturating
        | WrappingAddU8x32
        | WrappingSubU8x32
        | SaturatingAddU8x32
        | SaturatingAddI8x32
        | WrappingAddU16x16
        | WrappingSubU16x16
        | WrappingMulU16x16
        | SaturatingAddU16x16
        | SaturatingSubU16x16
        | MinU16x16
        | MaxU16x16
        | CmpEqU16x16
        | BitAndU16x16
        | BitOrU16x16
        | BitXorU16x16
        | WrappingAddI64x4
        | WrappingSubI64x4
        | CmpEqI64x4
        | CmpGtI64x4
        | BitAndI64x4
        | BitOrI64x4
        | BitXorI64x4
        | WrappingAddU16x32
        | WrappingSubU16x32
        | WrappingMulU16x32
        | SaturatingAddU16x32
        | SaturatingSubU16x32
        | MinU16x32
        | MaxU16x32
        | BitAndU16x32
        | BitOrU16x32
        | BitXorU16x32
        | WrappingAddI64x8
        | WrappingSubI64x8
        | BitAndI64x8
        | BitOrI64x8
        | BitXorI64x8
        | WrappingAddI8x64
        | WrappingSubI8x64
        | SaturatingAddI8x64
        | SaturatingSubI8x64
        | MinI8x64
        | MaxI8x64
        | BitAndI8x64
        | BitOrI8x64
        | BitXorI8x64
        | SaturatingSubI8x32
        | MinI8x32
        | MaxI8x32
        | CmpGtI8x32
        | BitAndNotU8x32
        | SaturatingSubU8x32
        | BitXorU8x32
        | BitAndU8x32
        | BitOrU8x32
        | MinU8x32
        | ShuffleBytesU8x32
        | MaxU8x32
        | EqualU8x32
        | UnpackLowWordsInLanesI16x16
        | UnpackHighWordsInLanesI16x16
        | PackI32x8PairInLanesToI16x16Saturating
        | UnpackLowDoublewordsInLanesI16x16
        | UnpackHighDoublewordsInLanesI16x16
        | UnpackLowQuadwordsInLanesI16x16
        | UnpackHighQuadwordsInLanesI16x16
        | NarrowPairInLanesI16x16ToU8x32Saturating
        | MulAddWordsToI32x4
        | CmpEqU64x2
        | CmpGtI64x2
        | PackI32x4PairToI16x8Saturating
        | ConcatU8x8
        | NarrowPairI16x8ToU8x16Saturating
        | CmpGeU16x8
        | CmpGtU16x8
        | SubHalvingU16x8
        | ShiftLanesI16x8
        | ShiftLanesU16x8
        | BroadcastPairI16x4ToI16x16
        | ConcatPairU8x16ToU8x32
        | ConcatPairI16x8ToI16x16
        | ConcatPairI32x4ToI32x8
        | WrappingMulI16x16
        | MulHighRoundScaleI16x16
        | UnpackLowDwordsInLanesI32x8
        | UnpackHighDwordsInLanesI32x8
        | UnpackLowBytesInLanesU8x32
        | UnpackHighBytesInLanesU8x32
        | UnpackLowWordsInLanesU8x32
        | UnpackHighWordsInLanesU8x32
        | MinI32x8
        | MaxI32x8
        | BitAndI32x8
        | BitOrI32x8
        | PermuteVarI32x8
        | MinI16x16
        | MaxI16x16
        | BitOrI16x16
        | CmpGtI16x16
        | BitAndI16x16
        | BitAndNotI16x16
        | AbsDiffI16x16
        | MulHighI16x16
        | MulAddBytesU8x16I8x16SaturatingToI16x8
        | MulAddBytesU8x32I8x32SaturatingToI16x16
        | AlignRightBytesU8x32 { .. }
        | Permute2x128I16x16 { .. } => {
            return Err(malformed());
        }
    })
}

fn clmul64(a: u64, b: u64) -> u128 {
    let mut res = 0u128;
    let a128 = u128::from(a);
    for i in 0..64 {
        if ((b >> i) & 1) != 0 {
            res ^= a128 << i;
        }
    }
    res
}

fn packed_unary_lanes(
    operation: semantic_vocabulary::PackedIntegerUnaryOperation,
    input: [i16; 8],
) -> Result<[i16; 8], TerminalInterpretError> {
    use semantic_vocabulary::PackedIntegerUnaryOperation::*;
    Ok(match operation {
        ShiftRightArithmeticI16x8 {
            count: count @ 0..=15,
        } => input.map(|lane| lane >> count),
        ShiftLeftI16x8 {
            count: count @ 0..=15,
        } => input.map(|lane| ((lane as u16) << count) as i16),
        ShiftRightLogicalI16x8 {
            count: count @ 0..=15,
        } => input.map(|lane| ((lane as u16) >> count) as i16),
        ShiftRightArithmeticI16x8 { .. }
        | ShiftLeftI16x8 { .. }
        | ShiftRightLogicalI16x8 { .. } => return Err(malformed()),
        WidenU8x8ToI16x8 => input,
        NarrowI16x8ToU8x8Saturating => input.map(|lane| lane.clamp(0, 255)),
        LoadI16x4ZeroExtend | WidenU8x4ToI16x8 => {
            [input[0], input[1], input[2], input[3], 0, 0, 0, 0]
        }
        WidenDupU8x4ToI16x8 => [
            input[0], input[0], input[1], input[1], input[2], input[2], input[3], input[3],
        ],
        NarrowI16x8ToU8x4Saturating => [
            input[0].clamp(0, 255),
            input[1].clamp(0, 255),
            input[2].clamp(0, 255),
            input[3].clamp(0, 255),
            0,
            0,
            0,
            0,
        ],
        AbsI16x8 => input.map(|lane| lane.wrapping_abs()),
        ShiftRightArithmeticI32x4 { .. }
        | RoundingShiftRightArithmeticI32x4 { .. }
        | WidenI16x4ToI32x4
        | WidenLowI16x8ToI32x4
        | WidenHighI16x8ToI32x4
        | NarrowI32x4ToI16x4Saturating
        | Deinterleave3U8x16
        | Interleave3U8x16
        | Deinterleave4U8x16
        | Interleave4U8x16
        | Interleave4U8x8
        | MovemaskU8x16
        | MovemaskU32x4
        | MovemaskU64x2
        | ShiftRightArithmeticI16x16 { .. }
        | ShiftRightArithmeticI32x8 { .. }
        | WidenU8x16ToI16x16
        | WidenI16x8ToI32x8
        | WidenU8x8ToI32x8
        | ShiftLeftU32x4 { .. }
        | ShiftRightLogicalU32x4 { .. }
        | ShiftLeftI32x4 { .. }
        | ShiftRightLogicalI32x4 { .. }
        | RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. }
        | ShiftLeftU64x2 { .. }
        | ShiftRightLogicalU64x2 { .. }
        | AbsI8x16
        | AbsI32x4
        | ShiftLeftBytesU8x16 { .. }
        | ShiftRightBytesU8x16 { .. }
        | ShuffleU32x4 { .. }
        | LoadLeU32x4
        | RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. }
        | ReduceAddU8x16
        | ReduceMinU8x16
        | ReduceMaxU8x16
        | ReduceAddI16x8
        | ReduceMinI16x8
        | ReduceMaxI16x8
        | ReduceMinU16x8
        | ReduceMaxU16x8
        | ReduceAddI32x4
        | ReduceMinI32x4
        | ReduceMaxI32x4
        | ReduceMinU32x4
        | ReduceMaxU32x4
        | LoadLeI16x8
        | StoreLeI16x8
        | LoadLeU16x8
        | StoreLeU16x8
        | LoadLeI32x4
        | StoreLeI32x4
        | StoreLeU32x4
        | CastU16x8ToI16x8
        | CastI16x8ToU16x8
        | CastU32x4ToI32x4
        | CastI32x4ToU32x4
        | CastU64x2ToU8x16
        | CastU8x16ToU64x2
        | WidenLowInLanesU8x32ToI16x16
        | WidenHighInLanesU8x32ToI16x16
        | LowHalfU8x32
        | HighHalfU8x32
        | LowHalfI16x16
        | HighHalfI16x16
        | LowHalfI32x8
        | HighHalfI32x8
        | ShiftRightLogicalI32x8 { .. }
        | LoadLeI32x8
        | BitcastI32x8ToU8x32
        | ShiftLeftI16x16 { .. }
        | BitcastI16x16ToU8x32
        | AbsI8x32
        | BitcastI8x32ToU8x32
        | BitcastU8x32ToI8x32
        | ShiftRightLogicalI16x16 { .. }
        | BitcastU8x32ToI16x16
        | MovemaskU8x32 => return Err(malformed()),
    })
}
