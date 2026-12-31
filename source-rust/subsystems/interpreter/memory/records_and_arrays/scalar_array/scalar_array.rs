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
//   their final loan ends.
// - `initialization` tracks zero-leaf empty arrays and bulk-zeroed subtrees
//   without materializing per-element rows.
// - `loans` captures borrowed fixed-array and element-view loans over packed
//   arrays or projected structural storage.
// - `packed_lanes` owns shared operand validation, lane decoding, streaming
//   publication, generic lane combinators, and pure scalar/IEEE-754 helpers.
// - `packed_integer`, `packed_integer_unary_ternary`, and `packed_float`
//   dispatch every packed SIMD variant in a single exhaustive match.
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
mod packed_float;
mod packed_integer;
mod packed_integer_unary_ternary;
mod packed_lanes;
mod rounds;
#[cfg(test)]
use packed_integer::packed_binary_lanes;
#[cfg(test)]
use packed_integer_unary_ternary::packed_unary_lanes;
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
        snapshot.qualifications = parameter.qualifications.to_vec();
        snapshot.projected_qualifications = parameter.projected_qualifications.to_vec();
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
            let value = match crate::storage::scalar_slots::ScalarSlots::dense_index(*element) {
                Some(slot) => self.values.get_dense(slot).cloned().ok_or(malformed())?,
                None => self.scalar_value(*element)?,
            };
            if value.scalar_type() != scalar_type {
                return Err(malformed());
            }
            Ok(value)
        });
        let mut packed = PackedScalarArrayValue::collect(
            result.structural_type,
            result.qualifications.to_vec(),
            count,
            contents,
            self.account.as_ref(),
        )?;
        packed.projected_qualifications = result.projected_qualifications.to_vec();
        self.validate_structural_array_qualifications(
            packed.structural_type,
            &result.qualifications,
        )?;
        self.scalar_array_values
            .publish_packed(result.place, packed)?;
        Ok(())
    }
}
