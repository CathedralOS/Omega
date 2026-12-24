// Exports original guest storage allocations to a host handler via
// `prepare_original_storage`, installs validated `TerminalScalarBacking` residents,
// and switches scalar and structural loans into `direct_original` mode.

use super::{BoundaryStorageInputs, TerminalBoundaryStorageBuffer};
use crate::boundary::structural_inputs::byte_arrays::byte_array_length;
use crate::boundary::structural_inputs::byte_arrays::storage::scalar_byte;
use crate::{
    boundary::effects::{TerminalEffectHandler, original_storage::*},
    boundary::errors::{TerminalInterpretError, malformed},
    boundary::values::{StructuralFieldNamespace, StructuralRuntimePlace, TerminalStructuralValue},
    engine::execution::TerminalExecution,
    engine::execution::frame_field_mut,
    storage::primitive_storage::{ArrayCell, PrimitiveStorage, PrimitiveStorageEndpoint},
    storage::scalar_storage::{ScalarCell, ScalarStorageRows},
};
use semantic_vocabulary::{BoundaryMachineId, CanonicalStructuralPathSegment as Path, IntegerType};
use terminal_psi::{StructuralAccess, StructuralPathSegment};

struct CapturedOriginal {
    owner: Option<StructuralRuntimePlace>, // None for raw immutable byte allocations that have no structural owner place.
    request: TerminalOriginalStorageRequest,
    endpoints: Vec<PrimitiveStorageEndpoint>, // Empty for raw byte allocations; otherwise 1:1 with `request.values`.
}

fn capture_byte_view(
    execution: &mut TerminalExecution<'_>,
    binding: &super::byte_views::BoundaryByteViewBinding,
    identity_cursor: &mut Option<u64>,
) -> Result<CapturedOriginal, TerminalInterpretError> {
    let (mut capture, offset, length) = if let Some(window) = binding.array_window()? {
        let original = execution
            .original_byte_array_owner(&window.array, identity_cursor)
            .map_err(|error| error.in_argument_preparation("resolve original byte-array owner"))?;
        if byte_array_length(&execution.structural_types(), window.array_type).is_none() {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "original byte-view window requires its actual whole-u8 array geometry",
            ));
        }
        let end = window
            .offset
            .checked_add(window.length)
            .ok_or(malformed())?;
        if end > execution.stored_byte_array_length(&window.array)? {
            return Err(malformed());
        }
        if window.length != binding.entry_bytes().len() {
            return Err(malformed());
        }
        if binding.access == StructuralAccess::MutableBorrow
            && !execution.normal_qualifications_cover(
                &original,
                &original.qualifications,
                &original.projected_qualifications,
                &[],
            )?
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "mutable original byte array lacks its owner qualification preservation",
            ));
        }
        let entry_bytes = binding.entry_bytes();
        let mut values = Vec::with_capacity(window.length);
        let mut endpoints = Vec::with_capacity(window.length);
        for index in window.offset..end {
            let storage = PrimitiveStorage {
                endpoint: PrimitiveStorageEndpoint::ArrayElement {
                    array: window.array.clone(),
                    index,
                },
                encoding: None,
            };
            if binding.access == StructuralAccess::MutableBorrow {
                execution.validate_scalar_loan_qualifications(&storage)?;
            }
            let value = execution
                .original_scalar(&original, &storage)
                .map_err(|error| {
                    error.in_argument_preparation("capture original byte-array cell")
                })?;
            if scalar_byte(&value.value)? != entry_bytes[index - window.offset] {
                return Err(malformed());
            }
            values.push(value);
            endpoints.push(storage.endpoint);
        }
        let request = execution.original_storage_request(
            &original,
            binding.argument_index,
            binding.access,
            Vec::new(),
            values,
        )?;
        (
            CapturedOriginal {
                owner: Some(StructuralRuntimePlace::from(&original)),
                request,
                endpoints,
            },
            window.offset,
            window.length,
        )
    } else {
        let bytes = binding.raw_bytes()?;
        let (namespace, extent, offset) = bytes.original_byte_allocation().ok_or(
            TerminalInterpretError::UnsupportedSemanticVariant(
                "original byte allocation identity is exhausted",
            ),
        )?;
        let length = bytes.len();
        if binding.access != StructuralAccess::SharedBorrow
            || !offset.checked_add(length).is_some_and(|end| end <= extent)
        {
            return Err(malformed());
        }
        let scalar_type = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
            .map_err(|_| malformed())?;
        let values = bytes
            .bytes()
            .iter()
            .enumerate()
            .map(|(relative, byte)| {
                let index = offset.checked_add(relative).ok_or(malformed())?;
                let backing = execution
                    .original_byte_cells
                    .get(&(namespace, index))
                    .map(|cell| {
                        if !cell.owner.shares_backing(bytes) {
                            return Err(malformed());
                        }
                        Ok(cell.backing.clone())
                    })
                    .transpose()?;
                Ok(TerminalOriginalScalarValue {
                    path: vec![Path::FixedIndex(
                        u64::try_from(index).map_err(|_| malformed())?,
                    )],
                    value: crate::TerminalScalarValue::Integer {
                        scalar_type,
                        value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(*byte)),
                    },
                    backing,
                })
            })
            .collect::<Result<Vec<_>, TerminalInterpretError>>()?;
        (
            CapturedOriginal {
                owner: None,
                request: TerminalOriginalStorageRequest {
                    root: TerminalOriginalStorageRoot {
                        artifact: execution.program.identity.semantic(),
                        namespace,
                        allocation: 1,
                    },
                    structural_type: binding.view_type(),
                    argument_index: binding.argument_index,
                    referent: Vec::new(),
                    access: binding.access,
                    values,
                    allocation_contents: Vec::new(),
                    argument_path: Vec::new(),
                    view_type: binding.view_type(),
                    references: Vec::new(),
                    scalar_projection: None,
                    byte_extent: Some(extent),
                    byte_window: None,
                },
                endpoints: Vec::new(),
            },
            offset,
            length,
        )
    };
    capture.request.view_type = binding.view_type();
    capture.request.byte_window = Some((offset, length));
    capture.request.scalar_projection = Some(
        capture
            .request
            .values
            .iter()
            .enumerate()
            .map(|(relative, value)| {
                Ok((
                    vec![Path::FixedIndex(
                        u64::try_from(relative).map_err(|_| malformed())?,
                    )],
                    value.path.clone(),
                ))
            })
            .collect::<Result<Vec<_>, TerminalInterpretError>>()?,
    );
    Ok(capture)
}

impl BoundaryStorageInputs {
    pub(crate) fn prepare_original_storage(
        &mut self,
        execution: &mut TerminalExecution<'_>,
        handler: &mut impl TerminalEffectHandler,
        boundary: BoundaryMachineId,
        identity_cursor: &mut Option<u64>,
        original: bool,
    ) -> Result<(), TerminalInterpretError> {
        if !original {
            return Ok(());
        }
        let mut captures = Vec::with_capacity(
            self.scalars.bindings.len() + self.structural.len() + self.byte_views.len(),
        );
        let mut scalar_storages = Vec::with_capacity(self.scalars.bindings.len());
        for binding in &self.scalars.bindings {
            let storage = original_scalar_storage(execution, &binding.storage)?;
            scalar_storages.push(storage.clone());
            let original = execution.original_scalar_owner(&storage, identity_cursor)?;
            if binding.access == StructuralAccess::MutableBorrow
                && !execution.normal_qualifications_cover(
                    &original,
                    &original.qualifications,
                    &original.projected_qualifications,
                    &[],
                )?
            {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "mutable original scalar storage lacks its owner qualification preservation",
                ));
            }
            let value = execution.original_scalar(&original, &storage)?;
            let allocation_contents =
                execution.original_scalar_allocation(binding.source, &original, &storage)?;
            let mut request = execution.original_storage_request(
                &original,
                binding.argument_index,
                binding.access,
                value.path.clone(),
                vec![value],
            )?;
            request.allocation_contents = allocation_contents;
            captures.push(CapturedOriginal {
                owner: Some(StructuralRuntimePlace::from(&original)),
                request,
                endpoints: vec![storage.endpoint.clone()],
            });
        }
        for binding in &self.structural {
            capture_graph(
                execution,
                binding.source,
                &binding.source_path,
                &binding.referent,
                binding.aggregate.as_ref(),
                Some(&binding.scalars),
                identity_cursor,
                binding.argument_index,
                binding.access,
                &binding.normal_qualifications,
                Vec::new(),
                &mut Vec::new(),
                &mut captures,
            )?;
        }
        for binding in &self.byte_views {
            captures.push(
                capture_byte_view(execution, binding, identity_cursor)
                    .map_err(|error| error.in_argument_preparation("capture original byte view"))?,
            );
        }
        let mut owners = Vec::with_capacity(captures.len());
        let mut requests = Vec::with_capacity(captures.len());
        let mut endpoints = Vec::with_capacity(captures.len());
        for capture in captures {
            owners.push(capture.owner);
            requests.push(capture.request);
            endpoints.push(capture.endpoints);
        }
        let returned = handler
            .prepare_original_storage(boundary, &requests)
            .map_err(TerminalInterpretError::ResidentStorage)?;
        if returned.len() != requests.len() {
            return Err(malformed());
        }
        let mut prepared = Vec::new();
        let mut raw_prepared = Vec::new();
        let mut raw_cells: crate::storage::runtime_rows::RuntimeRows<
            (u64, usize),
            OriginalByteCell,
        > = crate::storage::runtime_rows::RuntimeRows::new(execution.account.as_ref());
        for ((request, endpoints), backings) in requests.iter().zip(endpoints).zip(returned) {
            if backings.len() != request.values.len() {
                return Err(malformed());
            }
            if request.byte_extent.is_some() {
                if !endpoints.is_empty() || request.access != StructuralAccess::SharedBorrow {
                    return Err(malformed());
                }
                let owner = if request.values.is_empty() {
                    None
                } else {
                    Some(
                        self.byte_views
                            .iter()
                            .find(|binding| binding.argument_index == request.argument_index)
                            .ok_or(malformed())?
                            .raw_bytes()?,
                    )
                };
                for (value, backing) in request.values.iter().zip(&backings) {
                    ScalarCell::resident(value.value.clone(), backing.clone())?;
                    let [Path::FixedIndex(index)] = value.path.as_slice() else {
                        return Err(malformed());
                    };
                    let key = (
                        request.root.namespace,
                        usize::try_from(*index).map_err(|_| malformed())?,
                    );
                    let owner = owner.ok_or(malformed())?;
                    if let Some(cell) = execution
                        .original_byte_cells
                        .get(&key)
                        .or_else(|| raw_cells.get(&key))
                    {
                        if !cell.owner.shares_backing(owner)
                            || !std::rc::Rc::ptr_eq(&cell.backing, backing)
                        {
                            return Err(malformed());
                        }
                    } else {
                        raw_cells.insert(
                            key,
                            OriginalByteCell {
                                owner: owner.clone(),
                                backing: backing.clone(),
                            },
                        )?;
                    }
                }
                raw_prepared.push((request.argument_index, backings));
                continue;
            }
            if endpoints.len() != backings.len() {
                return Err(malformed());
            }
            for ((endpoint, original), backing) in
                endpoints.into_iter().zip(&request.values).zip(backings)
            {
                prepared.push((
                    endpoint,
                    ScalarCell::resident(original.value.clone(), backing).map_err(|error| {
                        error.in_argument_preparation("validate original resident scalar")
                    })?,
                ));
            }
        }
        // An untouched zero has no row yet. Charge for every new row
        // before publishing the host's original allocations.
        let mut primitive_cells = ScalarStorageRows::new(execution.account.as_ref());
        let mut field_cells = ScalarStorageRows::new(execution.account.as_ref());
        for (endpoint, resident) in &prepared {
            match endpoint {
                PrimitiveStorageEndpoint::Scalar(home) => {
                    execution
                        .structural_primitive_storage
                        .prepare_resident_install(home, resident, &mut primitive_cells)?;
                    continue;
                }
                PrimitiveStorageEndpoint::ScalarField(field) => {
                    execution
                        .structural_scalar_fields
                        .prepare_resident_install(field, resident, &mut field_cells)?;
                    continue;
                }
                PrimitiveStorageEndpoint::CaseTagByte { .. }
                | PrimitiveStorageEndpoint::RepresentationByte(_)
                | PrimitiveStorageEndpoint::Projection { .. }
                | PrimitiveStorageEndpoint::ArrayElement { .. }
                | PrimitiveStorageEndpoint::OwnedArrayElement { .. }
                | PrimitiveStorageEndpoint::ViewByte { .. } => {}
            }
            let storage = PrimitiveStorage {
                endpoint: endpoint.clone(),
                encoding: None,
            };
            if let Some(cell) = execution.array_cell(&storage)? {
                let (home, index) = match cell {
                    ArrayCell::Frame { home, index } => (home, index),
                    ArrayCell::Structural { array, index } => {
                        let account = execution.account.clone();
                        execution
                            .runtime_byte_array_mut(&array)?
                            .ok_or(malformed())?
                            .prepare_resident_install(index, resident, account.as_ref())?;
                        continue;
                    }
                };
                let (depth, place, _) = home.scalar_array_frame();
                let arrays = frame_field_mut!(execution, depth, scalar_array_values);
                arrays
                    .backing_mut(&place)
                    .ok_or(malformed())?
                    .prepare_resident_install(index, resident)
                    .map_err(|error| {
                        error.in_argument_preparation("prepare original frame-array residence")
                    })?;
            }
        }
        let mut original_roots =
            crate::storage::runtime_rows::RuntimeRows::new(execution.account.as_ref());
        for (owner, request) in owners.into_iter().zip(&requests) {
            let Some(owner) = owner else {
                continue;
            };
            let allocation = OriginalStorageAllocation {
                root: request.root,
                structural_type: request.structural_type,
            };
            stage_original_storage_root(
                &execution.original_storage_roots,
                &mut original_roots,
                owner,
                allocation,
            )?;
        }
        // Validate all storage-accounting appends before mutating any table so
        // an out-of-budget failure leaves execution state untouched.
        execution
            .structural_primitive_storage
            .validate_append(&primitive_cells)?;
        execution
            .structural_scalar_fields
            .validate_append(&field_cells)?;
        execution.original_byte_cells.validate_append(&raw_cells)?;
        execution
            .original_storage_roots
            .append(&mut original_roots)?;
        execution.original_byte_cells.append(&mut raw_cells)?;
        execution
            .structural_primitive_storage
            .append(&mut primitive_cells)?;
        execution
            .structural_scalar_fields
            .append(&mut field_cells)?;
        for (endpoint, resident) in prepared {
            let cell = match endpoint {
                PrimitiveStorageEndpoint::Scalar(home) => {
                    execution.structural_primitive_storage.get_mut(&home)
                }
                PrimitiveStorageEndpoint::ScalarField(field) => {
                    execution.structural_scalar_fields.get_mut(&field)
                }
                PrimitiveStorageEndpoint::CaseTagByte { .. }
                | PrimitiveStorageEndpoint::RepresentationByte(_)
                | PrimitiveStorageEndpoint::Projection { .. }
                | PrimitiveStorageEndpoint::ArrayElement { .. }
                | PrimitiveStorageEndpoint::OwnedArrayElement { .. }
                | PrimitiveStorageEndpoint::ViewByte { .. } => {
                    let storage = PrimitiveStorage {
                        endpoint,
                        encoding: None,
                    };
                    let (home, index) = match execution.array_cell(&storage)?.ok_or(malformed())? {
                        ArrayCell::Frame { home, index } => (home, index),
                        ArrayCell::Structural { array, index } => {
                            execution
                                .structural_byte_storage
                                .get_mut(&array)
                                .ok_or(malformed())?
                                .install_resident(index, resident)?;
                            execution.byte_storage_may_have_residents = true;
                            continue;
                        }
                    };
                    let (depth, place, _) = home.scalar_array_frame();
                    let arrays = frame_field_mut!(execution, depth, scalar_array_values);
                    arrays
                        .backing_mut(&place)
                        .ok_or(malformed())?
                        .install_resident(index, resident)?;
                    continue;
                }
            }
            .ok_or(malformed())?;
            *cell = resident;
        }
        for (argument_index, residents) in raw_prepared {
            self.byte_views
                .iter_mut()
                .find(|binding| binding.argument_index == argument_index)
                .ok_or(malformed())?
                .residents = residents;
        }
        for request in requests {
            if !request.argument_path.is_empty() {
                continue;
            }
            let loan = request.loan();
            let buffer = self
                .buffers
                .iter_mut()
                .find(|buffer| match buffer {
                    TerminalBoundaryStorageBuffer::Scalar(buffer) => {
                        buffer.argument_index() == request.argument_index
                    }
                    TerminalBoundaryStorageBuffer::Structural(buffer) => {
                        buffer.argument_index() == request.argument_index
                    }
                    TerminalBoundaryStorageBuffer::ByteView(buffer) => {
                        buffer.argument_index() == request.argument_index
                    }
                })
                .ok_or(malformed())?;
            match buffer {
                TerminalBoundaryStorageBuffer::Scalar(buffer) => {
                    buffer.original_storage = Some(loan)
                }
                TerminalBoundaryStorageBuffer::Structural(buffer) => {
                    buffer.original_storage = Some(loan)
                }
                TerminalBoundaryStorageBuffer::ByteView(buffer) => {
                    buffer.original_storage = Some(loan)
                }
            }
        }
        for (binding, storage) in self.scalars.bindings.iter_mut().zip(scalar_storages) {
            binding.direct_original = true;
            binding.resident_storage = Some(storage);
        }
        for binding in &mut self.structural {
            binding.direct_original = true;
        }
        Ok(())
    }
}

fn original_scalar_storage(
    execution: &TerminalExecution<'_>,
    storage: &PrimitiveStorage,
) -> Result<PrimitiveStorage, TerminalInterpretError> {
    Ok(PrimitiveStorage {
        endpoint: crate::storage::primitive_storage::original_scalar_storage_endpoint(
            execution,
            &storage.endpoint,
        )?,
        encoding: storage.encoding,
    })
}

fn endpoint_parent(
    endpoint: &PrimitiveStorageEndpoint,
) -> Result<&StructuralRuntimePlace, TerminalInterpretError> {
    match endpoint {
        PrimitiveStorageEndpoint::Scalar(home) => Ok(home),
        PrimitiveStorageEndpoint::ScalarField(field) => Ok(&field.parent),
        PrimitiveStorageEndpoint::CaseTagByte { .. }
        | PrimitiveStorageEndpoint::RepresentationByte(_)
        | PrimitiveStorageEndpoint::Projection { .. }
        | PrimitiveStorageEndpoint::ArrayElement { .. }
        | PrimitiveStorageEndpoint::OwnedArrayElement { .. }
        | PrimitiveStorageEndpoint::ViewByte { .. } => {
            Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "original foreign storage requires its captured array or descriptor home",
            ))
        }
    }
}

impl TerminalExecution<'_> {
    fn original_byte_array_owner(
        &mut self,
        array: &crate::boundary::structural_inputs::byte_arrays::storage::ArrayStorage,
        identity_cursor: &mut Option<u64>,
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        use crate::boundary::structural_inputs::byte_arrays::storage::ArrayStorageHome;
        match array.home {
            ArrayStorageHome::Component => Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "a component byte loan does not transfer its enclosing allocation to a host",
            )),
            ArrayStorageHome::Frame {
                depth,
                place,
                structural_type,
            } => {
                let identity = self
                .array_storage_identity_staged(depth, place, identity_cursor)
                .map_err(|error| TerminalInterpretError::StructuralArgumentPreparation {
                    stage: "resolve original frame-array identity",
                    detail: format!(
                        "depth {depth}, place {place:?}, type {structural_type:?}, current depth {}: {error:?}",
                        self.call_stack.current()
                    )
                    .into(),
                })?;
                Ok(TerminalStructuralValue::minted(
                    identity,
                    structural_type,
                    self.frame_array(depth, place)
                        .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                            "original frame-array payload is absent",
                        ))?
                        .qualifications
                        .clone(),
                ))
            }
            ArrayStorageHome::Runtime => {
                let structural_type = match self.structural_byte_storage.get(&array.referent) {
                    Some(payload) => payload.structural_type,
                    None => {
                        self.array_initialization
                            .zero_byte_array(&self.structural_types(), &array.referent)?
                            .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                                "original runtime byte-array payload is absent",
                            ))?
                            .0
                    }
                };
                let mut source = TerminalStructuralValue::minted(
                    array.referent.opaque_identity,
                    structural_type,
                    Vec::new(),
                );
                source.path = array.referent.path.clone();
                self.original_storage_owner(&source).map_err(|error| {
                    error.in_argument_preparation("resolve original runtime-array enclosing owner")
                })
            }
        }
    }

    fn original_scalar_allocation(
        &self,
        source: semantic_vocabulary::PlaceId,
        original: &TerminalStructuralValue,
        storage: &PrimitiveStorage,
    ) -> Result<Vec<TerminalOriginalScalarValue>, TerminalInterpretError> {
        if let Some(ArrayCell::Frame { home, index }) = self.array_cell(storage)? {
            let (depth, place, _) = home.scalar_array_frame();
            let length = self.frame_array(depth, place).ok_or(malformed())?.len();
            let mut allocation_scalars = Vec::with_capacity(length.saturating_sub(1));
            for cell in 0..length {
                if cell == index {
                    continue;
                }
                allocation_scalars.push(self.original_scalar(
                    original,
                    &PrimitiveStorage {
                        endpoint: PrimitiveStorageEndpoint::OwnedArrayElement { home, index: cell },
                        encoding: None,
                    },
                )?);
            }
            return Ok(allocation_scalars);
        }
        let leaves = crate::storage::structural_storage::contents::describe(
            self,
            original,
            StructuralAccess::SharedBorrow,
            None,
        )?
        .leaves;
        let (_, scalars) = crate::storage::structural_storage::contents::capture(
            self,
            source,
            original,
            None,
            None,
            StructuralAccess::SharedBorrow,
            &leaves,
            &[],
            None,
        )?;
        scalars
            .into_iter()
            .filter(|scalar| scalar.storage.endpoint != storage.endpoint)
            .map(|scalar| self.original_scalar(original, &scalar.storage))
            .collect()
    }

    fn original_scalar_owner(
        &mut self,
        storage: &PrimitiveStorage,
        identity_cursor: &mut Option<u64>,
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        if let Some(cell) = self.array_cell(storage)? {
            let home = match cell {
                ArrayCell::Frame { home, .. } => home,
                ArrayCell::Structural { array, .. } => {
                    let structural_type = match self.structural_byte_storage.get(&array) {
                        Some(payload) => payload.structural_type,
                        None => {
                            self.array_initialization
                                .zero_byte_array(&self.structural_types(), &array)?
                                .ok_or_else(malformed)?
                                .0
                        }
                    };
                    let mut source = TerminalStructuralValue::minted(
                        array.opaque_identity,
                        structural_type,
                        Vec::new(),
                    );
                    source.path = array.path;
                    return self.original_storage_owner(&source);
                }
            };
            let (depth, place, structural_type) = home.scalar_array_frame();
            let identity = self.array_storage_identity_staged(depth, place, identity_cursor)?;
            return Ok(TerminalStructuralValue::minted(
                identity,
                structural_type,
                self.frame_array(depth, place)
                    .ok_or(malformed())?
                    .qualifications
                    .clone(),
            ));
        }
        let parent = endpoint_parent(&storage.endpoint)?;
        let mut source = TerminalStructuralValue::minted(
            parent.opaque_identity,
            self.actual_storage_type_from_owner(parent)?,
            Vec::new(),
        );
        source.path = parent.path.clone();
        self.original_storage_owner(&source)
    }

    fn original_storage_owner(
        &self,
        source: &TerminalStructuralValue,
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        let source_home = StructuralRuntimePlace::from(source);
        let selected = self
            .original_storage_roots
            .iter()
            .filter(|(home, _)| {
                home.opaque_identity == source_home.opaque_identity
                    && source_home.path.starts_with(&home.path)
            })
            .min_by_key(|(home, _)| home.path.len());
        if let Some((home, allocation)) = selected {
            let mut original = TerminalStructuralValue::minted(
                home.opaque_identity,
                allocation.structural_type,
                Vec::new(),
            );
            original.path = home.path.clone();
            return Ok(original);
        }
        let original = match self
            .maybe_original_owned_allocation(source)
            .map_err(|error| error.in_argument_preparation("resolve live original allocation"))?
        {
            Some(original) => original.value,
            None => {
                let owner = self.live_reference_storage_owner(&source_home)?.ok_or(
                    TerminalInterpretError::UnsupportedSemanticVariant(
                        "storage source has no live supplying allocation",
                    ),
                )?;
                if self.actual_storage_type(owner, &source_home)? != source.structural_type {
                    return Err(malformed());
                }
                owner.clone()
            }
        };
        if !original.path.is_empty() {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "original storage requires retained enclosing geometry after projected transfer",
            ));
        }
        Ok(original)
    }

    fn original_storage_request(
        &self,
        original: &TerminalStructuralValue,
        argument_index: usize,
        access: StructuralAccess,
        referent: Vec<Path>,
        values: Vec<TerminalOriginalScalarValue>,
    ) -> Result<TerminalOriginalStorageRequest, TerminalInterpretError> {
        let original_place = StructuralRuntimePlace::from(original);
        let root = self
            .original_storage_roots
            .get(&original_place)
            .map(|allocation| allocation.root);
        if self.component_borrowed_addresses.contains_key(
            &crate::storage::storage_addresses::ScalarStorageAddressKey::Scalar(original_place),
        ) {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "component scalar loan requires original allocation geometry for storage export",
            ));
        }
        Ok(TerminalOriginalStorageRequest {
            root: root.unwrap_or(TerminalOriginalStorageRoot {
                artifact: self.program.identity.semantic(),
                namespace: self.local_structural_identities.exposure_namespace.ok_or(
                    TerminalInterpretError::UnsupportedSemanticVariant(
                        "original storage occurrence namespaces exhausted",
                    ),
                )?,
                allocation: original.opaque_identity,
            }),
            structural_type: original.structural_type,
            argument_index,
            referent,
            access,
            values,
            allocation_contents: Vec::new(),
            argument_path: Vec::new(),
            view_type: original.structural_type,
            references: Vec::new(),
            scalar_projection: None,
            byte_extent: None,
            byte_window: None,
        })
    }

    fn original_scalar(
        &self,
        original: &TerminalStructuralValue,
        storage: &PrimitiveStorage,
    ) -> Result<TerminalOriginalScalarValue, TerminalInterpretError> {
        if storage
            .encoding
            .is_some_and(|encoding| encoding.view != encoding.source)
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "original scalar storage requires its exact representation-view codec",
            ));
        }
        if let Some(cell) = self.array_cell(storage)? {
            let (home, index) = match cell {
                ArrayCell::Frame { home, index } => (home, index),
                ArrayCell::Structural { array, index } => {
                    let (expected_type, value, backing) = if let Some(payload) =
                        self.structural_byte_storage.get(&array)
                    {
                        let (value, backing) = payload.capture_scalar(index)?;
                        (payload.structural_type, value, backing)
                    } else {
                        let (structural_type, length) = self
                            .array_initialization
                            .zero_byte_array(&self.structural_types(), &array)?
                            .ok_or_else(malformed)?;
                        if index >= length {
                            return Err(malformed());
                        }
                        let value =
                            crate::storage::primitive_storage::encoding::unsigned_byte_scalar(0)?;
                        (structural_type, value, None)
                    };
                    let (selected, mut path) = self.actual_storage_projection(original, &array)?;
                    if selected != expected_type {
                        return Err(malformed());
                    }
                    if storage
                        .encoding
                        .is_some_and(|encoding| encoding.source != value.scalar_type())
                    {
                        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "original byte array scalar requires its exact whole-byte codec",
                        ));
                    }
                    path.push(Path::FixedIndex(
                        u64::try_from(index).map_err(|_| malformed())?,
                    ));
                    return Ok(TerminalOriginalScalarValue {
                        path,
                        value,
                        backing,
                    });
                }
            };
            let (depth, place, structural_type) = home.scalar_array_frame();
            let array = self.frame_array(depth, place).ok_or(malformed())?;
            if array.storage_identity != Some(original.opaque_identity)
                || structural_type != original.structural_type
                || !original.path.is_empty()
            {
                return Err(malformed());
            }
            let cell = array.cell(index).ok_or(malformed())?;
            if storage
                .encoding
                .is_some_and(|encoding| encoding.source != cell.scalar_type())
            {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "original packed scalar requires its exact whole-cell codec",
                ));
            }
            let path = self
                .structural_types()
                .scalar_array_leaf_path(
                    structural_type,
                    u64::try_from(index).map_err(|_| malformed())?,
                )
                .ok_or(malformed())?
                .into_iter()
                .map(|step| match step {
                    StructuralPathSegment::FixedIndex(index) => Ok(Path::FixedIndex(index)),
                    StructuralPathSegment::AllElements
                    | StructuralPathSegment::Case(_)
                    | StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedRange { .. }
                    | StructuralPathSegment::RuntimeIndex { .. }
                    | StructuralPathSegment::RepresentationView { .. }
                    | StructuralPathSegment::Referent => Err(malformed()),
                })
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(TerminalOriginalScalarValue {
                path,
                value: cell.read()?,
                backing: match cell {
                    ScalarCell::Resident { backing, .. } => Some(backing.clone()),
                    _ => None,
                },
            });
        }
        let parent = endpoint_parent(&storage.endpoint)?;
        let (selected, mut path) = self.actual_storage_projection(original, parent)?;
        let cell = match &storage.endpoint {
            PrimitiveStorageEndpoint::Scalar(home) => self.primitive_cell(home)?,
            PrimitiveStorageEndpoint::ScalarField(field) => {
                if field.namespace == StructuralFieldNamespace::CasePayload {
                    let active = self.require_case(parent)?;
                    if active.structural_type != selected {
                        return Err(malformed());
                    }
                    path.push(Path::Case(active.case));
                }
                path.push(Path::Field(field.field));
                self.scalar_field_cell(field)?
            }
            PrimitiveStorageEndpoint::CaseTagByte { .. }
            | PrimitiveStorageEndpoint::RepresentationByte(_)
            | PrimitiveStorageEndpoint::Projection { .. }
            | PrimitiveStorageEndpoint::ArrayElement { .. }
            | PrimitiveStorageEndpoint::OwnedArrayElement { .. }
            | PrimitiveStorageEndpoint::ViewByte { .. } => return Err(malformed()),
        }
        .ok_or(malformed())?;
        Ok(TerminalOriginalScalarValue {
            path,
            value: cell.read()?,
            backing: match cell {
                ScalarCell::Resident { backing, .. } => Some(backing.clone()),
                _ => None,
            },
        })
    }
}

fn capture_graph(
    execution: &mut TerminalExecution<'_>,
    source: semantic_vocabulary::PlaceId,
    source_path: &[StructuralPathSegment],
    referent: &TerminalStructuralValue,
    aggregate: Option<&crate::storage::reference::AggregateBacking>,
    captured_scalars: Option<&[crate::storage::structural_storage::contents::PinnedScalar]>,
    identity_cursor: &mut Option<u64>,
    argument_index: usize,
    access: StructuralAccess,
    normal_qualifications: &[crate::boundary::effects::normal_qualifications::CapturedNormalQualification],
    argument_path: Vec<Path>,
    active: &mut Vec<semantic_vocabulary::StructuralTypeId>,
    captures: &mut Vec<CapturedOriginal>,
) -> Result<TerminalOriginalStorageLoan, TerminalInterpretError> {
    use crate::storage::structural_storage::contents::{self, StorageLeafKind};
    use terminal_psi::{StructuralPathSegment, StructuralTypeShape};
    // Guard against cyclic reference declarations so recursive graph export
    // always terminates with an explicit error instead of overflowing the stack.
    if active.contains(&referent.structural_type) {
        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
            "native original reference graph must have a finite acyclic declaration",
        ));
    }
    active.push(referent.structural_type);
    let backing = aggregate.map_or(referent, |backing| &backing.value);
    let leaves = contents::describe(execution, referent, access, None)?.leaves;
    let observed_scalars;
    let scalars = match captured_scalars {
        Some(scalars) => scalars,
        None => {
            observed_scalars = contents::capture(
                execution,
                source,
                referent,
                None,
                aggregate,
                access,
                &leaves,
                normal_qualifications,
                None,
            )?
            .1;
            &observed_scalars
        }
    };
    let original = match scalars.first() {
        Some(scalar) => execution.original_scalar_owner(&scalar.storage, identity_cursor)?,
        None => execution.original_storage_owner(backing)?,
    };
    if access == StructuralAccess::MutableBorrow
        && !execution.normal_qualifications_cover(
            &original,
            &original.qualifications,
            &original.projected_qualifications,
            normal_qualifications,
        )?
    {
        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
            "mutable original storage lacks its owner qualification preservation",
        ));
    }
    let path = if leaves
        .iter()
        .any(|leaf| matches!(leaf.kind, StorageLeafKind::Opaque { .. }))
    {
        let (selected, path) = execution
            .actual_storage_projection(&original, &StructuralRuntimePlace::from(backing))?;
        if selected != backing.structural_type {
            return Err(malformed());
        }
        path
    } else {
        Vec::new()
    };
    let values = scalars
        .iter()
        .map(|scalar| execution.original_scalar(&original, &scalar.storage))
        .collect::<Result<Vec<_>, _>>()?;
    let mut request =
        execution.original_storage_request(&original, argument_index, access, path, values)?;
    request.argument_path = argument_path;
    request.view_type = referent.structural_type;
    {
        request.scalar_projection = Some(
            scalars
                .iter()
                .zip(&request.values)
                .map(|(scalar, original)| (scalar.path.clone(), original.path.clone()))
                .collect(),
        );
    }
    for leaf in &leaves {
        let StorageLeafKind::Opaque { declaration, .. } = leaf.kind else {
            continue;
        };
        let shape = &execution.structural_declaration(declaration)?.shape;
        let StructuralTypeShape::Reference {
            referent: child_type,
            access: child_access,
        } = *shape
        else {
            continue;
        };
        let child_access = if access == StructuralAccess::SharedBorrow {
            StructuralAccess::SharedBorrow
        } else {
            child_access
        };
        if !matches!(
            child_access,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        ) {
            return Err(malformed());
        }
        let relative = terminal_semantics::canonical_structural_storage_path(
            execution.structural_types(),
            referent.structural_type,
            &leaf.path,
        )
        .ok_or(malformed())?;
        let mut full = Vec::with_capacity(source_path.len() + relative.len() + 1);
        full.extend_from_slice(source_path);
        full.extend_from_slice(&relative);
        full.push(StructuralPathSegment::Referent);
        let child = execution.resolve_live_projection(source, &full, child_access)?;
        if child.structural_type != child_type {
            return Err(malformed());
        }
        let mut child_path = Vec::with_capacity(request.argument_path.len() + leaf.path.len() + 1);
        child_path.extend_from_slice(&request.argument_path);
        child_path.extend_from_slice(&leaf.path);
        child_path.push(Path::Referent);
        let target = capture_graph(
            execution,
            source,
            &full,
            &child,
            None,
            None,
            identity_cursor,
            argument_index,
            child_access,
            normal_qualifications,
            child_path,
            active,
            captures,
        )?;
        let mut slot = Vec::with_capacity(request.referent.len() + leaf.path.len());
        slot.extend_from_slice(&request.referent);
        slot.extend_from_slice(&leaf.path);
        request.references.push(TerminalOriginalReferenceValue {
            path: slot,
            target,
            referent_type: child_type,
            access: child_access,
        });
    }
    active.pop();
    let loan = request.loan();
    captures.push(CapturedOriginal {
        owner: Some(StructuralRuntimePlace::from(&original)),
        request,
        endpoints: scalars
            .iter()
            .map(|scalar| scalar.storage.endpoint.clone())
            .collect(),
    });
    Ok(loan)
}

fn stage_original_storage_root(
    committed: &crate::storage::runtime_rows::RuntimeRows<
        StructuralRuntimePlace,
        OriginalStorageAllocation,
    >,
    staged: &mut crate::storage::runtime_rows::RuntimeRows<
        StructuralRuntimePlace,
        OriginalStorageAllocation,
    >,
    owner: StructuralRuntimePlace,
    allocation: OriginalStorageAllocation,
) -> Result<(), TerminalInterpretError> {
    if committed
        .get(&owner)
        .or_else(|| staged.get(&owner))
        .is_some_and(|previous| *previous != allocation)
    {
        return Err(malformed());
    }
    staged.insert(owner, allocation)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::effects::original_storage::TerminalOriginalStorageRoot;
    use crate::storage::runtime_rows::RuntimeRows;
    use semantic_vocabulary::StructuralTypeId;
    use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

    #[test]
    fn original_storage_root_staging_rejects_intra_call_and_committed_conflicts() {
        let artifact = TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([1; 32]),
        };
        let owner = StructuralRuntimePlace {
            opaque_identity: 11,
            path: Vec::new(),
        };
        let first = OriginalStorageAllocation {
            root: TerminalOriginalStorageRoot {
                artifact,
                namespace: 1,
                allocation: 11,
            },
            structural_type: StructuralTypeId::new(1).expect("non-zero type id"),
        };
        let conflicting = OriginalStorageAllocation {
            root: TerminalOriginalStorageRoot {
                artifact,
                namespace: 2,
                allocation: 11,
            },
            structural_type: StructuralTypeId::new(1).expect("non-zero type id"),
        };
        let mut committed = RuntimeRows::new(None);
        let mut staged = RuntimeRows::new(None);

        assert!(stage_original_storage_root(&committed, &mut staged, owner.clone(), first).is_ok());
        assert!(stage_original_storage_root(&committed, &mut staged, owner.clone(), first).is_ok());
        assert!(matches!(
            stage_original_storage_root(&committed, &mut staged, owner.clone(), conflicting),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert_eq!(staged.get(&owner), Some(&first));

        committed.insert(owner.clone(), first).expect("commit root");
        let mut next_staged = RuntimeRows::new(None);
        assert!(matches!(
            stage_original_storage_root(&committed, &mut next_staged, owner.clone(), conflicting),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert!(next_staged.get(&owner).is_none());
    }
}
