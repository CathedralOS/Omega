//! Confined in-host Windows filesystem adapter (`WindowsFilesystemImport`).
//!
//! When a Windows host runs a Windows-targeted program under
//! `TerminalFilesystemDelegation::Mapped`, this adapter executes admitted
//! `kernel32.dll` and `ntdll.dll` filesystem operations directly against the
//! instance's confined `WindowsFilesystem` (`DirectoryMappings`), enforcing
//! read-only mounts, symlink/escape confinement, and private handle tables
//! without starting a native worker or touching the raw host namespace.

#[cfg(windows)]
use std::collections::HashMap;
#[cfg(windows)]
use std::rc::Rc;

#[cfg(windows)]
use runtime_abi::NativeBorrowedStorageLayout;
#[cfg(windows)]
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Path, IntegerSign, IntegerType, IntegerValue, IntegerWidth,
    ScalarType, StructuralFieldId, StructuralTypeId,
};
#[cfg(windows)]
use target::TargetProfile;
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter,
    TerminalImportSignature, TerminalProgram, TerminalScalarValue,
};
#[cfg(windows)]
use terminal_interpreter::{
    TerminalInvocationScalar, TerminalOriginalScalarBackings, TerminalOriginalStorageRequest,
    TerminalScalarBacking,
};
use terminal_psi::BoundaryMachineDeclaration;
#[cfg(windows)]
use terminal_psi::{StructuralAccess, StructuralFieldType, StructuralTypeShape};

#[cfg(windows)]
use super::super::super::borrowed_storage::{CapturedStorage, StorageTransfer};
use super::super::{FilesystemContext, TerminalRuntimeError};
#[cfg(windows)]
use super::super::{Formal, rejection};
#[cfg(windows)]
use super::{Effect, contracts};

#[cfg(windows)]
fn matching_windows_host(binding: &NormalizedForeignCallBinding) -> bool {
    binding.foreign_import_locator().is_some_and(|locator| {
        Some(locator.target()) == TargetProfile::host_if_supported()
            && matches!(
                locator.target(),
                TargetProfile::WindowsX64 | TargetProfile::WindowsArm64
            )
    })
}

#[cfg(windows)]
fn buffer_argument_index(buffer: &TerminalBoundaryStorageBuffer) -> usize {
    match buffer {
        TerminalBoundaryStorageBuffer::Scalar(buffer) => buffer.argument_index(),
        TerminalBoundaryStorageBuffer::Structural(buffer) => buffer.argument_index(),
        TerminalBoundaryStorageBuffer::ByteView(buffer) => buffer.argument_index(),
    }
}

#[cfg(windows)]
fn find_storage_slot(
    buffers: &[TerminalBoundaryStorageBuffer],
    argument: usize,
) -> Result<usize, TerminalEffectRejection> {
    let mut matching = buffers
        .iter()
        .enumerate()
        .filter(|(_, buffer)| buffer_argument_index(buffer) == argument);
    let (slot, _) = matching
        .next()
        .ok_or_else(|| rejection("Windows filesystem argument lost its captured storage"))?;
    if matching.next().is_some() {
        return Err(rejection(
            "Windows filesystem argument has repeated storage captures",
        ));
    }
    Ok(slot)
}

#[cfg(windows)]
fn capture_wide_path(
    buffers: &[TerminalBoundaryStorageBuffer],
    argument: usize,
    layout: &NativeBorrowedStorageLayout,
) -> Result<Vec<u16>, TerminalEffectRejection> {
    let slot = find_storage_slot(buffers, argument)?;
    let byte_size = usize::try_from(layout.byte_size)
        .map_err(|_| rejection("Windows path layout exceeds host memory extent"))?;
    let captured = CapturedStorage::capture(
        argument,
        &buffers[slot..=slot],
        StructuralAccess::SharedBorrow,
        Some(layout),
        byte_size,
        StorageTransfer::Observe,
    )?;
    let (chunks, remainder) = captured.bytes.as_chunks::<2>();
    if !remainder.is_empty() {
        return Err(rejection(
            "Windows path buffer is not a whole number of UTF-16 units",
        ));
    }
    let units: Vec<u16> = chunks
        .iter()
        .map(|&pair| u16::from_le_bytes(pair))
        .collect();
    if !units.contains(&0) {
        return Err(rejection(
            "Windows path has no WCHAR terminator inside its complete captured array",
        ));
    }
    Ok(units)
}

#[cfg(windows)]
fn scalar_i64(value: &TerminalScalarValue) -> Result<i64, TerminalEffectRejection> {
    match *value {
        TerminalScalarValue::Integer {
            value: IntegerValue::Signed(value),
            ..
        } => i64::try_from(value)
            .map_err(|_| rejection("Windows signed operand exceeds i64 carrier")),
        _ => Err(rejection("Windows operand lost its signed scalar carrier")),
    }
}

#[cfg(windows)]
fn scalar_i32(value: &TerminalScalarValue) -> Result<i32, TerminalEffectRejection> {
    i32::try_from(scalar_i64(value)?)
        .map_err(|_| rejection("Windows signed operand exceeds i32 carrier"))
}

#[cfg(windows)]
fn scalar_u64(value: &TerminalScalarValue) -> Result<u64, TerminalEffectRejection> {
    match *value {
        TerminalScalarValue::Integer {
            value: IntegerValue::Unsigned(value),
            ..
        } => u64::try_from(value)
            .map_err(|_| rejection("Windows unsigned operand exceeds u64 carrier")),
        _ => Err(rejection(
            "Windows operand lost its unsigned scalar carrier",
        )),
    }
}

#[cfg(windows)]
fn scalar_u32(value: &TerminalScalarValue) -> Result<u32, TerminalEffectRejection> {
    u32::try_from(scalar_u64(value)?)
        .map_err(|_| rejection("Windows unsigned operand exceeds u32 carrier"))
}

#[cfg(windows)]
fn scalar_u16(value: &TerminalScalarValue) -> Result<u16, TerminalEffectRejection> {
    u16::try_from(scalar_u64(value)?)
        .map_err(|_| rejection("Windows unsigned operand exceeds u16 carrier"))
}

#[cfg(windows)]
fn scalar_u8(value: &TerminalScalarValue) -> Result<u8, TerminalEffectRejection> {
    u8::try_from(scalar_u64(value)?)
        .map_err(|_| rejection("Windows unsigned operand exceeds u8 carrier"))
}

#[cfg(windows)]
struct PendingOpenRelative {
    root_guest: i64,
    child_utf16: Vec<u16>,
    output_handle: Rc<dyn TerminalScalarBacking>,
    output_handle_type: IntegerType,
    iosb_status: Rc<dyn TerminalScalarBacking>,
    iosb_status_type: IntegerType,
    iosb_info: Rc<dyn TerminalScalarBacking>,
    iosb_info_type: IntegerType,
}

#[cfg(windows)]
fn find_unique_request(
    requests: &[TerminalOriginalStorageRequest],
    predicate: impl Fn(&TerminalOriginalStorageRequest) -> bool,
) -> Result<(usize, &TerminalOriginalStorageRequest), TerminalEffectRejection> {
    let mut matching = requests
        .iter()
        .enumerate()
        .filter(|(_, request)| predicate(request));
    let found = matching
        .next()
        .ok_or_else(|| rejection("Windows NtOpenFile lost its original storage request"))?;
    if matching.next().is_some() {
        return Err(rejection(
            "Windows NtOpenFile has duplicate original storage requests",
        ));
    }
    Ok(found)
}

#[cfg(windows)]
fn scalar_at_view_path(
    request: &TerminalOriginalStorageRequest,
    view_path: &[Path],
) -> Result<(usize, TerminalScalarValue), TerminalEffectRejection> {
    let invalid = || rejection("Windows NtOpenFile differs from its object-attributes contract");
    let target = request.loan().scalar_path(view_path).ok_or_else(invalid)?;
    request
        .values()
        .iter()
        .enumerate()
        .find(|(_, value)| value.path() == target.as_slice())
        .map(|(index, value)| (index, value.value()))
        .ok_or_else(invalid)
}

#[cfg(windows)]
#[derive(Clone, Copy)]
struct OpenRelativeFields {
    attrs_length: StructuralFieldId,
    attrs_root: StructuralFieldId,
    attrs_name: StructuralFieldId,
    attrs_flags: StructuralFieldId,
    attrs_security: StructuralFieldId,
    attrs_qos: StructuralFieldId,
    unicode_length: StructuralFieldId,
    unicode_capacity: StructuralFieldId,
    unicode_buffer: StructuralFieldId,
    iosb_status: StructuralFieldId,
    iosb_info: StructuralFieldId,
}

#[cfg(windows)]
impl OpenRelativeFields {
    fn resolve(
        program: &TerminalProgram,
        attrs_type: StructuralTypeId,
        iosb_type: StructuralTypeId,
    ) -> Result<Self, TerminalRuntimeError> {
        let invalid = || {
            TerminalRuntimeError::missing(
                "runtime-filesystem",
                "Windows NtOpenFile lost its admitted record field identifiers",
            )
        };
        let record_fields = |id: StructuralTypeId| -> Result<
            Vec<(StructuralFieldId, &StructuralFieldType)>,
            TerminalRuntimeError,
        > {
            let decl = program.structural_type(id).ok_or_else(invalid)?;
            let StructuralTypeShape::Record { fields, .. } = &decl.shape else {
                return Err(invalid());
            };
            Ok(fields
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .map(|field| (field.id, &field.field_type))
                .collect())
        };
        let attrs = record_fields(attrs_type)?;
        if attrs.len() != 8 {
            return Err(invalid());
        }
        let StructuralFieldType::Structural(name_ref_type) = attrs[3].1 else {
            return Err(invalid());
        };
        let StructuralTypeShape::Reference {
            referent: unicode_type,
            ..
        } = program
            .structural_type(*name_ref_type)
            .ok_or_else(invalid)?
            .shape
        else {
            return Err(invalid());
        };
        let unicode = record_fields(unicode_type)?;
        if unicode.len() != 4 {
            return Err(invalid());
        }
        let iosb = record_fields(iosb_type)?;
        if iosb.len() != 2 {
            return Err(invalid());
        }
        Ok(Self {
            attrs_length: attrs[0].0,
            attrs_root: attrs[2].0,
            attrs_name: attrs[3].0,
            attrs_flags: attrs[4].0,
            attrs_security: attrs[6].0,
            attrs_qos: attrs[7].0,
            unicode_length: unicode[0].0,
            unicode_capacity: unicode[1].0,
            unicode_buffer: unicode[3].0,
            iosb_status: iosb[0].0,
            iosb_info: iosb[1].0,
        })
    }
}

#[cfg(windows)]
fn integer_carrier(
    value: &TerminalScalarValue,
    sign: IntegerSign,
    bits: u16,
) -> Result<IntegerType, TerminalEffectRejection> {
    match *value {
        TerminalScalarValue::Integer { scalar_type, .. }
            if scalar_type.sign() == sign
                && scalar_type.width() == Some(IntegerWidth::Bits(bits)) =>
        {
            Ok(scalar_type)
        }
        _ => Err(rejection(
            "Windows NtOpenFile output slot lost its integer carrier",
        )),
    }
}

#[cfg(windows)]
fn validate_open_relative_attributes(
    length: u32,
    root_guest: i64,
    attributes: u32,
    security: u64,
    qos: u64,
) -> Result<(), TerminalEffectRejection> {
    if length != 48
        || root_guest == 0
        || root_guest == -1
        || attributes != 4096
        || security != 0
        || qos != 0
    {
        return Err(rejection(
            "Windows NtOpenFile differs from its object-attributes contract",
        ));
    }
    Ok(())
}

#[cfg(windows)]
fn validate_open_relative_unicode(
    name_bytes: u16,
    name_capacity: u16,
) -> Result<usize, TerminalEffectRejection> {
    if name_bytes == 0
        || name_bytes > 8190
        || !name_bytes.is_multiple_of(2)
        || name_capacity != 8192
    {
        return Err(rejection(
            "Windows NtOpenFile differs from its object-attributes contract",
        ));
    }
    Ok(usize::from(name_bytes / 2))
}

#[cfg(windows)]
fn directory_staged_bytes(class: u32, capacity: u32) -> usize {
    // `FileNamesInformation` (class 12) has fields covering 8 + 4 + 4096 * 2 = 8204 bytes
    // followed by 4 bytes of trailing alignment padding inside its 8208-byte native buffer.
    if class == 12 { 8204 } else { capacity as usize }
}

#[cfg(windows)]
fn validate_open_relative_operands(
    access: u32,
    sharing: u32,
    options: u32,
) -> Result<(), TerminalEffectRejection> {
    if (access != 1_114_240 && access != 1_114_241) || sharing != 7 || options != 2_113_568 {
        return Err(rejection(
            "Windows NtOpenFile differs from its exact relative-open contract",
        ));
    }
    Ok(())
}

#[cfg(windows)]
fn prepare_open_relative(
    fields: OpenRelativeFields,
    requests: &[TerminalOriginalStorageRequest],
) -> Result<(TerminalOriginalScalarBackings, PendingOpenRelative), TerminalEffectRejection> {
    let invalid = || rejection("Windows NtOpenFile differs from its object-attributes contract");
    if requests.len() != 5 {
        return Err(invalid());
    }
    let mut backings = Vec::with_capacity(requests.len());
    for request in requests {
        let mut row = Vec::with_capacity(request.values().len());
        for value in request.values() {
            let backing = match value.backing() {
                Some(existing) => Rc::clone(existing),
                None => Rc::new(TerminalInvocationScalar::new(value.value())?),
            };
            row.push(backing);
        }
        backings.push(row);
    }

    let (handle_req_idx, handle_req) = find_unique_request(requests, |request| {
        request.argument_index() == 0 && request.argument_path().is_empty()
    })?;
    if handle_req.access() != StructuralAccess::MutableBorrow || handle_req.values().len() != 1 {
        return Err(invalid());
    }
    let output_handle_type =
        integer_carrier(&handle_req.values()[0].value(), IntegerSign::Signed, 64)?;
    let output_handle = Rc::clone(&backings[handle_req_idx][0]);

    let (_, attrs_req) = find_unique_request(requests, |request| {
        request.argument_index() == 1 && request.argument_path().is_empty()
    })?;
    if attrs_req.access() != StructuralAccess::SharedBorrow {
        return Err(invalid());
    }
    let (_, attr_len) = scalar_at_view_path(attrs_req, &[Path::Field(fields.attrs_length)])?;
    let (_, root_val) = scalar_at_view_path(attrs_req, &[Path::Field(fields.attrs_root)])?;
    let (_, attr_flags) = scalar_at_view_path(attrs_req, &[Path::Field(fields.attrs_flags)])?;
    let (_, security_val) = scalar_at_view_path(attrs_req, &[Path::Field(fields.attrs_security)])?;
    let (_, qos_val) = scalar_at_view_path(attrs_req, &[Path::Field(fields.attrs_qos)])?;
    let root_guest = scalar_i64(&root_val)?;
    validate_open_relative_attributes(
        scalar_u32(&attr_len)?,
        root_guest,
        scalar_u32(&attr_flags)?,
        scalar_u64(&security_val)?,
        scalar_u64(&qos_val)?,
    )?;
    let [unicode_ref] = attrs_req.references() else {
        return Err(invalid());
    };
    if unicode_ref.path() != [Path::Field(fields.attrs_name)] {
        return Err(invalid());
    }
    let unicode_arg_path = [Path::Field(fields.attrs_name), Path::Referent];
    let (_, unicode_req) = find_unique_request(requests, |request| {
        request.argument_index() == 1
            && request.argument_path() == unicode_arg_path
            && request.root() == unicode_ref.target().root()
            && request.referent() == unicode_ref.target().referent()
    })?;
    if unicode_req.access() != StructuralAccess::SharedBorrow {
        return Err(invalid());
    }
    let (_, name_len_val) =
        scalar_at_view_path(unicode_req, &[Path::Field(fields.unicode_length)])?;
    let (_, name_cap_val) =
        scalar_at_view_path(unicode_req, &[Path::Field(fields.unicode_capacity)])?;
    let unit_count =
        validate_open_relative_unicode(scalar_u16(&name_len_val)?, scalar_u16(&name_cap_val)?)?;
    let [buffer_ref] = unicode_req.references() else {
        return Err(invalid());
    };
    if buffer_ref.path() != [Path::Field(fields.unicode_buffer)] {
        return Err(invalid());
    }
    let buffer_arg_path = [
        Path::Field(fields.attrs_name),
        Path::Referent,
        Path::Field(fields.unicode_buffer),
        Path::Referent,
    ];
    let (_, buffer_req) = find_unique_request(requests, |request| {
        request.argument_index() == 1
            && request.argument_path() == buffer_arg_path
            && request.root() == buffer_ref.target().root()
            && request.referent() == buffer_ref.target().referent()
    })?;
    if buffer_req.access() != StructuralAccess::SharedBorrow
        || !buffer_req.references().is_empty()
        || buffer_req.values().len() != 4096
    {
        return Err(invalid());
    }
    let by_path: HashMap<&[Path], TerminalScalarValue> = buffer_req
        .values()
        .iter()
        .map(|entry| (entry.path(), entry.value()))
        .collect();
    let mut child_utf16 = Vec::with_capacity(unit_count);
    let buffer_loan = buffer_req.loan();
    for index in 0..unit_count {
        let target = buffer_loan
            .scalar_path(&[Path::FixedIndex(index as u64)])
            .ok_or_else(invalid)?;
        let value = by_path.get(target.as_slice()).ok_or_else(invalid)?;
        child_utf16.push(scalar_u16(value)?);
    }

    let (iosb_req_idx, iosb_req) = find_unique_request(requests, |request| {
        request.argument_index() == 2 && request.argument_path().is_empty()
    })?;
    if iosb_req.access() != StructuralAccess::MutableBorrow || iosb_req.values().len() != 2 {
        return Err(invalid());
    }
    let (iosb_status_idx, iosb_status_val) =
        scalar_at_view_path(iosb_req, &[Path::Field(fields.iosb_status)])?;
    let (iosb_info_idx, iosb_info_val) =
        scalar_at_view_path(iosb_req, &[Path::Field(fields.iosb_info)])?;
    let iosb_status_type = integer_carrier(&iosb_status_val, IntegerSign::Signed, 64)?;
    let iosb_info_type = integer_carrier(&iosb_info_val, IntegerSign::Unsigned, 64)?;
    let iosb_status = Rc::clone(&backings[iosb_req_idx][iosb_status_idx]);
    let iosb_info = Rc::clone(&backings[iosb_req_idx][iosb_info_idx]);

    Ok((
        backings,
        PendingOpenRelative {
            root_guest,
            child_utf16,
            output_handle,
            output_handle_type,
            iosb_status,
            iosb_status_type,
            iosb_info,
            iosb_info_type,
        },
    ))
}

pub(in super::super::super) struct WindowsFilesystemImport {
    signature: TerminalImportSignature,
    #[cfg(windows)]
    boundary: semantic_vocabulary::BoundaryMachineId,
    #[cfg(windows)]
    symbol: &'static [u8],
    #[cfg(windows)]
    effect: Effect,
    #[cfg(windows)]
    layouts: Vec<Option<NativeBorrowedStorageLayout>>,
    #[cfg(windows)]
    aggregate_arguments: Vec<usize>,
    #[cfg(windows)]
    open_relative_fields: Option<OpenRelativeFields>,
    #[cfg(windows)]
    pending_open_relative: Option<PendingOpenRelative>,
    context: FilesystemContext,
}

impl WindowsFilesystemImport {
    pub(in super::super::super) fn admit(
        context: &FilesystemContext,
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        layouts: &[runtime_abi::NativeBorrowedStorageLayout],
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        #[cfg(not(windows))]
        {
            let _ = (context, program, declaration, binding, layouts);
            Ok(None)
        }
        #[cfg(windows)]
        {
            if !context.mapped || !matching_windows_host(binding) {
                return Ok(None);
            }
            let Some(contract) = contracts::select(program, declaration, binding, layouts, true)?
            else {
                return Ok(None);
            };
            if matches!(contract.effect, Effect::Pipe) {
                return Err(TerminalRuntimeError::missing(
                    "runtime-filesystem",
                    "Windows CreatePipe cannot be honored under confined directory mappings",
                ));
            }
            context
                .admit_services(program, declaration)
                .map_err(|reason| TerminalRuntimeError::missing("runtime-filesystem", reason))?;

            let signature = TerminalImportSignature::from(declaration);
            let mut structural_layouts = Vec::with_capacity(signature.structural_parameters.len());
            let mut aggregate_arguments = Vec::new();
            let mut structural_index = 0usize;
            for formal in contract.parameters {
                match formal {
                    Formal::Signed(_) | Formal::Unsigned(_) => {}
                    Formal::ByteView(_) => {
                        structural_layouts.push(None);
                        structural_index += 1;
                    }
                    Formal::IntegerReference(_, _, _) => {
                        structural_layouts.push(None);
                        structural_index += 1;
                    }
                    Formal::UnsignedArray(_, _, _)
                    | Formal::UnsignedWindow { .. }
                    | Formal::IntegerRecord { .. }
                    | Formal::SignedRecordArray { .. } => {
                        let param = &signature.structural_parameters[structural_index];
                        let layout = layouts
                            .iter()
                            .find(|layout| layout.structural_type == param.structural_type)
                            .ok_or_else(|| {
                                TerminalRuntimeError::missing(
                                    "runtime-filesystem",
                                    "Windows filesystem buffer lost its exact produced storage layout",
                                )
                            })?
                            .clone();
                        structural_layouts.push(Some(layout));
                        aggregate_arguments.push(structural_index);
                        structural_index += 1;
                    }
                }
            }
            let open_relative_fields = if matches!(contract.effect, Effect::OpenRelative) {
                if signature.structural_parameters.len() != 3 {
                    return Err(TerminalRuntimeError::missing(
                        "runtime-filesystem",
                        "Windows NtOpenFile lost its admitted structural parameters",
                    ));
                }
                Some(OpenRelativeFields::resolve(
                    program,
                    signature.structural_parameters[1].structural_type,
                    signature.structural_parameters[2].structural_type,
                )?)
            } else {
                None
            };
            Ok(Some(Self {
                signature,
                boundary: declaration.id,
                symbol: contract.symbol,
                effect: contract.effect,
                layouts: structural_layouts,
                aggregate_arguments,
                open_relative_fields,
                pending_open_relative: None,
                context: context.clone(),
            }))
        }
    }

    #[cfg(windows)]
    fn signed_result(&self, value: i64) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let Some(ScalarType::Integer(carrier)) = self.signature.result.scalar() else {
            return Err(rejection(
                "Windows filesystem result lost its signed scalar carrier",
            ));
        };
        let wrapped = IntegerValue::Signed(i128::from(value));
        if carrier.sign() != IntegerSign::Signed || !carrier.admits(wrapped) {
            return Err(rejection(
                "Windows filesystem signed result exceeds its declared carrier",
            ));
        }
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: carrier,
            value: wrapped,
        }))
    }

    #[cfg(windows)]
    fn unsigned_result(&self, value: u64) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let Some(ScalarType::Integer(carrier)) = self.signature.result.scalar() else {
            return Err(rejection(
                "Windows filesystem result lost its unsigned scalar carrier",
            ));
        };
        let wrapped = IntegerValue::Unsigned(u128::from(value));
        if carrier.sign() != IntegerSign::Unsigned || !carrier.admits(wrapped) {
            return Err(rejection(
                "Windows filesystem unsigned result exceeds its declared carrier",
            ));
        }
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: carrier,
            value: wrapped,
        }))
    }
}

impl TerminalImportAdapter for WindowsFilesystemImport {
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }

    fn serves_contained_execution(&self) -> bool {
        self.context.confined()
    }
}

impl TerminalEffectHandler for WindowsFilesystemImport {
    handle_effect_requires_dispatch!(
        "Windows filesystem entry requires authenticated buffer dispatch"
    );

    fn storage_requirements(
        &self,
        _: semantic_vocabulary::BoundaryMachineId,
        _: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        #[cfg(windows)]
        {
            terminal_interpreter::TerminalCallStorageRequirements {
                original: matches!(self.effect, Effect::OpenRelative),
                arguments: &self.aggregate_arguments,
            }
        }
        #[cfg(not(windows))]
        {
            terminal_interpreter::TerminalCallStorageRequirements {
                original: false,
                arguments: &[],
            }
        }
    }

    #[cfg(windows)]
    fn prepare_original_storage(
        &mut self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        requests: &[TerminalOriginalStorageRequest],
    ) -> Result<TerminalOriginalScalarBackings, TerminalEffectRejection> {
        let Some(fields) = self.open_relative_fields else {
            return Err(rejection(
                "Windows filesystem original storage differs from its admitted relative-open contract",
            ));
        };
        if boundary != self.boundary
            || !matches!(self.effect, Effect::OpenRelative)
            || self.pending_open_relative.is_some()
        {
            return Err(rejection(
                "Windows filesystem original storage differs from its admitted relative-open contract",
            ));
        }
        let (backings, pending) = prepare_open_relative(fields, requests)?;
        self.pending_open_relative = Some(pending);
        Ok(backings)
    }

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        bytes: &mut [TerminalBoundaryByteBuffer],
        buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        #[cfg(not(windows))]
        {
            let _ = (effect, bytes, buffers);
            Err(TerminalEffectRejection::new(
                "Windows confined filesystem adapter requires a Windows host",
            ))
        }
        #[cfg(windows)]
        {
            let invalid =
                || rejection("Windows filesystem invocation differs from its admitted signature");
            let call = super::super::super::call_operands(effect, invalid)?;
            if *call.boundary != self.boundary
                || *call.result != self.signature.result
                || call.arguments.len() != self.signature.scalar_parameters.len()
                || call.structural_arguments.len() != self.signature.structural_parameters.len()
                || call.byte_sequence_arguments.len() != call.structural_arguments.len()
                || call
                    .structural_arguments
                    .iter()
                    .zip(&self.signature.structural_parameters)
                    .any(|(actual, formal)| actual.structural_type != formal.structural_type)
            {
                return Err(invalid());
            }
            let fs_cell = self.context.windows_mapped.as_ref().ok_or_else(|| {
                rejection("Windows confined filesystem has no mapped directory state")
            })?;
            let mut fs = fs_cell.borrow_mut();

            let layout_at =
                |index: usize| -> Result<&NativeBorrowedStorageLayout, TerminalEffectRejection> {
                    self.layouts
                        .get(index)
                        .and_then(Option::as_ref)
                        .ok_or_else(invalid)
                };

            let stage_scalar = |buffers: &mut [TerminalBoundaryStorageBuffer],
                                argument: usize,
                                encoded: &[u8]|
             -> Result<(), TerminalEffectRejection> {
                let slot = find_storage_slot(buffers, argument)?;
                let mut storage = CapturedStorage::capture(
                    argument,
                    &buffers[slot..=slot],
                    StructuralAccess::MutableBorrow,
                    None,
                    encoded.len(),
                    StorageTransfer::ReplacePrefix,
                )?;
                storage.bytes[..encoded.len()].copy_from_slice(encoded);
                storage.stage(&mut buffers[slot..=slot], encoded.len())
            };

            let stage_record = |buffers: &mut [TerminalBoundaryStorageBuffer],
                                argument: usize,
                                layout: &NativeBorrowedStorageLayout,
                                encoded: &[u8]|
             -> Result<(), TerminalEffectRejection> {
                let slot = find_storage_slot(buffers, argument)?;
                let mut storage = CapturedStorage::capture(
                    argument,
                    &buffers[slot..=slot],
                    StructuralAccess::MutableBorrow,
                    Some(layout),
                    encoded.len(),
                    StorageTransfer::ReplacePrefix,
                )?;
                storage.bytes[..encoded.len()].copy_from_slice(encoded);
                storage.stage(&mut buffers[slot..=slot], encoded.len())
            };

            let observe_record = |buffers: &[TerminalBoundaryStorageBuffer],
                                  argument: usize,
                                  layout: &NativeBorrowedStorageLayout,
                                  extent: usize|
             -> Result<Vec<u8>, TerminalEffectRejection> {
                let slot = find_storage_slot(buffers, argument)?;
                let storage = CapturedStorage::capture(
                    argument,
                    &buffers[slot..=slot],
                    StructuralAccess::SharedBorrow,
                    Some(layout),
                    extent,
                    StorageTransfer::Observe,
                )?;
                Ok(storage.bytes[..extent].to_vec())
            };

            match self.symbol {
                b"GetLastError" => self.unsigned_result(u64::from(fs.last_error())),
                b"SetLastError" => {
                    let code = scalar_u32(&call.arguments[0])?;
                    fs.set_last_error(code);
                    Ok(TerminalEffectResult::Unit)
                }
                b"GetCurrentProcess" => self.signed_result(fs.current_process()),
                b"RtlNtStatusToDosError" => {
                    let status = scalar_i32(&call.arguments[0])?;
                    self.unsigned_result(u64::from(fs.nt_status_to_dos_error(status)))
                }
                b"CreateFileW" => {
                    let desired_access = scalar_u32(&call.arguments[0])?;
                    let share_mode = scalar_u32(&call.arguments[1])?;
                    let security = scalar_u64(&call.arguments[2])?;
                    let disposition = scalar_u32(&call.arguments[3])?;
                    let flags = scalar_u32(&call.arguments[4])?;
                    let template = scalar_u64(&call.arguments[5])?;
                    if security != 0 || template != 0 || flags & 0x4000_0000 != 0 {
                        return Err(rejection(
                            "Windows CreateFileW requires null security/template and synchronous flags",
                        ));
                    }
                    let path = capture_wide_path(buffers, 0, layout_at(0)?)?;
                    let handle =
                        fs.create_file(&path, desired_access, share_mode, disposition, flags);
                    self.signed_result(handle)
                }
                b"CloseHandle" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    self.signed_result(i64::from(fs.close_handle(handle)))
                }
                b"DuplicateHandle" => {
                    let src_proc = scalar_i64(&call.arguments[0])?;
                    let src_handle = scalar_i64(&call.arguments[1])?;
                    let dst_proc = scalar_i64(&call.arguments[2])?;
                    let access = scalar_u32(&call.arguments[3])?;
                    let inherit = scalar_i32(&call.arguments[4])?;
                    let options = scalar_u32(&call.arguments[5])?;
                    if src_proc != -1
                        || dst_proc != -1
                        || access != 0
                        || inherit != 0
                        || options != 2
                    {
                        return Err(rejection(
                            "Windows DuplicateHandle requires current-process same-access inputs",
                        ));
                    }
                    match fs
                        .duplicate_handle(src_proc, src_handle, dst_proc, access, inherit, options)
                    {
                        Some(dup) => {
                            stage_scalar(buffers, 0, &dup.to_le_bytes())?;
                            self.signed_result(1)
                        }
                        None => self.signed_result(0),
                    }
                }
                b"ReOpenFile" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let access = scalar_u32(&call.arguments[1])?;
                    let share = scalar_u32(&call.arguments[2])?;
                    let flags = scalar_u32(&call.arguments[3])?;
                    if (access != 1048577 && access != 1048578) || share != 7 || flags != 0 {
                        return Err(rejection(
                            "Windows ReOpenFile requires exact read/write ceiling and full sharing",
                        ));
                    }
                    self.signed_result(fs.reopen_file(handle, access, share, flags))
                }
                b"ReadFile" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let overlapped = scalar_u64(&call.arguments[1])?;
                    if overlapped != 0 {
                        return Err(rejection("Windows ReadFile requires null OVERLAPPED"));
                    }
                    let [byte_buffer] = bytes else {
                        return Err(invalid());
                    };
                    if byte_buffer.argument_index() != 0 {
                        return Err(invalid());
                    }
                    let (ok, transferred) = fs.read_file(handle, byte_buffer.bytes_mut());
                    stage_scalar(buffers, 1, &transferred.to_le_bytes())?;
                    self.signed_result(i64::from(ok))
                }
                b"WriteFile" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let overlapped = scalar_u64(&call.arguments[1])?;
                    if overlapped != 0 {
                        return Err(rejection("Windows WriteFile requires null OVERLAPPED"));
                    }
                    let input = call.byte_sequence_arguments[0]
                        .as_deref()
                        .ok_or_else(invalid)?;
                    let (ok, transferred) = fs.write_file(handle, input);
                    stage_scalar(buffers, 1, &transferred.to_le_bytes())?;
                    self.signed_result(i64::from(ok))
                }
                b"FlushFileBuffers" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    self.signed_result(i64::from(fs.flush_file_buffers(handle)))
                }
                b"SetFilePointerEx" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let distance = scalar_i64(&call.arguments[1])?;
                    let method = scalar_u32(&call.arguments[2])?;
                    if method > 2 {
                        return Err(rejection("Windows SetFilePointerEx invalid move method"));
                    }
                    let (ok, position) = fs.set_file_pointer_ex(handle, distance, method);
                    if ok != 0 {
                        stage_scalar(buffers, 0, &position.to_le_bytes())?;
                    }
                    self.signed_result(i64::from(ok))
                }
                b"GetFileType" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    self.unsigned_result(u64::from(fs.get_file_type(handle)))
                }
                b"GetFileTime" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let creation = scalar_u64(&call.arguments[1])?;
                    if creation != 0 {
                        return Err(rejection("Windows GetFileTime requires null creation_time"));
                    }
                    let (ok, access, write) = fs.get_file_time(handle);
                    if ok != 0 {
                        stage_scalar(buffers, 0, &access.to_le_bytes())?;
                        stage_scalar(buffers, 1, &write.to_le_bytes())?;
                    }
                    self.signed_result(i64::from(ok))
                }
                b"SetFileTime" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let creation = scalar_u64(&call.arguments[1])?;
                    if creation != 0 {
                        return Err(rejection("Windows SetFileTime requires null creation_time"));
                    }
                    let access_bytes = observe_record(buffers, 0, layout_at(0)?, 8)?;
                    let write_bytes = observe_record(buffers, 1, layout_at(1)?, 8)?;
                    let access = [
                        u32::from_le_bytes(access_bytes[0..4].try_into().unwrap()),
                        u32::from_le_bytes(access_bytes[4..8].try_into().unwrap()),
                    ];
                    let write = [
                        u32::from_le_bytes(write_bytes[0..4].try_into().unwrap()),
                        u32::from_le_bytes(write_bytes[4..8].try_into().unwrap()),
                    ];
                    self.signed_result(i64::from(fs.set_file_time(handle, access, write)))
                }
                b"GetFileInformationByHandleEx" => {
                    let Effect::Query {
                        class,
                        bytes: expected_bytes,
                    } = self.effect
                    else {
                        return Err(invalid());
                    };
                    let handle = scalar_i64(&call.arguments[0])?;
                    let req_class = scalar_u32(&call.arguments[1])?;
                    let req_bytes = scalar_u32(&call.arguments[2])?;
                    if req_class != class || req_bytes != expected_bytes {
                        return Err(rejection(
                            "Windows GetFileInformationByHandleEx differs from admitted class/size",
                        ));
                    }
                    let mut out = vec![0u8; expected_bytes as usize];
                    let ok = fs.get_file_information_by_handle_ex(handle, class, &mut out);
                    if ok != 0 {
                        stage_record(buffers, 0, layout_at(0)?, &out)?;
                    }
                    self.signed_result(i64::from(ok))
                }
                b"SetFileInformationByHandle" => {
                    let (class, expected_bytes) = match self.effect {
                        Effect::Disposition => (4u32, 1u32),
                        Effect::SetInformation { class, bytes } => (class, bytes),
                        _ => return Err(invalid()),
                    };
                    let handle = scalar_i64(&call.arguments[0])?;
                    let req_class = scalar_u32(&call.arguments[1])?;
                    let req_bytes = scalar_u32(&call.arguments[2])?;
                    if req_class != class || req_bytes != expected_bytes {
                        return Err(rejection(
                            "Windows SetFileInformationByHandle differs from admitted class/size",
                        ));
                    }
                    let input = observe_record(buffers, 0, layout_at(0)?, expected_bytes as usize)?;
                    if matches!(self.effect, Effect::Disposition) && input != [1] {
                        return Err(rejection("Windows disposition request requires delete=1"));
                    }
                    self.signed_result(i64::from(
                        fs.set_file_information_by_handle(handle, class, &input),
                    ))
                }
                b"NtQueryInformationFile" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let length = scalar_u32(&call.arguments[1])?;
                    let class = scalar_u32(&call.arguments[2])?;
                    if length != 4 || class != 16 {
                        return Err(rejection(
                            "Windows NtQueryInformationFile requires FileModeInformation (class 16, 4 bytes)",
                        ));
                    }
                    let (status, iosb_status, iosb_info, mode) =
                        fs.nt_query_information_file_mode(handle);
                    let mut iosb = [0u8; 16];
                    iosb[0..8].copy_from_slice(&iosb_status.to_le_bytes());
                    iosb[8..16].copy_from_slice(&iosb_info.to_le_bytes());
                    stage_record(buffers, 0, layout_at(0)?, &iosb)?;
                    if status == 0 {
                        stage_scalar(buffers, 1, &mode.to_le_bytes())?;
                    }
                    self.signed_result(i64::from(status))
                }
                b"NtQueryObject" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let class = scalar_u32(&call.arguments[1])?;
                    let size = scalar_u32(&call.arguments[2])?;
                    if class != 0 || size != 56 {
                        return Err(rejection(
                            "Windows NtQueryObject requires ObjectBasicInformation (class 0, 56 bytes)",
                        ));
                    }
                    let mut out = [0u8; 56];
                    let (status, returned) = fs.nt_query_object_basic(handle, &mut out);
                    if status == 0 {
                        stage_record(buffers, 0, layout_at(0)?, &out)?;
                    }
                    stage_scalar(buffers, 1, &returned.to_le_bytes())?;
                    self.signed_result(i64::from(status))
                }
                b"NtQueryDirectoryFile" => {
                    let Effect::Directory {
                        class,
                        bytes: expected_bytes,
                    } = self.effect
                    else {
                        return Err(invalid());
                    };
                    let handle = scalar_i64(&call.arguments[0])?;
                    let event = scalar_u64(&call.arguments[1])?;
                    let apc = scalar_u64(&call.arguments[2])?;
                    let apc_ctx = scalar_u64(&call.arguments[3])?;
                    let capacity = scalar_u32(&call.arguments[4])?;
                    let req_class = scalar_u32(&call.arguments[5])?;
                    let single_entry = scalar_u8(&call.arguments[6])?;
                    let filter = scalar_u64(&call.arguments[7])?;
                    let restart = scalar_u8(&call.arguments[8])?;
                    if event != 0
                        || apc != 0
                        || apc_ctx != 0
                        || capacity != expected_bytes
                        || req_class != class
                        || single_entry != 1
                        || filter != 0
                        || (restart != 0 && !(class == 1 && restart == 1))
                    {
                        return Err(rejection(
                            "Windows NtQueryDirectoryFile differs from its exact synchronous single-entry contract",
                        ));
                    }
                    let mut out = vec![0u8; expected_bytes as usize];
                    let (status, iosb_status, iosb_info) =
                        fs.nt_query_directory_file(handle, class, &mut out, single_entry, restart);
                    let mut iosb = [0u8; 16];
                    iosb[0..8].copy_from_slice(&iosb_status.to_le_bytes());
                    iosb[8..16].copy_from_slice(&iosb_info.to_le_bytes());
                    stage_record(buffers, 0, layout_at(0)?, &iosb)?;
                    if status == 0 {
                        let staged_len = directory_staged_bytes(class, expected_bytes);
                        stage_record(buffers, 1, layout_at(1)?, &out[..staged_len])?;
                    }
                    self.signed_result(i64::from(status))
                }
                b"NtOpenFile" => {
                    let pending = self.pending_open_relative.take().ok_or_else(invalid)?;
                    let access = scalar_u32(&call.arguments[0])?;
                    let sharing = scalar_u32(&call.arguments[1])?;
                    let options = scalar_u32(&call.arguments[2])?;
                    validate_open_relative_operands(access, sharing, options)?;
                    let (status, guest_handle, iosb_status, iosb_info) = fs.nt_open_file_relative(
                        pending.root_guest,
                        &pending.child_utf16,
                        access,
                        sharing,
                        options,
                    );
                    let iosb_status_val = TerminalScalarValue::Integer {
                        scalar_type: pending.iosb_status_type,
                        value: IntegerValue::Signed(i128::from(iosb_status)),
                    };
                    let iosb_info_val = TerminalScalarValue::Integer {
                        scalar_type: pending.iosb_info_type,
                        value: IntegerValue::Unsigned(u128::from(iosb_info)),
                    };
                    pending.iosb_status.write(iosb_status_val)?;
                    pending.iosb_info.write(iosb_info_val)?;
                    let mut iosb = [0u8; 16];
                    iosb[0..8].copy_from_slice(&iosb_status.to_le_bytes());
                    iosb[8..16].copy_from_slice(&iosb_info.to_le_bytes());
                    stage_record(buffers, 2, layout_at(2)?, &iosb)?;
                    if status == 0 {
                        let handle_val = TerminalScalarValue::Integer {
                            scalar_type: pending.output_handle_type,
                            value: IntegerValue::Signed(i128::from(guest_handle)),
                        };
                        pending.output_handle.write(handle_val)?;
                        stage_scalar(buffers, 0, &guest_handle.to_le_bytes())?;
                    }
                    self.signed_result(i64::from(status))
                }
                b"CreateDirectoryW" => {
                    let security = scalar_u64(&call.arguments[0])?;
                    if security != 0 {
                        return Err(rejection(
                            "Windows CreateDirectoryW requires null security attributes",
                        ));
                    }
                    let path = capture_wide_path(buffers, 0, layout_at(0)?)?;
                    self.signed_result(i64::from(fs.create_directory(&path)))
                }
                b"RemoveDirectoryW" => {
                    let path = capture_wide_path(buffers, 0, layout_at(0)?)?;
                    self.signed_result(i64::from(fs.remove_directory(&path)))
                }
                b"DeleteFileW" => {
                    let path = capture_wide_path(buffers, 0, layout_at(0)?)?;
                    self.signed_result(i64::from(fs.delete_file(&path)))
                }
                b"SetFileAttributesW" => {
                    let attributes = scalar_u32(&call.arguments[0])?;
                    let path = capture_wide_path(buffers, 0, layout_at(0)?)?;
                    self.signed_result(i64::from(fs.set_file_attributes(&path, attributes)))
                }
                b"MoveFileExW" => {
                    let flags = scalar_u32(&call.arguments[0])?;
                    if flags & !0x2b != 0 {
                        return Err(rejection("Windows MoveFileExW unsupported flags"));
                    }
                    let from = capture_wide_path(buffers, 0, layout_at(0)?)?;
                    let to = capture_wide_path(buffers, 1, layout_at(1)?)?;
                    self.signed_result(i64::from(fs.move_file_ex(&from, &to, flags)))
                }
                b"CreateHardLinkW" => {
                    let security = scalar_u64(&call.arguments[0])?;
                    if security != 0 {
                        return Err(rejection(
                            "Windows CreateHardLinkW requires null security attributes",
                        ));
                    }
                    let link = capture_wide_path(buffers, 0, layout_at(0)?)?;
                    let original = capture_wide_path(buffers, 1, layout_at(1)?)?;
                    self.signed_result(i64::from(fs.create_hard_link(&link, &original)))
                }
                b"GetFinalPathNameByHandleW" => {
                    let Effect::FinalPath { units } = self.effect else {
                        return Err(invalid());
                    };
                    let handle = scalar_i64(&call.arguments[0])?;
                    let capacity = scalar_u32(&call.arguments[1])?;
                    let flags = scalar_u32(&call.arguments[2])?;
                    if capacity == 0 || capacity > units || flags != 0 {
                        return Err(rejection(
                            "Windows GetFinalPathNameByHandleW capacity exceeds borrowed array or flags nonzero",
                        ));
                    }
                    let mut wide_out = vec![0u16; capacity as usize];
                    let count = fs.get_final_path_name_by_handle(handle, &mut wide_out);
                    if count > 0 && count < capacity {
                        let written_bytes = (count as usize + 1) * 2;
                        let mut raw = Vec::with_capacity(written_bytes);
                        for unit in &wide_out[..=count as usize] {
                            raw.extend_from_slice(&unit.to_le_bytes());
                        }
                        stage_record(buffers, 0, layout_at(0)?, &raw)?;
                    }
                    self.unsigned_result(u64::from(count))
                }
                b"WideCharToMultiByte" => {
                    let code_page = scalar_u32(&call.arguments[0])?;
                    let flags = scalar_u32(&call.arguments[1])?;
                    let characters = scalar_i32(&call.arguments[2])?;
                    let capacity = scalar_i32(&call.arguments[3])?;
                    let default_char = scalar_u64(&call.arguments[4])?;
                    let used_default = scalar_u64(&call.arguments[5])?;
                    if code_page != 65001
                        || flags != 128
                        || characters <= 0
                        || capacity <= 0
                        || default_char != 0
                        || used_default != 0
                    {
                        return Err(rejection(
                            "Windows WideCharToMultiByte requires strict UTF-8 conversion contract",
                        ));
                    }
                    let src_layout = layout_at(0)?;
                    let dst_layout = layout_at(1)?;
                    let src_bytes = usize::try_from(characters)
                        .ok()
                        .and_then(|c| c.checked_mul(2))
                        .ok_or_else(invalid)?;
                    let dst_bytes = usize::try_from(capacity).map_err(|_| invalid())?;
                    if src_bytes > src_layout.byte_size as usize
                        || dst_bytes > dst_layout.byte_size as usize
                    {
                        return Err(rejection(
                            "Windows WideCharToMultiByte extent exceeds borrowed array",
                        ));
                    }
                    let src_raw = observe_record(buffers, 0, src_layout, src_bytes)?;
                    let (chunks, _) = src_raw.as_chunks::<2>();
                    let wide: Vec<u16> = chunks.iter().map(|&p| u16::from_le_bytes(p)).collect();
                    let mut out = vec![0u8; dst_bytes];
                    let written = fs.wide_char_to_utf8(&wide, &mut out);
                    if written > 0 {
                        stage_record(buffers, 1, dst_layout, &out[..written as usize])?;
                    }
                    self.signed_result(i64::from(written))
                }
                b"LockFileEx" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let flags = scalar_u32(&call.arguments[1])?;
                    let reserved = scalar_u32(&call.arguments[2])?;
                    let length_low = scalar_u32(&call.arguments[3])?;
                    let length_high = scalar_u32(&call.arguments[4])?;
                    if flags > 3 || reserved != 0 {
                        return Err(rejection("Windows LockFileEx invalid flags/reserved"));
                    }
                    let slot = find_storage_slot(buffers, 0)?;
                    let storage = CapturedStorage::capture(
                        0,
                        &buffers[slot..=slot],
                        StructuralAccess::MutableBorrow,
                        Some(layout_at(0)?),
                        32,
                        StorageTransfer::Observe,
                    )?;
                    if storage.bytes[..32].iter().any(|&b| b != 0) {
                        return Err(rejection(
                            "Windows LockFileEx requires zeroed synchronous OVERLAPPED",
                        ));
                    }
                    self.signed_result(i64::from(fs.lock_file_ex(
                        handle,
                        flags,
                        length_low,
                        length_high,
                    )))
                }
                b"UnlockFile" => {
                    let handle = scalar_i64(&call.arguments[0])?;
                    let offset_low = scalar_u32(&call.arguments[1])?;
                    let offset_high = scalar_u32(&call.arguments[2])?;
                    let length_low = scalar_u32(&call.arguments[3])?;
                    let length_high = scalar_u32(&call.arguments[4])?;
                    if offset_low != 0 || offset_high != 0 {
                        return Err(rejection("Windows UnlockFile requires zero offset"));
                    }
                    self.signed_result(i64::from(fs.unlock_file(handle, length_low, length_high)))
                }
                _ => Err(invalid()),
            }
        }
    }
}

#[cfg(all(test, windows))]
mod tests {
    use super::*;

    #[test]
    fn open_relative_contract_accepts_exact_fields_and_rejects_departures() {
        assert!(validate_open_relative_attributes(48, 3, 4096, 0, 0).is_ok());
        assert!(validate_open_relative_attributes(40, 3, 4096, 0, 0).is_err());
        assert!(validate_open_relative_attributes(48, 0, 4096, 0, 0).is_err());
        assert!(validate_open_relative_attributes(48, -1, 4096, 0, 0).is_err());
        assert!(validate_open_relative_attributes(48, 3, 0, 0, 0).is_err());
        assert!(validate_open_relative_attributes(48, 3, 4096, 1, 0).is_err());
        assert!(validate_open_relative_attributes(48, 3, 4096, 0, 1).is_err());

        assert_eq!(validate_open_relative_unicode(2, 8192).unwrap(), 1);
        assert_eq!(validate_open_relative_unicode(8190, 8192).unwrap(), 4095);
        assert!(validate_open_relative_unicode(0, 8192).is_err());
        assert!(validate_open_relative_unicode(3, 8192).is_err());
        assert!(validate_open_relative_unicode(8192, 8192).is_err());
        assert!(validate_open_relative_unicode(2, 4096).is_err());

        assert!(validate_open_relative_operands(1_114_240, 7, 2_113_568).is_ok());
        assert!(validate_open_relative_operands(1_114_241, 7, 2_113_568).is_ok());
        assert!(validate_open_relative_operands(1_114_242, 7, 2_113_568).is_err());
        assert!(validate_open_relative_operands(1_114_240, 3, 2_113_568).is_err());
        assert!(validate_open_relative_operands(1_114_240, 7, 0).is_err());

        assert_eq!(directory_staged_bytes(12, 8208), 8204);
        assert_eq!(directory_staged_bytes(1, 8256), 8256);
    }

    #[test]
    fn mapped_windows_filesystem_supports_relative_tree_removal() {
        use native_provider_runtime::WindowsFilesystem;
        use platform_custody::directory_mappings::{DirectoryAccess, DirectoryMappings};

        let base = std::env::temp_dir().join(format!(
            "omega-mapped-ntopenfile-test-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(base.join("omega_vault/notes/current")).unwrap();
        std::fs::write(
            base.join("omega_vault/notes/current/vault.bak"),
            b"vault v1\n",
        )
        .unwrap();

        let mut grants = DirectoryMappings::default();
        grants
            .grant(&base, "/", DirectoryAccess::ReadWrite)
            .unwrap();
        let mut fs = WindowsFilesystem::mapped(grants);

        let wide = |s: &str| -> Vec<u16> { s.encode_utf16().chain(std::iter::once(0)).collect() };
        let root = fs.create_file(&wide("omega_vault"), 1_114_241, 7, 3, 36_700_160);
        assert!(root > 0, "create_file root failed: err={}", fs.last_error());
        assert_eq!(fs.get_file_type(root), 1);
        let mut tag = [0u8; 8];
        assert_eq!(
            fs.get_file_information_by_handle_ex(root, 9, &mut tag),
            1,
            "attr_tag root failed: err={}",
            fs.last_error()
        );
        let notes_utf16: Vec<u16> = "notes".encode_utf16().collect();
        let (status, notes_h, iosb_status, iosb_info) =
            fs.nt_open_file_relative(root, &notes_utf16, 1_114_241, 7, 2_113_568);
        assert_eq!(
            status, 0,
            "nt_open_file_relative notes failed: status={status:#x} iosb_status={iosb_status:#x} iosb_info={iosb_info}"
        );
        let cur_utf16: Vec<u16> = "current".encode_utf16().collect();
        let (status, cur_h, _, _) =
            fs.nt_open_file_relative(notes_h, &cur_utf16, 1_114_241, 7, 2_113_568);
        assert_eq!(
            status, 0,
            "nt_open_file_relative current failed: status={status:#x}"
        );
        let bak_utf16: Vec<u16> = "vault.bak".encode_utf16().collect();
        let (status, bak_h, _, _) =
            fs.nt_open_file_relative(cur_h, &bak_utf16, 1_114_240, 7, 2_113_568);
        assert_eq!(
            status, 0,
            "nt_open_file_relative vault.bak failed: status={status:#x}"
        );
        assert_eq!(
            fs.set_file_information_by_handle(bak_h, 4, &[1]),
            1,
            "dispose vault.bak failed: err={}",
            fs.last_error()
        );
        assert_eq!(fs.close_handle(bak_h), 1);
        assert_eq!(
            fs.set_file_information_by_handle(cur_h, 4, &[1]),
            1,
            "dispose current failed: err={}",
            fs.last_error()
        );
        assert_eq!(fs.close_handle(cur_h), 1);
        assert_eq!(
            fs.set_file_information_by_handle(notes_h, 4, &[1]),
            1,
            "dispose notes failed: err={}",
            fs.last_error()
        );
        assert_eq!(fs.close_handle(notes_h), 1);
        assert_eq!(
            fs.set_file_information_by_handle(root, 4, &[1]),
            1,
            "dispose root failed: err={}",
            fs.last_error()
        );
        assert_eq!(fs.close_handle(root), 1);
        assert!(!base.join("omega_vault").exists());

        // Negative controls: traversal/separator names and read-only DELETE access are refused.
        std::fs::create_dir_all(base.join("readonly_dir/child")).unwrap();
        let mut ro_grants = DirectoryMappings::default();
        ro_grants
            .grant(&base, "/", DirectoryAccess::ReadOnly)
            .unwrap();
        let mut ro_fs = WindowsFilesystem::mapped(ro_grants);
        let ro_root = ro_fs.create_file(&wide("readonly_dir"), 0x0010_0081, 7, 3, 0x0200_0000);
        assert!(ro_root > 0);
        let child_utf16: Vec<u16> = "child".encode_utf16().collect();
        let (status, _, _, _) =
            ro_fs.nt_open_file_relative(ro_root, &child_utf16, 1_114_241, 7, 2_113_568);
        assert_ne!(status, 0, "read-only mount must refuse DELETE access");
        for bad in ["..", ".", "a/b", "a\\b", "a:stream", ""] {
            let bad_utf16: Vec<u16> = bad.encode_utf16().collect();
            let (status, _, _, _) =
                ro_fs.nt_open_file_relative(ro_root, &bad_utf16, 0x0010_0081, 7, 2_113_568);
            assert_ne!(status, 0, "must refuse non-component name {bad:?}");
        }
        assert_eq!(ro_fs.close_handle(ro_root), 1);
        let _ = std::fs::remove_dir_all(&base);
    }
}
