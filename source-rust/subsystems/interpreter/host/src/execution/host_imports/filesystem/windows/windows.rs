// We manage synchronous Windows file operations in the explicit host namespace
// (`Call`) and translate opaque native worker `HANDLE`s through a
// per-invocation guest handle table (`Handles`).
//
// Guest handles start at 3 (`slot_index = guest - 3`) while `0` passes through
// as a null handle; `Handles::acquire` records real native handles (passing
// through `0` and `-1` failure sentinels) and a failed `CloseHandle` tombstones
// the slot as `State::Uncertain` so OS handle reuse cannot revive a stale guest
// handle. `validate_scalar_arguments` checks exact synchronous, null-pointer,
// and current-process (`-1`) constants per Win32/NT symbol before dispatch, and
// `translate_attributes` rewrites the root directory handle inside `NtOpenFile`
// `OBJECT_ATTRIBUTES` records.

// Scope boundary: asynchronous I/O (`FILE_FLAG_OVERLAPPED`), cross-process
// `DuplicateHandle`, and non-null optional pointers (`lpSecurityAttributes`,
// `lpOverlapped`) are refused. Confined `DirectoryMappings` executions do not
// use this native-worker route; they run in-host through `mapped::WindowsFilesystemImport`.

use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::IntegerValue;
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{TerminalEffectRejection, TerminalProgram, TerminalScalarValue};
use terminal_psi::BoundaryMachineDeclaration;

use super::{FilesystemContext, Formal, TerminalRuntimeError, rejection};

mod contracts;
pub(super) mod mapped;

#[derive(Default)]
pub(super) struct Handles {
    entries: Vec<Option<State>>, // Indexed by `guest_handle - 3`; `Uncertain` stays tombstoned.
    first_free_slot: usize,      // Lower bound for the lowest reusable slot index.
}

enum State {
    Open(i64),
    Uncertain,
}

impl Handles {
    fn slot_index(guest: i64) -> Option<usize> {
        guest
            .checked_sub(3)
            .and_then(|offset| usize::try_from(offset).ok())
    }

    fn translate(&self, guest: i64) -> Result<i64, TerminalEffectRejection> {
        if guest == 0 {
            return Ok(0);
        }
        match Self::slot_index(guest)
            .and_then(|index| self.entries.get(index))
            .and_then(Option::as_ref)
        {
            Some(State::Open(native)) => Ok(*native),
            Some(State::Uncertain) => {
                Err(rejection("Windows handle is uncertain after failed close"))
            }
            None => Err(rejection(
                "Windows file handle is outside the supplied guest namespace",
            )),
        }
    }

    fn acquire(&mut self, native: i64) -> Result<i64, TerminalEffectRejection> {
        if native == 0 || native == -1 {
            return Ok(native);
        }
        if let Some(offset) = self
            .entries
            .get(self.first_free_slot..)
            .and_then(|tail| tail.iter().position(Option::is_none))
        {
            let slot_index = self.first_free_slot + offset;
            let guest = i64::try_from(slot_index)
                .ok()
                .and_then(|slot_offset| slot_offset.checked_add(3))
                .ok_or_else(|| rejection("guest Windows handle namespace is exhausted"))?;
            self.entries[slot_index] = Some(State::Open(native));
            self.first_free_slot = slot_index + 1;
            return Ok(guest);
        }
        let slot_index = self.entries.len();
        let guest = i64::try_from(slot_index)
            .ok()
            .and_then(|slot_offset| slot_offset.checked_add(3))
            .ok_or_else(|| rejection("guest Windows handle namespace is exhausted"))?;
        self.entries.push(Some(State::Open(native)));
        self.first_free_slot = self.entries.len();
        Ok(guest)
    }

    fn close_succeeded(&mut self, guest: i64) {
        if let Some(slot_index) = Self::slot_index(guest)
            && let Some(slot) = self.entries.get_mut(slot_index)
        {
            *slot = None;
            self.first_free_slot = self.first_free_slot.min(slot_index);
        }
    }

    fn mark_uncertain(&mut self, guest: i64) {
        if let Some(slot_index) = Self::slot_index(guest) {
            let previous_length = self.entries.len();
            if slot_index >= previous_length {
                self.entries.resize_with(slot_index + 1, || None);
                if slot_index > previous_length {
                    self.first_free_slot = self.first_free_slot.min(previous_length);
                }
            }
            self.entries[slot_index] = Some(State::Uncertain);
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Effect {
    Acquire,
    Reopen,
    Use,
    Close,
    Duplicate,
    Path { count: usize },
    Pipe,
    Query { class: u32, bytes: u32 },
    FinalPath { units: u32 },
    Directory { class: u32, bytes: u32 },
    OpenRelative,
    Disposition,
    SetInformation { class: u32, bytes: u32 },
    LastError,
    SetLastError,
    CurrentProcess,
    NtStatusToDosError,
    HardLink,
    Utf8Convert,
    Lock,
    Unlock,
}

pub(in super::super) struct Call {
    context: FilesystemContext,
    effect: Effect,
    symbol: &'static [u8],
    namespace: Result<(), &'static str>,
}

fn matching_windows_host(
    binding: &NormalizedForeignCallBinding,
    host_target: Option<target::TargetProfile>,
) -> bool {
    binding.foreign_import_locator().is_some_and(|locator| {
        Some(locator.target()) == host_target && locator.target().imports_through_pe()
    })
}

pub(super) fn admit(
    context: &FilesystemContext,
    program: &TerminalProgram,
    declaration: &BoundaryMachineDeclaration,
    binding: &NormalizedForeignCallBinding,
    layouts: &[NativeBorrowedStorageLayout],
) -> Result<Option<Call>, TerminalRuntimeError> {
    if !matching_windows_host(binding, target::TargetProfile::host_if_supported()) {
        return Ok(None);
    }
    let Some(contract) = contracts::select(program, declaration, binding, layouts, false)? else {
        return Ok(None);
    };
    let namespace = context
        .process_namespace()
        .and_then(|()| context.admit_services(program, declaration));
    Ok(Some(Call {
        context: context.clone(),
        effect: contract.effect,
        symbol: contract.symbol,
        namespace,
    }))
}

fn signed(value: &TerminalScalarValue) -> Result<i64, TerminalEffectRejection> {
    match *value {
        TerminalScalarValue::Integer {
            value: IntegerValue::Signed(value),
            ..
        } => {
            i64::try_from(value).map_err(|_| rejection("Windows handle exceeds its signed carrier"))
        }
        TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::Integer { .. }
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::IeeeFloat(_)
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::HostAddress { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => {
            Err(rejection("Windows handle lost its signed scalar carrier"))
        }
    }
}

fn handle_bits(value: &TerminalScalarValue) -> Result<i64, TerminalEffectRejection> {
    match *value {
        TerminalScalarValue::Integer {
            value: IntegerValue::Unsigned(value),
            ..
        } => u64::try_from(value)
            .map(|value| value as i64)
            .map_err(|_| rejection("Windows output HANDLE exceeds its 64-bit carrier")),
        TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::Integer { .. }
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::IeeeFloat(_)
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::HostAddress { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => signed(value),
    }
}

fn scalar(value: &TerminalScalarValue, expected: i128) -> bool {
    match *value {
        TerminalScalarValue::Integer {
            value: IntegerValue::Signed(value),
            ..
        } => value == expected,
        TerminalScalarValue::Integer {
            value: IntegerValue::Unsigned(value),
            ..
        } => u128::try_from(expected).ok() == Some(value),
        TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::IeeeFloat(_)
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::HostAddress { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => false,
    }
}

fn directory_arguments(effect: Effect, arguments: &[TerminalScalarValue]) -> bool {
    let Effect::Directory { class, bytes } = effect else {
        return false;
    };
    arguments.len() == 9
        && scalar(&arguments[1], 0)
        && scalar(&arguments[2], 0)
        && scalar(&arguments[3], 0)
        && scalar(&arguments[4], i128::from(bytes))
        && scalar(&arguments[5], i128::from(class))
        && scalar(&arguments[6], 1)
        && scalar(&arguments[7], 0)
        && (scalar(&arguments[8], 0) || class == 1 && scalar(&arguments[8], 1))
}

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

#[cfg(all(test, windows))]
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

fn validate_wide_path_bytes(bytes: &[u8]) -> Result<&[[u8; 2]], TerminalEffectRejection> {
    let (elements, partial) = bytes.as_chunks::<2>();
    if !partial.is_empty() || !elements.contains(&[0, 0]) {
        return Err(rejection(
            "Windows path has no WCHAR terminator inside its complete captured array",
        ));
    }
    Ok(elements)
}

#[cfg(windows)]
fn decode_wide_path_bytes(bytes: &[u8]) -> Result<Vec<u16>, TerminalEffectRejection> {
    Ok(validate_wide_path_bytes(bytes)?
        .iter()
        .map(|&pair| u16::from_le_bytes(pair))
        .collect())
}

fn validate_scalar_arguments(
    symbol: &[u8],
    effect: Effect,
    arguments: &[TerminalScalarValue],
    include_confined_helpers: bool,
) -> Result<(), TerminalEffectRejection> {
    let invalid = || {
        rejection(format!(
            "Windows {} requires its exact synchronous/null/current-process inputs",
            String::from_utf8_lossy(symbol)
        ))
    };
    let safe = match symbol {
        b"CreateFileW" => {
            arguments.len() == 6
                && scalar(&arguments[2], 0)
                && scalar(&arguments[5], 0)
                && matches!(arguments[4], TerminalScalarValue::Integer { value: IntegerValue::Unsigned(flags), .. } if flags & 0x40000000 == 0)
        }
        b"DuplicateHandle" => {
            arguments.len() == 6
                && scalar(&arguments[0], -1)
                && scalar(&arguments[2], -1)
                && scalar(&arguments[3], 0)
                && scalar(&arguments[4], 0)
                && scalar(&arguments[5], 2)
        }
        // system reopens a pinned original with exactly its read or write
        // ceiling, full sharing and no flags; its granted mask came from
        // NtQueryObject's ObjectBasicInformation (class 0, 56 bytes).
        b"ReOpenFile" => {
            arguments.len() == 4
                && (scalar(&arguments[1], 1048577) || scalar(&arguments[1], 1048578))
                && scalar(&arguments[2], 7)
                && scalar(&arguments[3], 0)
        }
        b"NtQueryObject" => {
            arguments.len() == 3 && scalar(&arguments[1], 0) && scalar(&arguments[2], 56)
        }
        b"ReadFile" | b"WriteFile" | b"SetFileTime" | b"GetFileTime" => {
            arguments.len() == 2 && scalar(&arguments[1], 0)
        }
        b"NtQueryInformationFile" => {
            arguments.len() == 3 && scalar(&arguments[1], 4) && scalar(&arguments[2], 16)
        }
        b"CreatePipe" => {
            arguments.len() == 2 && scalar(&arguments[0], 0) && scalar(&arguments[1], 0)
        }
        b"GetFileInformationByHandleEx" => matches!(effect, Effect::Query { class, bytes }
            if arguments.len() == 3 && scalar(&arguments[1], i128::from(class)) && scalar(&arguments[2], i128::from(bytes))),
        b"NtQueryDirectoryFile" => directory_arguments(effect, arguments),
        b"NtOpenFile" => {
            arguments.len() == 3
                && (scalar(&arguments[0], 1114240) || scalar(&arguments[0], 1114241))
                && scalar(&arguments[1], 7)
                && scalar(&arguments[2], 2113568)
        }
        b"SetFileInformationByHandle" => match effect {
            Effect::Disposition => {
                arguments.len() == 3 && scalar(&arguments[1], 4) && scalar(&arguments[2], 1)
            }
            Effect::SetInformation { class, bytes } => {
                arguments.len() == 3
                    && scalar(&arguments[1], i128::from(class))
                    && scalar(&arguments[2], i128::from(bytes))
            }
            Effect::Acquire
            | Effect::Reopen
            | Effect::Use
            | Effect::Close
            | Effect::Duplicate
            | Effect::Path { .. }
            | Effect::Pipe
            | Effect::Query { .. }
            | Effect::FinalPath { .. }
            | Effect::Directory { .. }
            | Effect::OpenRelative
            | Effect::LastError
            | Effect::SetLastError
            | Effect::CurrentProcess
            | Effect::NtStatusToDosError
            | Effect::HardLink
            | Effect::Utf8Convert
            | Effect::Lock
            | Effect::Unlock => false,
        },
        b"SetFilePointerEx" => {
            arguments.len() == 3 && (0..=2).any(|method| scalar(&arguments[2], method))
        }
        b"GetFinalPathNameByHandleW" => matches!(
            (effect, arguments),
            (
                Effect::FinalPath { units },
                [_, TerminalScalarValue::Integer { value: IntegerValue::Unsigned(capacity), .. }, flags],
            ) if *capacity > 0 && *capacity <= u128::from(units) && scalar(flags, 0)
        ),
        b"CloseHandle" | b"GetFileType" | b"FlushFileBuffers" => arguments.len() == 1,
        b"CreateDirectoryW" => arguments.len() == 1 && scalar(&arguments[0], 0),
        b"SetFileAttributesW" => arguments.len() == 1,
        b"MoveFileExW" => {
            arguments.len() == 1
                && matches!(arguments[0], TerminalScalarValue::Integer {
                value: IntegerValue::Unsigned(flags), ..
            } if flags & !0x2b == 0)
        }
        b"DeleteFileW" | b"RemoveDirectoryW" => arguments.is_empty(),
        b"GetLastError" | b"GetCurrentProcess" if include_confined_helpers => arguments.is_empty(),
        b"SetLastError" | b"RtlNtStatusToDosError" if include_confined_helpers => {
            arguments.len() == 1
        }
        b"CreateHardLinkW" if include_confined_helpers => {
            arguments.len() == 1 && scalar(&arguments[0], 0)
        }
        b"WideCharToMultiByte" if include_confined_helpers => {
            arguments.len() == 6
                && scalar(&arguments[0], 65001)
                && scalar(&arguments[1], 128)
                && matches!(
                    arguments[2],
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Signed(characters),
                        ..
                    } if characters > 0
                )
                && matches!(
                    arguments[3],
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Signed(capacity),
                        ..
                    } if capacity > 0
                )
                && scalar(&arguments[4], 0)
                && scalar(&arguments[5], 0)
        }
        b"LockFileEx" if include_confined_helpers => {
            arguments.len() == 5
                && matches!(
                    arguments[1],
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(flags),
                        ..
                    } if flags <= 3
                )
                && scalar(&arguments[2], 0)
        }
        b"UnlockFile" if include_confined_helpers => {
            arguments.len() == 5 && scalar(&arguments[1], 0) && scalar(&arguments[2], 0)
        }
        _ => false,
    };
    if !safe {
        return Err(invalid());
    }
    Ok(())
}

fn translate_attributes(
    record: &super::super::native_provider::ReadonlyRecord<'_>,
    translate: impl FnOnce(i64) -> Result<i64, TerminalEffectRejection>,
) -> Result<Option<Vec<u8>>, TerminalEffectRejection> {
    let invalid = || rejection("relative NT open changed its complete object-attributes contract");
    let name = record.sole_reference()?;
    let characters = name.sole_reference()?;
    if name.bytes().len() != 16 || characters.bytes().len() != 8192 {
        return Err(invalid());
    }
    let length = u16::from_le_bytes(name.bytes()[0..2].try_into().unwrap());
    let capacity = u16::from_le_bytes(name.bytes()[2..4].try_into().unwrap());
    validate_open_relative_unicode(length, capacity)?;
    let mut bytes = record.bytes().to_vec();
    if bytes.len() != 48 {
        return Err(invalid());
    }
    let u32_at = |offset| u32::from_le_bytes(bytes[offset..offset + 4].try_into().unwrap());
    let u64_at = |offset| u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap());
    let guest = i64::from_le_bytes(bytes[8..16].try_into().unwrap());
    validate_open_relative_attributes(u32_at(0), guest, u32_at(24), u64_at(32), u64_at(40))?;
    bytes[8..16].copy_from_slice(&translate(guest)?.to_le_bytes());
    Ok(Some(bytes))
}

fn replace_handle(
    mut value: TerminalScalarValue,
    replacement: i64,
) -> Result<TerminalScalarValue, TerminalEffectRejection> {
    let TerminalScalarValue::Integer {
        scalar_type,
        value: contents,
    } = &mut value
    else {
        return Err(rejection("Windows result is not a scalar handle"));
    };
    let replacement = match contents {
        IntegerValue::Signed(_) => IntegerValue::Signed(i128::from(replacement)),
        IntegerValue::Unsigned(_) => IntegerValue::Unsigned(u128::from(replacement as u64)),
    };
    if !scalar_type.admits(replacement) {
        return Err(rejection(
            "guest Windows handle exceeds its declared carrier",
        ));
    }
    *contents = replacement;
    Ok(value)
}

impl Call {
    pub(super) fn path_argument(&self, index: usize) -> bool {
        match self.effect {
            Effect::Acquire => index == 0,
            Effect::Path { count } => index < count,
            Effect::Reopen
            | Effect::Use
            | Effect::Close
            | Effect::Duplicate
            | Effect::Pipe
            | Effect::Query { .. }
            | Effect::FinalPath { .. }
            | Effect::Directory { .. }
            | Effect::OpenRelative
            | Effect::Disposition
            | Effect::SetInformation { .. }
            | Effect::LastError
            | Effect::SetLastError
            | Effect::CurrentProcess
            | Effect::NtStatusToDosError
            | Effect::HardLink
            | Effect::Utf8Convert
            | Effect::Lock
            | Effect::Unlock => false,
        }
    }

    pub(super) fn validate_path(
        &self,
        index: usize,
        bytes: &[u8],
    ) -> Result<(), TerminalEffectRejection> {
        // The captured bytes are the whole declared array, whatever its length.
        // A path without a terminator inside it would let the OS read past the
        // borrowed storage, so it is refused here rather than trusted.
        if self.path_argument(index) {
            validate_wide_path_bytes(bytes)?;
        }
        Ok(())
    }

    pub(super) fn arguments(
        &self,
        arguments: &[TerminalScalarValue],
    ) -> Result<Vec<TerminalScalarValue>, TerminalEffectRejection> {
        self.namespace.map_err(rejection)?;
        validate_scalar_arguments(self.symbol, self.effect, arguments, false)?;
        let index = match self.effect {
            Effect::Acquire | Effect::Path { .. } | Effect::Pipe | Effect::OpenRelative => {
                return Ok(arguments.to_vec());
            }
            Effect::Duplicate => 1,
            Effect::Reopen
            | Effect::Use
            | Effect::Close
            | Effect::Query { .. }
            | Effect::FinalPath { .. }
            | Effect::Directory { .. }
            | Effect::Disposition
            | Effect::SetInformation { .. }
            | Effect::LastError
            | Effect::SetLastError
            | Effect::CurrentProcess
            | Effect::NtStatusToDosError
            | Effect::HardLink
            | Effect::Utf8Convert
            | Effect::Lock
            | Effect::Unlock => 0,
        };
        let mut result = arguments.to_vec();
        let native = self
            .context
            .windows
            .borrow()
            .translate(signed(&result[index])?)?;
        result[index] = replace_handle(result[index].clone(), native)?;
        Ok(result)
    }

    pub(super) fn result(
        &self,
        arguments: &[TerminalScalarValue],
        value: TerminalScalarValue,
    ) -> Result<TerminalScalarValue, TerminalEffectRejection> {
        match self.effect {
            Effect::Acquire | Effect::Reopen => {
                let acquired = self.context.windows.borrow_mut().acquire(signed(&value)?)?;
                replace_handle(value, acquired)
            }
            Effect::Close => {
                let guest =
                    signed(arguments.first().ok_or_else(|| {
                        rejection("closed Windows handle lost its guest identity")
                    })?)?;
                if guest != 0 {
                    if signed(&value)? != 0 {
                        self.context.windows.borrow_mut().close_succeeded(guest);
                    } else {
                        self.context.windows.borrow_mut().mark_uncertain(guest);
                    }
                }
                Ok(value)
            }
            Effect::Use
            | Effect::Duplicate
            | Effect::Path { .. }
            | Effect::Pipe
            | Effect::Query { .. }
            | Effect::FinalPath { .. }
            | Effect::Directory { .. }
            | Effect::OpenRelative
            | Effect::Disposition
            | Effect::SetInformation { .. }
            | Effect::LastError
            | Effect::SetLastError
            | Effect::CurrentProcess
            | Effect::NtStatusToDosError
            | Effect::HardLink
            | Effect::Utf8Convert
            | Effect::Lock
            | Effect::Unlock => Ok(value),
        }
    }

    pub(super) fn output_scalar(
        &self,
        argument: usize,
        value: TerminalScalarValue,
        result: Option<TerminalScalarValue>,
    ) -> Result<Option<TerminalScalarValue>, TerminalEffectRejection> {
        if matches!(self.effect, Effect::OpenRelative)
            && argument == 0
            && signed(
                result
                    .as_ref()
                    .ok_or_else(|| rejection("NT acquisition lost its completion status"))?,
            )? == 0
        {
            let native = handle_bits(&value)?;
            if native == 0 || native == -1 {
                return Err(rejection(
                    "successful NT acquisition returned no owned HANDLE",
                ));
            }
            return replace_handle(value, self.context.windows.borrow_mut().acquire(native)?)
                .map(Some);
        }
        if (matches!(self.effect, Effect::Duplicate) && argument == 0)
            || (matches!(self.effect, Effect::Pipe) && argument < 2)
        {
            let status = signed(result.as_ref().ok_or_else(|| {
                rejection("HANDLE acquisition lost its native completion status")
            })?)?;
            if status != 0 {
                let native = handle_bits(&value)?;
                if native == 0 || native == -1 {
                    return Err(rejection(
                        "successful acquisition returned no owned native HANDLE",
                    ));
                }
                return replace_handle(value, self.context.windows.borrow_mut().acquire(native)?)
                    .map(Some);
            }
        }
        Ok(None)
    }

    pub(super) fn readonly_record_argument(&self, index: usize) -> bool {
        matches!(
            (self.effect, index),
            (Effect::OpenRelative, 1) | (Effect::Disposition, 0)
        )
    }

    pub(super) fn prepare_readonly_record(
        &self,
        index: usize,
        record: &super::super::native_provider::ReadonlyRecord<'_>,
    ) -> Result<Option<Vec<u8>>, TerminalEffectRejection> {
        self.namespace.map_err(rejection)?;
        match (self.effect, index) {
            (Effect::OpenRelative, 1) => translate_attributes(record, |guest| {
                self.context.windows.borrow().translate(guest)
            }),
            (Effect::Disposition, 0) if record.bytes() == [1] => Ok(None),
            _ => Err(rejection(
                "Windows readonly file request differs from its exact input record",
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn open_call() -> Call {
        Call {
            context: FilesystemContext::new(
                crate::execution::TerminalFilesystemDelegation::HostNamespace,
            )
            .unwrap(),
            effect: Effect::Acquire,
            symbol: b"CreateFileW",
            namespace: Ok(()),
        }
    }

    #[test]
    fn final_path_queries_bound_the_native_count_by_the_borrowed_wchars() {
        use semantic_vocabulary::{IntegerSign, IntegerType};

        let mut call = open_call();
        call.symbol = b"GetFinalPathNameByHandleW";
        let guest = call.context.windows.borrow_mut().acquire(17).unwrap();
        let handle = TerminalScalarValue::Integer {
            scalar_type: IntegerType::new(IntegerSign::Signed, 64).unwrap(),
            value: IntegerValue::Signed(i128::from(guest)),
        };
        let word = |value: u32| TerminalScalarValue::Integer {
            scalar_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            value: IntegerValue::Unsigned(u128::from(value)),
        };

        for units in [4, 4096, 32768] {
            call.effect = Effect::FinalPath { units };
            assert!(
                call.arguments(&[handle.clone(), word(units), word(0)])
                    .is_ok()
            );
            assert!(call.arguments(&[handle.clone(), word(1), word(0)]).is_ok());
            assert!(
                call.arguments(&[handle.clone(), word(units + 1), word(0)])
                    .is_err()
            );
            assert!(call.arguments(&[handle.clone(), word(0), word(0)]).is_err());
            assert!(call.arguments(&[handle.clone(), word(1), word(1)]).is_err());
        }
    }

    #[test]
    fn path_of_any_length_needs_its_terminator_inside_the_array() {
        let call = open_call();
        // Four WCHARs "ab\0?" in a caller-sized array: terminated inside it.
        assert!(call.validate_path(0, &[97, 0, 98, 0, 0, 0, 7, 0]).is_ok());
        // No WCHAR is zero, although zero bytes straddle element boundaries.
        assert!(call.validate_path(0, &[97, 0, 0, 98, 7, 0, 0, 7]).is_err());
        // A capture that is not a whole number of WCHARs is not a path array.
        assert!(call.validate_path(0, &[97, 0, 0, 0, 0]).is_err());
        assert!(call.validate_path(0, &[]).is_err());
        // Only the path argument is checked.
        assert!(call.validate_path(1, &[97, 0]).is_ok());
    }

    #[test]
    fn direct_windows_host_matching_admits_x64_and_arm64_only_on_matching_hosts() {
        let pe_binding = |profile: target::TargetProfile| {
            let locator = target::normalize_foreign_locator(
                target::ForeignLocatorCandidate::PeByName {
                    library: b"kernel32.dll".to_vec(),
                    export: b"GetLastError".to_vec(),
                },
                profile,
            )
            .unwrap();
            let plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
                calling_conventions::CallingPolicy::native_for_target(profile.native_target()),
                &calling_conventions::CallSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            )
            .unwrap()
            .plan()
            .clone();
            NormalizedForeignCallBinding {
                mechanism: target_vocabulary::NormalizedForeignCallMechanism::BuildImport {
                    stack: target_vocabulary::NativeBindingStack::Hosted,
                    locator,
                    receipt: [1; 32],
                    requirement_identity: "WindowsFilesystem::get_last_error".into(),
                },
                boundary_entry_plan: plan,
            }
        };

        let x64 = pe_binding(target::TargetProfile::WindowsX64);
        let arm64 = pe_binding(target::TargetProfile::WindowsArm64);
        assert!(matching_windows_host(
            &x64,
            Some(target::TargetProfile::WindowsX64)
        ));
        assert!(matching_windows_host(
            &arm64,
            Some(target::TargetProfile::WindowsArm64)
        ));
        // Negative twins: cross-target or non-Windows hosts must not admit direct Windows calls.
        assert!(!matching_windows_host(
            &arm64,
            Some(target::TargetProfile::WindowsX64)
        ));
        assert!(!matching_windows_host(
            &x64,
            Some(target::TargetProfile::WindowsArm64)
        ));
        assert!(!matching_windows_host(
            &arm64,
            Some(target::TargetProfile::LinuxArm64)
        ));
        assert!(!matching_windows_host(&arm64, None));
    }
}
