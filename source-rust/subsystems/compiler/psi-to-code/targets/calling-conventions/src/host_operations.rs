// We maintain the host capability/operation catalogs with process-wide custom-name interning, external binding rows, and x86-64 interrupt gate address fragment validation.

use crate::plans::BoundaryEntryPlan;
use layout_plans::LayoutPlacementReport;
use semantic_vocabulary::{AuthoredBitFragment, AuthoredBitFragments};
use target::NormalizedForeignLocator;

const CUSTOM_NAME_EMPTY_BUCKET: u32 = u32::MAX;
const CUSTOM_NAME_LINEAR_LIMIT: usize = 8;

struct CustomNameInterner {
    names: Vec<&'static str>,
    // Flat open-addressed FNV-1a bucket table populated once `names.len() > CUSTOM_NAME_LINEAR_LIMIT`.
    buckets: Vec<u32>,
}

impl CustomNameInterner {
    fn new() -> Self {
        Self {
            names: Vec::new(),
            buckets: Vec::new(),
        }
    }

    fn fnv1a(bytes: &[u8]) -> u64 {
        let mut hash = 0xcbf2_9ce4_8422_2325u64;
        for &byte in bytes {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3u64);
        }
        hash
    }

    fn lookup(&self, name: &str) -> Option<u32> {
        if self.buckets.is_empty() {
            return self
                .names
                .iter()
                .position(|&existing| existing == name)
                .map(|index| index as u32);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (Self::fnv1a(name.as_bytes()) as usize) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == CUSTOM_NAME_EMPTY_BUCKET {
                return None;
            }
            if self.names[entry as usize] == name {
                return Some(entry);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert_bucket(names: &[&'static str], buckets: &mut [u32], name_index: u32) {
        let mask = buckets.len() - 1;
        let mut slot = (Self::fnv1a(names[name_index as usize].as_bytes()) as usize) & mask;
        loop {
            if buckets[slot] == CUSTOM_NAME_EMPTY_BUCKET {
                buckets[slot] = name_index;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn rebuild_buckets(&mut self, min_capacity: usize) {
        let capacity = min_capacity.max(16).next_power_of_two();
        let mut buckets = vec![CUSTOM_NAME_EMPTY_BUCKET; capacity];
        for index in 0..self.names.len() {
            Self::insert_bucket(&self.names, &mut buckets, index as u32);
        }
        self.buckets = buckets;
    }

    fn intern(&mut self, name: &str) -> u32 {
        if let Some(name_index) = self.lookup(name) {
            return name_index;
        }
        // @Leak: custom capability/operation names are deliberately leaked for
        // the life of the process so `HostCapability::name` and
        // `HostOperation::name` can return `&'static str` without holding a lock.
        let leaked: &'static str = Box::leak(name.to_string().into_boxed_str());
        let name_index = self.names.len() as u32;
        self.names.push(leaked);
        if self.buckets.is_empty() {
            if self.names.len() > CUSTOM_NAME_LINEAR_LIMIT {
                self.rebuild_buckets(self.names.len() * 2);
            }
        } else if self.names.len() * 2 >= self.buckets.len() {
            self.rebuild_buckets(self.buckets.len() * 2);
        } else {
            Self::insert_bucket(&self.names, &mut self.buckets, name_index);
        }
        name_index
    }
}

fn interned_names() -> &'static std::sync::Mutex<CustomNameInterner> {
    use std::sync::{Mutex, OnceLock};
    static NAMES: OnceLock<Mutex<CustomNameInterner>> = OnceLock::new();
    NAMES.get_or_init(|| Mutex::new(CustomNameInterner::new()))
}

fn intern_custom_name(name: &str) -> u32 {
    interned_names()
        .lock()
        .expect("custom-name interner poisoned")
        .intern(name)
}

fn custom_name(index: u32) -> &'static str {
    interned_names()
        .lock()
        .expect("custom-name interner poisoned")
        .names
        .get(index as usize)
        .copied()
        .unwrap_or("<custom>")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum HostCapability {
    #[default]
    Unknown,
    Process,
    Stdin,
    Stdout,
    Stderr,
    Clock,
    Input,
    Gui,
    Filesystem,
    Math,
    ObjectiveC,
    CoreGraphics,
    Custom(u32),
}

impl HostCapability {
    pub fn from_name(name: &str) -> Self {
        match name {
            "Process" => Self::Process,
            "Stdin" => Self::Stdin,
            "Stdout" => Self::Stdout,
            "Stderr" => Self::Stderr,
            "Clock" => Self::Clock,
            "Input" => Self::Input,
            "Gui" => Self::Gui,
            "Filesystem" => Self::Filesystem,
            "Math" => Self::Math,
            "ObjectiveC" => Self::ObjectiveC,
            "CoreGraphics" => Self::CoreGraphics,
            _ => Self::Custom(intern_custom_name(name)),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Unknown => "<unknown>",
            Self::Process => "Process",
            Self::Stdin => "Stdin",
            Self::Stdout => "Stdout",
            Self::Stderr => "Stderr",
            Self::Clock => "Clock",
            Self::Input => "Input",
            Self::Gui => "Gui",
            Self::Filesystem => "Filesystem",
            Self::Math => "Math",
            Self::ObjectiveC => "ObjectiveC",
            Self::CoreGraphics => "CoreGraphics",
            Self::Custom(index) => custom_name(index),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum HostOperation {
    #[default]
    Unknown,
    Custom(u32),
    Exit,
    ExitGroup,
    ExitProcess,
    GetStdHandle,
    Read,
    ReadFile,
    Write,
    WriteFile,
    PRead,
    PWrite,
    Open,
    Creat,
    Close,
    CreateFile,
    CloseHandle,
    Unlink,
    Seek,
    MakeDir,
    RemoveDir,
    OpenAt,
    UnlinkAt,
    Chmod,
    Fchmod,
    Rename,
    Link,
    Symlink,
    ReadLink,
    ReadDir,
    FindFirst,
    FindNext,
    FindClose,
    CreateHardLink,
    GetOsfHandle,
    FinalPathNameByHandle,
    SetFileTime,
    LockFileEx,
    UnlockFile,
    GetLastError,
    Stat,
    FStat,
    LStat,
    Realpath,
    SetLen,
    SetFileTimes,
    Sync,
    Dup,
    Flock,
    Chown,
    LChown,
    Fchown,
    OpenCreate,
    ReadErrno,
    RoundNearest,
    SquareRoot,
    Hypotenuse,
    FusedMultiplyAdd,
    GetClass,
    RegisterSelector,
    MsgSend,
    MsgSendScalar,
    MsgSendString,
    MsgSendRect,
    MsgSendScalar4,
    MsgSendImageSize,
    MsgSendByteString,
    PoolPush,
    PoolPop,
    RectMaxX,
    RectMaxY,
    ColorSpaceRgb,
    BitmapContext,
    BitmapContextImage,
    ImageWidth,
    ContextRelease,
    ImageRelease,
    EventSourceKeyState,
    Sleep,
    SleepPoll,
    TickCount,
    MonotonicTicks,
    MonotonicTicksPerSecond,
    WallClockRaw,
    WallClockUnitsPerSecond,
    WallClockEpochOffsetSeconds,
    KeyState,
    DcCreate,
    GetDc,
    WindowCreate,
    Blit,
    MsgPeek,
    MsgTranslate,
    MsgDispatch,
    IsWindow,
    WindowDestroy,
    ForegroundWindow,
}

impl HostOperation {
    pub fn from_name(name: &str) -> Self {
        match name {
            "exit" => Self::Exit,
            "exit_group" => Self::ExitGroup,
            "exit_process" => Self::ExitProcess,
            "get_std_handle" => Self::GetStdHandle,
            "read" => Self::Read,
            "read_file" => Self::ReadFile,
            "write" => Self::Write,
            "write_file" => Self::WriteFile,
            "pread" => Self::PRead,
            "pwrite" => Self::PWrite,
            "open" => Self::Open,
            "open_path_handle" => Self::CreateFile,
            "creat" => Self::Creat,
            "close" => Self::Close,
            "close_handle" => Self::CloseHandle,
            "unlink" => Self::Unlink,
            "lseek" => Self::Seek,
            "mkdir" => Self::MakeDir,
            "rmdir" => Self::RemoveDir,
            "openat" => Self::OpenAt,
            "unlinkat" => Self::UnlinkAt,
            "chmod" => Self::Chmod,
            "fchmod" => Self::Fchmod,
            "rename" => Self::Rename,
            "link" => Self::Link,
            "symlink" => Self::Symlink,
            "readlink" => Self::ReadLink,
            "getdirentries64" => Self::ReadDir,
            "find_first" => Self::FindFirst,
            "find_next" => Self::FindNext,
            "find_close" => Self::FindClose,
            "create_hard_link" => Self::CreateHardLink,
            "get_osfhandle" => Self::GetOsfHandle,
            "final_path_name_by_handle" => Self::FinalPathNameByHandle,
            "set_file_time" => Self::SetFileTime,
            "lock_file_ex" => Self::LockFileEx,
            "unlock_file" => Self::UnlockFile,
            "get_last_error" => Self::GetLastError,
            "stat" => Self::Stat,
            "fstat" => Self::FStat,
            "lstat" => Self::LStat,
            "realpath" => Self::Realpath,
            "ftruncate" => Self::SetLen,
            "futimens" => Self::SetFileTimes,
            "fsync" => Self::Sync,
            "dup" => Self::Dup,
            "flock" => Self::Flock,
            "chown" => Self::Chown,
            "lchown" => Self::LChown,
            "fchown" => Self::Fchown,
            "open_create" => Self::OpenCreate,
            "read_errno" => Self::ReadErrno,
            "round_nearest" => Self::RoundNearest,
            "square_root" => Self::SquareRoot,
            "hypotenuse" => Self::Hypotenuse,
            "fused_multiply_add" => Self::FusedMultiplyAdd,
            "get_class" => Self::GetClass,
            "register_selector" => Self::RegisterSelector,
            "send" => Self::MsgSend,
            "send_scalar" => Self::MsgSendScalar,
            "send_string" => Self::MsgSendString,
            "send_rect" => Self::MsgSendRect,
            "send_scalar4" => Self::MsgSendScalar4,
            "send_image_size" => Self::MsgSendImageSize,
            "send_byte_string" => Self::MsgSendByteString,
            "pool_push" => Self::PoolPush,
            "pool_pop" => Self::PoolPop,
            "rect_max_x" => Self::RectMaxX,
            "rect_max_y" => Self::RectMaxY,
            "color_space_rgb" => Self::ColorSpaceRgb,
            "bitmap_context" => Self::BitmapContext,
            "bitmap_context_image" => Self::BitmapContextImage,
            "image_width" => Self::ImageWidth,
            "context_release" => Self::ContextRelease,
            "image_release" => Self::ImageRelease,
            "event_source_key_state" => Self::EventSourceKeyState,
            "sleep" => Self::Sleep,
            "sleep_poll" => Self::SleepPoll,
            "tick_count" => Self::TickCount,
            "monotonic_ticks" => Self::MonotonicTicks,
            "monotonic_ticks_per_second" => Self::MonotonicTicksPerSecond,
            "wall_clock_raw" => Self::WallClockRaw,
            "wall_clock_units_per_second" => Self::WallClockUnitsPerSecond,
            "wall_clock_epoch_offset_seconds" => Self::WallClockEpochOffsetSeconds,
            "key_state" => Self::KeyState,
            "dc_create" => Self::DcCreate,
            "get_dc" => Self::GetDc,
            "window_create" => Self::WindowCreate,
            "blit" => Self::Blit,
            "msg_peek" => Self::MsgPeek,
            "msg_translate" => Self::MsgTranslate,
            "msg_dispatch" => Self::MsgDispatch,
            "is_window" => Self::IsWindow,
            "window_destroy" => Self::WindowDestroy,
            "foreground_window" => Self::ForegroundWindow,
            _ => Self::Custom(intern_custom_name(name)),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Unknown => "<unknown>",
            Self::Custom(index) => custom_name(index),
            Self::Exit => "exit",
            Self::ExitGroup => "exit_group",
            Self::ExitProcess => "exit_process",
            Self::GetStdHandle => "get_std_handle",
            Self::Read => "read",
            Self::ReadFile => "read_file",
            Self::Write => "write",
            Self::WriteFile => "write_file",
            Self::PRead => "pread",
            Self::PWrite => "pwrite",
            Self::Open => "open",
            Self::CreateFile => "open_path_handle",
            Self::Creat => "creat",
            Self::Close => "close",
            Self::CloseHandle => "close_handle",
            Self::Unlink => "unlink",
            Self::Seek => "lseek",
            Self::MakeDir => "mkdir",
            Self::RemoveDir => "rmdir",
            Self::OpenAt => "openat",
            Self::UnlinkAt => "unlinkat",
            Self::Chmod => "chmod",
            Self::Fchmod => "fchmod",
            Self::Rename => "rename",
            Self::Link => "link",
            Self::Symlink => "symlink",
            Self::ReadLink => "readlink",
            Self::ReadDir => "getdirentries64",
            Self::FindFirst => "find_first",
            Self::FindNext => "find_next",
            Self::FindClose => "find_close",
            Self::CreateHardLink => "create_hard_link",
            Self::GetOsfHandle => "get_osfhandle",
            Self::FinalPathNameByHandle => "final_path_name_by_handle",
            Self::SetFileTime => "set_file_time",
            Self::LockFileEx => "lock_file_ex",
            Self::UnlockFile => "unlock_file",
            Self::GetLastError => "get_last_error",
            Self::Stat => "stat",
            Self::FStat => "fstat",
            Self::LStat => "lstat",
            Self::Realpath => "realpath",
            Self::SetLen => "ftruncate",
            Self::SetFileTimes => "futimens",
            Self::Sync => "fsync",
            Self::Dup => "dup",
            Self::Flock => "flock",
            Self::Chown => "chown",
            Self::LChown => "lchown",
            Self::Fchown => "fchown",
            Self::OpenCreate => "open_create",
            Self::ReadErrno => "read_errno",
            Self::RoundNearest => "round_nearest",
            Self::SquareRoot => "square_root",
            Self::Hypotenuse => "hypotenuse",
            Self::FusedMultiplyAdd => "fused_multiply_add",
            Self::GetClass => "get_class",
            Self::RegisterSelector => "register_selector",
            Self::MsgSend => "send",
            Self::MsgSendScalar => "send_scalar",
            Self::MsgSendString => "send_string",
            Self::MsgSendRect => "send_rect",
            Self::MsgSendScalar4 => "send_scalar4",
            Self::MsgSendImageSize => "send_image_size",
            Self::MsgSendByteString => "send_byte_string",
            Self::PoolPush => "pool_push",
            Self::PoolPop => "pool_pop",
            Self::RectMaxX => "rect_max_x",
            Self::RectMaxY => "rect_max_y",
            Self::ColorSpaceRgb => "color_space_rgb",
            Self::BitmapContext => "bitmap_context",
            Self::BitmapContextImage => "bitmap_context_image",
            Self::ImageWidth => "image_width",
            Self::ContextRelease => "context_release",
            Self::ImageRelease => "image_release",
            Self::EventSourceKeyState => "event_source_key_state",
            Self::Sleep => "sleep",
            Self::SleepPoll => "sleep_poll",
            Self::TickCount => "tick_count",
            Self::MonotonicTicks => "monotonic_ticks",
            Self::MonotonicTicksPerSecond => "monotonic_ticks_per_second",
            Self::WallClockRaw => "wall_clock_raw",
            Self::WallClockUnitsPerSecond => "wall_clock_units_per_second",
            Self::WallClockEpochOffsetSeconds => "wall_clock_epoch_offset_seconds",
            Self::KeyState => "key_state",
            Self::DcCreate => "dc_create",
            Self::GetDc => "get_dc",
            Self::WindowCreate => "window_create",
            Self::Blit => "blit",
            Self::MsgPeek => "msg_peek",
            Self::MsgTranslate => "msg_translate",
            Self::MsgDispatch => "msg_dispatch",
            Self::IsWindow => "is_window",
            Self::WindowDestroy => "window_destroy",
            Self::ForegroundWindow => "foreground_window",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternalBindingRow {
    pub target_name: std::sync::Arc<str>,
    pub trait_name: std::sync::Arc<str>,
    pub method: std::sync::Arc<str>,
    pub requirement_identity: std::sync::Arc<str>,
    pub provider_type: std::sync::Arc<str>,
    pub calling_applications: Vec<crate::BoundaryCallingApplication>,
    pub binding: ExternalBindingKind,
}

impl ExternalBindingRow {
    pub fn calling_application(
        &self,
        abi: &semantic_vocabulary::CallingAbiIdentity,
    ) -> Option<&crate::BoundaryCallingApplication> {
        let mut applications = self
            .calling_applications
            .iter()
            .filter(|application| &application.abi == abi);
        let application = applications.next()?;
        applications.next().is_none().then_some(application)
    }

    pub fn boundary_entry_plan(
        &self,
        abi: &semantic_vocabulary::CallingAbiIdentity,
    ) -> Option<&BoundaryEntryPlan> {
        self.calling_application(abi)
            .map(|application| application.plan.plan())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FunctionFieldLocation {
    pub selector: target::ForeignLocatorIdentityDigest,
    pub formal: u32,
    pub byte_offset: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExternalBindingKind {
    FunctionField(FunctionFieldLocation),
    Syscall { number: i64 },
    Import { locator: NormalizedForeignLocator },
    CompilerIntrinsic { machine: std::sync::Arc<str> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InterruptGateAddress {
    pub fragments: AuthoredBitFragments, // Covers all 64 address bits across scattered IDT descriptor fields.
    pub envelope_offset: u32,            // Lowest container byte offset touched by `fragments`.
    pub gate_byte_offset: u32, // 16-byte-aligned base offset of the IDT gate inside the table.
}

pub fn interrupt_gate_address(
    placements: &[LayoutPlacementReport],
    table_bytes: u32,
) -> Result<InterruptGateAddress, &'static str> {
    let mut fragments = Vec::with_capacity(placements.len());
    let mut covered = 0u64;
    let mut gate = None;
    for placement in placements {
        let LayoutPlacementReport::Bits {
            container,
            container_width,
            destination_lsb,
            source_lsb,
            width,
        } = *placement
        else {
            return Err("interrupt entry address must retain its scattered hardware fragments");
        };
        if width == 0
            || container_width == 0
            || container_width > 64
            || container_width % 8 != 0
            || destination_lsb
                .checked_add(width)
                .is_none_or(|end| end > container_width)
            || source_lsb.checked_add(width).is_none_or(|end| end > 64)
            || container
                .checked_add(container_width / 8)
                .is_none_or(|end| end > u64::from(table_bytes))
        {
            return Err("interrupt address fragment exceeds its source or table container");
        }
        for bit in 0..width {
            let source = source_lsb + bit;
            let flag = 1u64 << source;
            if covered & flag != 0 {
                return Err("interrupt address source bit is duplicated");
            }
            covered |= flag;
            // x86-64 16-byte IDT gate layout: offset bits 0..=15 sit at bit
            // 0..=15 of the descriptor, bits 16..=31 sit at bit 48..=63 (skipping
            // the 32-bit segment selector/IST/type-attr fields), and bits
            // 32..=63 sit at bit 64..=95.
            let hardware_bit = match source {
                0..=15 => source,
                _ => source + 32,
            };
            let physical = container
                .checked_mul(8)
                .and_then(|base| base.checked_add(destination_lsb + bit))
                .ok_or("interrupt address bit coordinate overflowed")?;
            let base = physical
                .checked_sub(hardware_bit)
                .ok_or("interrupt address fragment precedes its gate")?;
            if base % 128 != 0 || gate.is_some_and(|old| old != base) {
                return Err("private address fragments do not describe one aligned interrupt gate");
            }
            gate = Some(base);
        }
        fragments.push(AuthoredBitFragment {
            container_byte_offset: container,
            container_width_bits: container_width,
            destination_lsb,
            source_lsb,
            width,
        });
    }
    if covered != u64::MAX {
        return Err("interrupt address does not supply all 64 bits");
    }
    let gate_byte_offset = u32::try_from(gate.ok_or("interrupt address has no gate")? / 8)
        .map_err(|_| "interrupt gate offset exceeds native storage")?;
    if gate_byte_offset
        .checked_add(16)
        .is_none_or(|end| end > table_bytes)
    {
        return Err("interrupt gate exceeds the supplied table");
    }
    let fragments = AuthoredBitFragments::new(fragments);
    let envelope_offset = u32::try_from(
        fragments
            .byte_envelope()
            .ok_or("interrupt address has no container envelope")?
            .0,
    )
    .map_err(|_| "interrupt address envelope exceeds native storage")?;
    Ok(InterruptGateAddress {
        fragments,
        envelope_offset,
        gate_byte_offset,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn custom_name_interner_promotes_and_deduplicates_across_growth() {
        let mut interner = CustomNameInterner::new();
        let names: Vec<String> = (0..24)
            .map(|entry| format!("custom_host_op_{entry}"))
            .collect();

        for (expected, name) in names.iter().enumerate().take(CUSTOM_NAME_LINEAR_LIMIT) {
            let id = interner.intern(name);
            assert_eq!(id, expected as u32);
            assert!(interner.buckets.is_empty());
        }
        assert_eq!(interner.intern(&names[3]), 3);
        assert!(interner.buckets.is_empty());

        for (offset, name) in names.iter().enumerate().skip(CUSTOM_NAME_LINEAR_LIMIT) {
            let id = interner.intern(name);
            assert_eq!(id, offset as u32);
            assert!(!interner.buckets.is_empty());
            assert!(interner.buckets.len().is_power_of_two());
            assert!(interner.names.len() * 2 <= interner.buckets.len());
        }

        for (expected, name) in names.iter().enumerate() {
            assert_eq!(interner.lookup(name), Some(expected as u32));
            assert_eq!(interner.intern(name), expected as u32);
            assert_eq!(interner.names[expected], name.as_str());
        }
        assert_eq!(interner.lookup("missing_host_op"), None);
    }
}
