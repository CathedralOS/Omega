// Defines fixed-register contracts and assembles the labeled GDT/TSS
// verification, task-register commit, and IDT publication (`lidt`) byte streams.

use super::super::super::emit::assemble_labeled_stream;
use super::Error as FormError;
use super::descriptor::{Label, Step, activation, cpu_state_steps, emit};
use calling_conventions::MachineRegister;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct X86InstalledCpuStateRegisters {
    pub gdt: MachineRegister,  // Pointer to the expected GDT base (`rdi`).
    pub task: MachineRegister, // Pointer to the expected TSS base (`rsi`).
    pub descriptor_scratch: MachineRegister, // 10-byte scratch buffer for `sgdt` (`rcx`).
    pub result: MachineRegister, // Boolean status output (`rax`: 1 = valid, 0 = refused).
    pub scratch: [MachineRegister; 3], // Clobbered temporaries (`r9`, `r10`, `r11`).
}

impl X86InstalledCpuStateRegisters {
    pub const FIXED: Self = Self {
        gdt: MachineRegister::X86Rdi,
        task: MachineRegister::X86Rsi,
        descriptor_scratch: MachineRegister::X86Rcx,
        result: MachineRegister::X86Rax,
        scratch: [
            MachineRegister::X86R9,
            MachineRegister::X86R10,
            MachineRegister::X86R11,
        ],
    };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct X86InstalledCpuStateGeometry {
    pub gdt_bytes: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct X86InstalledTaskCommitRegisters {
    pub cpu: X86InstalledCpuStateRegisters,
    pub selector_scratch: MachineRegister,
    pub extent_scratch: MachineRegister,
}

impl X86InstalledTaskCommitRegisters {
    pub const FIXED: Self = Self {
        cpu: X86InstalledCpuStateRegisters::FIXED,
        selector_scratch: MachineRegister::X86Rdx,
        extent_scratch: MachineRegister::X86R8,
    };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct X86InstalledTablePublicationRegisters {
    pub table: MachineRegister, // Pointer to the IDT table base (`rdi`).
    pub descriptor_scratch: MachineRegister, // 10-byte scratch buffer written with limit+base for `lidt` (`rcx`).
    pub scratch: MachineRegister,            // Temporary holding the 16-bit IDT limit (`rax`).
}

impl X86InstalledTablePublicationRegisters {
    pub const FIXED: Self = Self {
        table: MachineRegister::X86Rdi,
        descriptor_scratch: MachineRegister::X86Rcx,
        scratch: MachineRegister::X86Rax,
    };
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum X86InstalledTableEncodingError {
    UnsupportedRegisters,
    InvalidGdtExtent,
    InvalidIdtExtent,
    Encoding(FormError),
    ReplayMismatch,
}

impl std::fmt::Display for X86InstalledTableEncodingError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnsupportedRegisters => formatter.write_str("installed table operand registers differ from the explicit fixed-register contract"),
            Self::InvalidGdtExtent => formatter.write_str("GDT extent must contain whole eight-byte entries and fit its 16-bit limit"),
            Self::InvalidIdtExtent => formatter.write_str("IDT extent must contain 1 through 256 complete 16-byte gates"),
            Self::Encoding(error) => write!(formatter, "installed table instruction encoding failed: {error}"),
            Self::ReplayMismatch => formatter.write_str("installed table bytes differ from the retained operand and geometry checks"),
        }
    }
}
impl std::error::Error for X86InstalledTableEncodingError {}
type Err = X86InstalledTableEncodingError;

fn check_gdt(geometry: X86InstalledCpuStateGeometry) -> Result<(), Err> {
    if !(8..=65_536).contains(&geometry.gdt_bytes) || !geometry.gdt_bytes.is_multiple_of(8) {
        return Err(Err::InvalidGdtExtent);
    }
    Ok(())
}

fn cpu_stream(
    registers: X86InstalledCpuStateRegisters,
    geometry: X86InstalledCpuStateGeometry,
    keep_sel: bool,
) -> Result<Vec<(Option<Label>, Step)>, Err> {
    if registers != X86InstalledCpuStateRegisters::FIXED {
        return Err(Err::UnsupportedRegisters);
    }
    check_gdt(geometry)?;
    Ok(cpu_state_steps(geometry.gdt_bytes, keep_sel))
}

fn commit_stream(
    registers: X86InstalledTaskCommitRegisters,
    geometry: X86InstalledCpuStateGeometry,
) -> Result<Vec<(Option<Label>, Step)>, Err> {
    if registers != X86InstalledTaskCommitRegisters::FIXED {
        return Err(Err::UnsupportedRegisters);
    }
    let mut stream = cpu_stream(registers.cpu, geometry, true)?;
    // Strip the trailing 4-step boolean epilogue (`Imm(1), Br(Done), Refused: Imm(0), Done: End`)
    // so a passing CPU-state check falls directly into clearing the TSS Busy bit and `ltr`.
    stream.truncate(stream.len() - 4);
    stream.extend([
        (None, Step::ClearBusy),
        (None, Step::Imm(8, geometry.gdt_bytes)),
    ]);
    let remap = |label| match label {
        Label::Refused => Label::ActRefused,
        Label::Done => Label::ActDone,
        other @ Label::Resumed | other @ Label::ActRefused | other @ Label::ActDone => other,
    };
    for (lbl, step) in activation() {
        let step = match step {
            Step::Br(condition, label) => Step::Br(condition, remap(label)),
            other @ Step::Cs
            | other @ Step::Flags
            | other @ Step::Sgdt
            | other @ Step::WriteLimit
            | other @ Step::WriteBase
            | other @ Step::Lidt
            | other @ Step::ClearBusy
            | other @ Step::Stop
            | other @ Step::Selector(_)
            | other @ Step::Load { .. }
            | other @ Step::Mov(..)
            | other @ Step::Imm(..)
            | other @ Step::Bin(..)
            | other @ Step::ImmOp(..)
            | other @ Step::Shift(..)
            | other @ Step::ReadCr4
            | other @ Step::Rdmsr
            | other @ Step::Wrmsr
            | other @ Step::LoadSeg(..)
            | other @ Step::ReadSeg(..)
            | other @ Step::Push(_)
            | other @ Step::Cont(..)
            | other @ Step::Retf
            | other @ Step::Nop
            | other @ Step::Ltr
            | other @ Step::Str(_)
            | other @ Step::End => other,
        };
        stream.push((lbl.map(remap), step));
    }
    stream.extend([
        (None, Step::ImmOp(7, 0, 0)),
        (None, Step::Br(0x85, Label::Done)),
        (None, Step::Stop),
        (Some(Label::Refused), Step::Stop),
        (Some(Label::Done), Step::End),
    ]);
    Ok(stream)
}

fn pub_stream(
    registers: X86InstalledTablePublicationRegisters,
    table_bytes: u32,
) -> Result<Vec<(Option<Label>, Step)>, Err> {
    if registers != X86InstalledTablePublicationRegisters::FIXED {
        return Err(Err::UnsupportedRegisters);
    }
    if !(16..=4096).contains(&table_bytes) || !table_bytes.is_multiple_of(16) {
        return Err(Err::InvalidIdtExtent);
    }
    Ok(vec![
        (None, Step::Imm(0, table_bytes - 1)),
        (None, Step::WriteLimit),
        (None, Step::WriteBase),
        (None, Step::Lidt),
    ])
}

pub fn encode_x86_64_installed_cpu_state_check(
    registers: X86InstalledCpuStateRegisters,
    geometry: X86InstalledCpuStateGeometry,
) -> Result<Vec<u8>, Err> {
    assemble_labeled_stream(&cpu_stream(registers, geometry, false)?, emit).map_err(Err::Encoding)
}
pub fn encode_x86_64_installed_task_commit(
    registers: X86InstalledTaskCommitRegisters,
    geometry: X86InstalledCpuStateGeometry,
) -> Result<Vec<u8>, Err> {
    assemble_labeled_stream(&commit_stream(registers, geometry)?, emit).map_err(Err::Encoding)
}
pub fn encode_x86_64_installed_table_publication(
    registers: X86InstalledTablePublicationRegisters,
    table_bytes: u32,
) -> Result<Vec<u8>, Err> {
    assemble_labeled_stream(&pub_stream(registers, table_bytes)?, emit).map_err(Err::Encoding)
}
