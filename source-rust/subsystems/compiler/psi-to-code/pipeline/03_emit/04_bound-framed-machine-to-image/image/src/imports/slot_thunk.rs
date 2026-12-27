//! Mach-O and PE reach each import through one branch that loads a pointer slot
//! the loader fills. Both formats append the same encoded branch to `.text`,
//! patch it once layout fixes the slot address, and re-check it after
//! relocation, so those three steps live here; each format places its own slot.

use crate::{
    FinalExecutableRegion, FinalExecutableRegionOrigin, FinalImage, FinalImageSection,
    FinalImageSymbolHandle,
};
use calling_conventions::StateFootprintEvidence;
use diagnostics::Diagnostic;
use machine_code::import_code::{
    ImportOperand, ImportOperandKind as Kind, ImportOperandTarget as Target,
};
use target::Architecture;

/// The instruction set of a slot-branch import thunk.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlotThunkIsa {
    X86_64,
    Aarch64,
}

impl SlotThunkIsa {
    pub const fn try_of(architecture: Architecture) -> Option<Self> {
        match architecture {
            Architecture::X86_64 => Some(Self::X86_64),
            Architecture::Aarch64 => Some(Self::Aarch64),
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => None,
        }
    }

    pub const fn byte_count(self) -> usize {
        match self {
            Self::X86_64 => target_x86_64::import_thunk::X86_64_IMPORT_THUNK_BYTE_COUNT,
            Self::Aarch64 => target_aarch64::import_thunk::AARCH64_IMPORT_THUNK_BYTE_COUNT,
        }
    }

    pub const fn alignment(self) -> usize {
        match self {
            Self::X86_64 => 1,
            Self::Aarch64 => 4,
        }
    }

    const fn operands(self) -> &'static [ImportOperand] {
        const X86_64_OPERANDS: &[ImportOperand] = &[ImportOperand {
            offset: 2,
            kind: Kind::X86Relative32,
            target: Target::BindingSlot,
        }];
        const AARCH64_OPERANDS: &[ImportOperand] = &[
            ImportOperand {
                offset: 0,
                kind: Kind::Aarch64Page21,
                target: Target::BindingSlot,
            },
            ImportOperand {
                offset: 4,
                kind: Kind::Aarch64PageOffset12 { scale: 3 },
                target: Target::BindingSlot,
            },
        ];
        match self {
            Self::X86_64 => X86_64_OPERANDS,
            Self::Aarch64 => AARCH64_OPERANDS,
        }
    }

    pub fn footprint(self) -> StateFootprintEvidence {
        match self {
            Self::X86_64 => target_x86_64::import_thunk::x86_64_import_thunk_footprint(),
            Self::Aarch64 => target_aarch64::import_thunk::aarch64_import_thunk_footprint(),
        }
    }

    fn is_canonical(self, bytes: &[u8]) -> bool {
        match self {
            Self::X86_64 => {
                target_x86_64::import_thunk::decode_x86_64_import_thunk(bytes).is_some()
            }
            Self::Aarch64 => target_aarch64::import_thunk::decode_aarch64_import_thunk(bytes),
        }
    }

    fn patch(self, bytes: &mut [u8], thunk_address: u64, slot_address: u64) -> Result<(), &str> {
        match self {
            Self::X86_64 => target_x86_64::import_thunk::patch_x86_64_import_thunk(
                bytes,
                thunk_address,
                slot_address,
            ),
            Self::Aarch64 => target_aarch64::import_thunk::patch_aarch64_import_thunk(
                bytes,
                thunk_address,
                slot_address,
            ),
        }
    }
}

fn thunk_error(format: &str, symbol: &str, detail: &str) -> Diagnostic {
    Diagnostic::error(format!("{format} import thunk `{symbol}` {detail}"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
}

impl FinalImage {
    /// Shared libraries retain the original image on success and rejection.
    /// Slot installation only appends section bytes, binds import symbols and
    /// adds regions. Preserve those coordinates while the writer consumes the
    /// region inventories, without duplicating code, data or relocation tables.
    pub fn with_temporary_import_thunks<Output>(
        &mut self,
        emit: impl FnOnce(&mut Self) -> Result<Output, Diagnostic>,
    ) -> Result<Output, Diagnostic> {
        let text_len = self.memory.text.len();
        let data_len = self.memory.data.len();
        let executable_regions = self.executable_regions.clone();
        let data_regions = self.data_regions.clone();
        let mut bindings = Vec::with_capacity(self.symbol_table.imports.len());
        for (_, import) in self.symbol_table.imports.iter() {
            let handle = import.symbol_handle;
            if let Some(symbol) = self.symbol_table.symbol(handle) {
                bindings.push((handle, symbol.section, symbol.offset, symbol.size));
            }
        }
        let result = emit(self);
        self.memory.text.truncate(text_len);
        self.memory.data.truncate(data_len);
        self.executable_regions = executable_regions;
        self.data_regions = data_regions;
        for (handle, section, offset, size) in bindings {
            let symbol = self.symbol_table.symbols.get_mut(handle);
            symbol.section = section;
            symbol.offset = offset;
            symbol.size = size;
        }
        result
    }

    fn slot_thunk_range(
        &self,
        format: &str,
        symbol: &str,
        text_offset: usize,
    ) -> Result<std::ops::Range<usize>, Diagnostic> {
        let isa = SlotThunkIsa::try_of(self.target.architecture)
            .ok_or_else(|| thunk_error(format, symbol, "does not support native slot thunks"))?;
        if !text_offset.is_multiple_of(isa.alignment()) {
            return Err(thunk_error(
                format,
                symbol,
                "is not instruction-aligned in .text",
            ));
        }
        let end = text_offset
            .checked_add(isa.byte_count())
            .ok_or_else(|| thunk_error(format, symbol, "range overflows"))?;
        if end > self.memory.text.len() {
            return Err(thunk_error(format, symbol, "is out of final .text bounds"));
        }
        Ok(text_offset..end)
    }

    /// Append the encoded thunk of the import `symbol_handle` to `.text`, move
    /// its symbol onto it and record its executable region. Returns its offset.
    pub fn install_slot_thunk(
        &mut self,
        format: &str,
        symbol_handle: FinalImageSymbolHandle,
    ) -> Result<usize, Diagnostic> {
        let symbol_name = self.symbol_table.symbols.get(symbol_handle).name.as_ref();
        let isa = SlotThunkIsa::try_of(self.target.architecture).ok_or_else(|| {
            thunk_error(format, symbol_name, "does not support native slot thunks")
        })?;
        let text_offset = self.memory.text.len();
        if !text_offset.is_multiple_of(isa.alignment()) {
            return Err(thunk_error(
                format,
                symbol_name,
                "is not instruction-aligned in .text",
            ));
        }
        let byte_count = isa.byte_count();
        let body = self.encoded_import_body(symbol_handle)?;
        if body.bytes.len() != byte_count || body.operands.as_slice() != isa.operands() {
            return Err(Diagnostic::error(format!(
                "{format} import body has a different encoded operand contract"
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
        let footprint = body.resources.effects.footprint().clone();
        // Copy the encoded stub onto the stack to release the immutable borrow
        // of `self.import_program` before mutating `self.memory.text`; x86-64
        // (6 bytes) and AArch64 (12 bytes) slot thunks always fit in 16 bytes.
        let mut stack_bytes = [0u8; 16];
        stack_bytes[..byte_count].copy_from_slice(&body.bytes);
        self.memory
            .text
            .extend_from_slice(&stack_bytes[..byte_count]);

        let symbol = self.symbol_table.symbols.get_mut(symbol_handle);
        symbol.section = FinalImageSection::Text;
        symbol.offset = text_offset;
        symbol.size = byte_count;
        let symbol = symbol.name.clone();

        self.executable_regions.push(FinalExecutableRegion {
            origin: FinalExecutableRegionOrigin::ImportThunk,
            section_offset: text_offset,
            byte_count: isa.byte_count(),
            symbol,
            footprint: Some(footprint),
            entry_effects: None,
        });
        Ok(text_offset)
    }

    /// Point the installed thunk at `text_offset` at the slot at `slot_address`.
    pub fn patch_slot_thunk(
        &mut self,
        format: &str,
        symbol: &str,
        text_offset: usize,
        thunk_address: u64,
        slot_address: u64,
    ) -> Result<(), Diagnostic> {
        let isa = SlotThunkIsa::try_of(self.target.architecture)
            .ok_or_else(|| thunk_error(format, symbol, "does not support native slot thunks"))?;
        let range = self.slot_thunk_range(format, symbol, text_offset)?;
        isa.patch(&mut self.memory.text[range], thunk_address, slot_address)
            .map_err(|reason| thunk_error(format, symbol, reason))
    }

    /// Check that the thunk at `text_offset` kept its canonical branch through
    /// relocation and that its region still claims the branch's footprint.
    pub fn validate_slot_thunk(
        &self,
        format: &str,
        symbol: &str,
        text_offset: usize,
    ) -> Result<(), Diagnostic> {
        self.validate_slot_thunk_in_bytes(format, symbol, &self.memory.text, text_offset)
    }

    /// Check that the thunk at `text_offset` in `text_bytes` kept its canonical
    /// branch through relocation and that its region still claims the branch's footprint.
    pub fn validate_slot_thunk_in_bytes(
        &self,
        format: &str,
        symbol: &str,
        text_bytes: &[u8],
        text_offset: usize,
    ) -> Result<(), Diagnostic> {
        let isa = SlotThunkIsa::try_of(self.target.architecture)
            .ok_or_else(|| thunk_error(format, symbol, "does not support native slot thunks"))?;
        let byte_count = isa.byte_count();
        let end = text_offset
            .checked_add(byte_count)
            .filter(|&end| end <= text_bytes.len())
            .ok_or_else(|| thunk_error(format, symbol, "exceeds .text"))?;
        if !isa.is_canonical(&text_bytes[text_offset..end]) {
            return Err(thunk_error(
                format,
                symbol,
                "does not match the ISA's canonical slot branch",
            ));
        }
        let matches = |region: &&FinalExecutableRegion| {
            region.origin == FinalExecutableRegionOrigin::ImportThunk
                && region.section_offset == text_offset
                && region.byte_count == byte_count
                && region.symbol.as_ref() == symbol
        };
        // Binary-search when `executable_regions` is sorted by offset, then
        // fall back to a reverse scan because freshly installed thunks sit at
        // the tail even if the vector has not been sorted yet.
        let probe = self
            .executable_regions
            .partition_point(|region| region.section_offset < text_offset);
        let region = self.executable_regions[probe..]
            .iter()
            .take_while(|region| region.section_offset == text_offset)
            .find(matches)
            .or_else(|| self.executable_regions.iter().rev().find(matches))
            .ok_or_else(|| {
                thunk_error(format, symbol, "is missing its executable-region record")
            })?;
        if region.footprint.as_ref() != Some(&isa.footprint()) {
            return Err(thunk_error(
                format,
                symbol,
                "effects differ from the encoded program",
            ));
        }
        Ok(())
    }
}
