// Root `FinalImage` aggregate and per-function unwind record shared across all container emitters.

use arena::Handle;
use target::NativeTarget;

use crate::final_image::{
    FinalDataRegion, FinalExecutableRegion, FinalImageMemory, FinalImageRelocationTable,
    FinalImageSymbolHandle, FinalImageSymbolTable,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FinalImage {
    pub target: NativeTarget,
    pub memory: FinalImageMemory<crate::SectionBytes>,
    pub import_program: machine_code::import_code::EncodedImportProgram, // Closed encoded import stubs; target must match `self.target`.
    pub symbol_table: FinalImageSymbolTable,
    pub relocation_table: FinalImageRelocationTable,
    pub executable_regions: Vec<FinalExecutableRegion>, // Non-overlapping `.text` regions; container writers may append import thunks.
    pub data_regions: Vec<FinalDataRegion>, // Non-overlapping initialized `.data` regions.
    /// Frames of compiled functions, keyed by their defining text symbol.
    pub function_unwinds: Vec<FinalFunctionUnwind>,
}

/// The frame one text function establishes. Container writers that need
/// unwind records (PE `.pdata`/`.xdata`) place them from this.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FinalFunctionUnwind {
    pub symbol: FinalImageSymbolHandle,
    pub frame: calling_conventions::frame_unwind::FunctionFrameUnwind,
}

impl Default for FinalImage {
    fn default() -> Self {
        Self::with_capacity(
            NativeTarget::host(),
            FinalImageMemory::default(),
            Handle::invalid(),
            0,
            0,
            0,
        )
    }
}

impl FinalImage {
    pub fn with_capacity(
        target: NativeTarget,
        memory: FinalImageMemory,
        entry_symbol: FinalImageSymbolHandle,
        symbol_capacity: usize,
        import_capacity: usize,
        relocation_capacity: usize,
    ) -> Self {
        Self::with_sections(
            target,
            FinalImageMemory {
                text: memory.text.into(),
                data: memory.data.into(),
                bss_size: memory.bss_size,
                bss_alignment: memory.bss_alignment,
            },
            entry_symbol,
            symbol_capacity,
            import_capacity,
            relocation_capacity,
        )
    }

    pub(crate) fn with_sections(
        target: NativeTarget,
        memory: FinalImageMemory<crate::SectionBytes>,
        entry_symbol: FinalImageSymbolHandle,
        symbol_capacity: usize,
        import_capacity: usize,
        relocation_capacity: usize,
    ) -> Self {
        Self {
            target,
            memory,
            import_program: machine_code::import_code::EncodedImportProgram::empty(target),
            symbol_table: FinalImageSymbolTable::with_capacity(
                entry_symbol,
                symbol_capacity,
                import_capacity,
            ),
            relocation_table: FinalImageRelocationTable::with_capacity(relocation_capacity),
            executable_regions: Vec::new(),
            data_regions: Vec::new(),
            function_unwinds: Vec::new(),
        }
    }
}
