// Windows finds a function's frame through the exception directory (data
// directory 3): a sorted `.pdata` table of function ranges, each pointing at
// `.xdata` unwind information. Without a row, the unwinder treats the function
// as a leaf whose return address sits at the stack pointer, so exception
// dispatch and stack walks that reach an Omega frame read the wrong return
// address.
//
// We cover every compiled function that moves the stack pointer or saves
// a preserved register (`FinalImage::function_unwinds`), from the prologue and
// epilogue steps the frame protocol encoder recorded. Both tables live in
// `.rdata` after the import and export directories.

// x64 rows hold `UNWIND_INFO` version 1. Each prologue instruction that changes
// the frame gets an unwind code keyed by its end offset. `SizeOfProlog` and
// code offsets are one byte, so a prologue longer than 255 bytes (a large frame
// with many stack-commit probes) is split into consecutive rows; each later row
// is a chained `UNWIND_INFO` whose parent is the previous row. The unwinder
// recognizes `add rsp, N; ret` epilogues by their bytes, and the earlier
// register reloads leave the saved values in place, so x64 needs no epilogue
// description.
//
// ARM64 rows hold `.xdata` records. Omega's AArch64 prologue is `sub sp`, probe
// loads, then one `str` per saved register, which never matches the packed
// `.pdata` shapes (those save `x29, lr` pairs with `stp`), so every row uses
// unwind codes. ARM64 unwind codes count instructions: the unwinder skips the
// codes of prologue instructions that have not run yet. We therefore emit
// exactly one code per prologue instruction (`nop` for probes and address
// computations) and an epilogue scope for every return, whose codes follow the
// epilogue instructions in order. For prologues too large for a single record,
// additional rows describe the frame already in effect at each new boundary.

use calling_conventions::MachineRegister;
use calling_conventions::frame_unwind::{
    FrameProtocolEffect, FrameProtocolStep, FunctionFrameUnwind,
};
use diagnostics::Diagnostic;
use image::FinalImage;

use crate::bytes::write_u32;
use crate::constants::TEXT_RVA;
use crate::imports::PeIsa;
use image::align_to;

/// `.xdata` followed by the sorted `.pdata` table, ready to place at `base_rva`.
pub(crate) struct PeUnwindTables {
    pub(crate) bytes: Vec<u8>, // `.xdata` payload padded to 4 bytes, followed by `.pdata` rows.
    pub(crate) directory_offset: usize, // Byte offset of `.pdata` inside `bytes`.
    pub(crate) directory_size: usize, // Byte length of `.pdata` (0 when every function is frameless).
}

impl PeUnwindTables {
    pub(crate) const fn is_empty(&self) -> bool {
        self.directory_size == 0
    }
}

struct FunctionRange<'a> {
    begin: u32,
    end: u32,
    frame: &'a FunctionFrameUnwind,
}

pub(crate) fn build_unwind_tables(
    image: &FinalImage,
    isa: PeIsa,
    base_rva: u32,
) -> Result<PeUnwindTables, Diagnostic> {
    if image.function_unwinds.is_empty() {
        return Ok(PeUnwindTables {
            bytes: Vec::new(),
            directory_offset: 0,
            directory_size: 0,
        });
    }
    let mut functions = Vec::with_capacity(image.function_unwinds.len());
    for unwind in &image.function_unwinds {
        if unwind.frame.is_frameless() {
            continue;
        }
        if !image.symbol_table.symbols.is_valid(unwind.symbol) {
            return Err(crate::pe_error("PE unwind row names no image symbol"));
        }
        let symbol = image.symbol_table.symbols.get(unwind.symbol);
        if symbol.section != image::FinalImageSection::Text {
            return Err(crate::pe_error("PE unwind row names a non-text symbol"));
        }
        if symbol.size == 0
            || symbol
                .offset
                .checked_add(symbol.size)
                .is_none_or(|end| end > image.memory.text.len())
        {
            return Err(crate::pe_error("PE unwind row symbol span exceeds .text"));
        }
        let begin = rva(TEXT_RVA, symbol.offset)?;
        let end = rva(begin, symbol.size)?;
        functions.push(FunctionRange {
            begin,
            end,
            frame: &unwind.frame,
        });
    }
    if functions.len() > 1 {
        let mut unsorted = false;
        for pair in functions.windows(2) {
            if pair[0].begin > pair[1].begin {
                unsorted = true;
                break;
            }
            if pair[0].end > pair[1].begin || pair[0].begin == pair[1].begin {
                return Err(crate::pe_error("PE unwind rows overlap"));
            }
        }
        if unsorted {
            functions.sort_unstable_by_key(|function| function.begin);
            if functions
                .windows(2)
                .any(|pair| pair[0].end > pair[1].begin || pair[0].begin == pair[1].begin)
            {
                return Err(crate::pe_error("PE unwind rows overlap"));
            }
        }
    }

    let workers = image::worker_budget::current_workers();
    let (xdata, rows) = if functions.len() < 16 || workers <= 1 {
        encode_ranges(&functions, isa, base_rva)?
    } else {
        use image::worker_budget::prelude::*;
        let width = functions.len().div_ceil(workers);
        let chunks: Vec<_> = functions
            .par_chunks(width)
            .map(|ranges| encode_ranges(ranges, isa, base_rva))
            .collect();
        let mut xdata = Vec::with_capacity(functions.len() * 16);
        let mut rows = Vec::with_capacity(functions.len());
        // Rebase each chunk by the exact byte prefix, including parent RVAs
        // embedded in chained x64 records. Resolve failures in input order.
        for (ranges, chunk) in functions.chunks(width).zip(chunks) {
            let (mut bytes, mut records) = match chunk {
                Ok(encoded) => encoded,
                Err(error) => {
                    // An earlier row in this failing chunk can overflow only at its
                    // final RVA. Recover the exact serial diagnostic at that base.
                    append_ranges(ranges, isa, base_rva, &mut xdata, &mut rows)?;
                    return Err(error);
                }
            };
            let prefix = xdata.len();
            for record in &mut records {
                record.unwind = rva(record.unwind, prefix)?;
                if let Some(offset) = record.parent_offset {
                    let field = &mut bytes[offset..offset + 4];
                    let parent = u32::from_le_bytes(field[..].try_into().unwrap());
                    field.copy_from_slice(&rva(parent, prefix)?.to_le_bytes());
                }
            }
            xdata.append(&mut bytes);
            rows.append(&mut records);
        }
        (xdata, rows)
    };
    if rows.is_empty() {
        return Ok(PeUnwindTables {
            bytes: Vec::new(),
            directory_offset: 0,
            directory_size: 0,
        });
    }
    let directory_offset = align_to(xdata.len(), 4);
    let mut bytes = xdata;
    let pdata_row_bytes = if isa == PeIsa::X86_64 { 12 } else { 8 };
    bytes.reserve((directory_offset - bytes.len()) + rows.len() * pdata_row_bytes);
    bytes.resize(directory_offset, 0);
    for row in &rows {
        write_u32(&mut bytes, row.begin);
        if isa == PeIsa::X86_64 {
            write_u32(&mut bytes, row.end);
        }
        write_u32(&mut bytes, row.unwind);
    }
    let directory_size = bytes.len() - directory_offset;
    Ok(PeUnwindTables {
        bytes,
        directory_offset,
        directory_size,
    })
}

fn encode_ranges(
    functions: &[FunctionRange<'_>],
    isa: PeIsa,
    base_rva: u32,
) -> Result<(Vec<u8>, Vec<PdataRow>), Diagnostic> {
    let mut xdata = Vec::with_capacity(functions.len().saturating_mul(16));
    let mut rows = Vec::with_capacity(functions.len());
    append_ranges(functions, isa, base_rva, &mut xdata, &mut rows)?;
    Ok((xdata, rows))
}

fn append_ranges(
    functions: &[FunctionRange<'_>],
    isa: PeIsa,
    base_rva: u32,
    xdata: &mut Vec<u8>,
    rows: &mut Vec<PdataRow>,
) -> Result<(), Diagnostic> {
    match isa {
        PeIsa::X86_64 => {
            let mut slot_scratch = x64::X64SlotScratch::new();
            for function in functions {
                x64::append_rows(function, base_rva, xdata, rows, &mut slot_scratch)?;
            }
        }
        PeIsa::Aarch64 => {
            let mut code_scratch = arm64::Arm64CodeBuffer::new();
            for function in functions {
                arm64::append_rows(function, base_rva, xdata, rows, &mut code_scratch)?;
            }
        }
    }
    Ok(())
}

struct PdataRow {
    parent_offset: Option<usize>,
    begin: u32,  // Inclusive function (or chained region) start RVA.
    end: u32,    // Exclusive end RVA (omitted from 8-byte ARM64 `.pdata` rows).
    unwind: u32, // RVA of the `.xdata` unwind record.
}

fn rva(base: u32, offset: usize) -> Result<u32, Diagnostic> {
    u32::try_from(offset)
        .ok()
        .and_then(|offset| base.checked_add(offset))
        .ok_or_else(|| crate::pe_error("PE unwind address exceeds a 32-bit RVA"))
}

fn unrepresentable(what: &str) -> Diagnostic {
    crate::pe_error(format!("PE unwind codes cannot describe {what}"))
}

mod x64;

mod arm64;

#[cfg(test)]
mod tests;
