// Independently decodes a finished PE image's exception directory back into `PeFunctionFrame` records for frame-layout validation.

use calling_conventions::MachineRegister;

/// One function's frame as its unwind records describe it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PeFunctionFrame {
    pub begin_rva: u32,
    pub end_rva: u32,
    /// Bytes the unwinder adds back to the stack pointer.
    pub frame_bytes: u64,
    /// Registers the unwinder reloads, with their offset above the
    /// post-prologue stack pointer, in ascending register order.
    pub saved: Vec<(MachineRegister, u64)>,
    /// ARM64 epilogue starts, function-relative. Empty on x64.
    pub epilogue_offsets: Vec<u32>,
}

pub fn read_pe_function_frames(image: &[u8]) -> Result<Vec<PeFunctionFrame>, String> {
    let pe = PeView::parse(image)?;
    let (directory_rva, directory_size) = pe.directory(3)?;
    if directory_size == 0 {
        return Ok(Vec::new());
    }
    match pe.machine {
        0x8664 => read_x64(&pe, directory_rva, directory_size),
        0xaa64 => read_arm64(&pe, directory_rva, directory_size),
        machine => Err(format!(
            "unwind records for machine {machine:#x} are unknown"
        )),
    }
}

struct PeView<'a> {
    bytes: &'a [u8],
    machine: u16,
    optional_header: usize, // File offset of the PE32+ optional header.
    optional_size: usize,
    number_of_rva_and_sizes: u32,
    sections: Vec<(u32, u32, usize, usize)>, // `(virtual_address, virtual_size, raw_pointer, raw_size)` per section.
}

impl<'a> PeView<'a> {
    fn parse(bytes: &'a [u8]) -> Result<Self, String> {
        let u16_at = |offset: usize| read_u16(bytes, offset);
        let u32_at = |offset: usize| read_u32(bytes, offset);
        let pe = u32_at(0x3c)? as usize;
        let pe_sig_end = pe
            .checked_add(4)
            .ok_or_else(|| "PE header offset overflows".to_owned())?;
        if bytes.get(pe..pe_sig_end) != Some(b"PE\0\0") {
            return Err("image has no PE signature".into());
        }
        let machine = u16_at(pe_sig_end)?;
        let section_count = usize::from(u16_at(
            pe.checked_add(6)
                .ok_or_else(|| "PE section count offset overflows".to_owned())?,
        )?);
        let optional_size =
            usize::from(u16_at(pe.checked_add(20).ok_or_else(|| {
                "PE optional header size offset overflows".to_owned()
            })?)?);
        if optional_size < 112 {
            return Err("PE optional header is smaller than PE32+ header".into());
        }
        let optional_header = pe
            .checked_add(24)
            .ok_or_else(|| "PE optional header offset overflows".to_owned())?;
        if u16_at(optional_header)? != 0x020b {
            return Err("image optional header is not PE32+".into());
        }
        let number_of_rva_and_sizes = u32_at(
            optional_header
                .checked_add(108)
                .ok_or_else(|| "PE NumberOfRvaAndSizes offset overflows".to_owned())?,
        )?;
        let section_table = optional_header
            .checked_add(optional_size)
            .ok_or_else(|| "PE section table offset overflows".to_owned())?;
        let mut sections = Vec::with_capacity(section_count.min(bytes.len() / 40));
        for index in 0..section_count {
            let header = index
                .checked_mul(40)
                .and_then(|delta| section_table.checked_add(delta))
                .ok_or_else(|| "PE section header offset overflows".to_owned())?;
            let address = u32_at(
                header
                    .checked_add(12)
                    .ok_or_else(|| "PE section header overflows".to_owned())?,
            )?;
            let virtual_size = u32_at(
                header
                    .checked_add(8)
                    .ok_or_else(|| "PE section header overflows".to_owned())?,
            )?;
            let raw = u32_at(
                header
                    .checked_add(20)
                    .ok_or_else(|| "PE section header overflows".to_owned())?,
            )? as usize;
            let raw_size = u32_at(
                header
                    .checked_add(16)
                    .ok_or_else(|| "PE section header overflows".to_owned())?,
            )? as usize;
            if raw_size > 0
                && raw
                    .checked_add(raw_size)
                    .is_none_or(|end| end > bytes.len())
            {
                return Err(format!(
                    "PE section {index} raw range {raw:#x}+{raw_size:#x} runs past image end"
                ));
            }
            sections.push((address, virtual_size, raw, raw_size));
        }
        Ok(Self {
            bytes,
            machine,
            optional_header,
            optional_size,
            number_of_rva_and_sizes,
            sections,
        })
    }

    fn directory(&self, index: usize) -> Result<(u32, u32), String> {
        if index >= self.number_of_rva_and_sizes as usize {
            return Err(format!(
                "PE optional header omits data directory {index} (NumberOfRvaAndSizes = {})",
                self.number_of_rva_and_sizes
            ));
        }
        let directory_end = index
            .checked_add(1)
            .and_then(|next| next.checked_mul(8))
            .and_then(|bytes| 112usize.checked_add(bytes))
            .ok_or_else(|| "PE data directory offset overflows".to_owned())?;
        if directory_end > self.optional_size {
            return Err(format!(
                "PE optional header size {} does not contain data directory {index}",
                self.optional_size
            ));
        }
        let entry = index
            .checked_mul(8)
            .and_then(|delta| self.optional_header.checked_add(112)?.checked_add(delta))
            .ok_or_else(|| "PE data directory offset overflows".to_owned())?;
        let size_offset = entry
            .checked_add(4)
            .ok_or_else(|| "PE data directory size offset overflows".to_owned())?;
        Ok((
            read_u32(self.bytes, entry)?,
            read_u32(self.bytes, size_offset)?,
        ))
    }

    /// The file bytes backing `length` bytes at `rva`, inside one section.
    fn at(&self, rva: u32, length: usize) -> Result<&'a [u8], String> {
        for &(address, virtual_size, raw, raw_size) in &self.sections {
            let Some(offset) = rva.checked_sub(address) else {
                continue;
            };
            let offset = offset as usize;
            let Some(section_end) = offset.checked_add(length) else {
                continue;
            };
            if section_end <= virtual_size as usize
                && section_end <= raw_size
                && let Some(file_start) = raw.checked_add(offset)
                && let Some(file_end) = file_start.checked_add(length)
                && let Some(slice) = self.bytes.get(file_start..file_end)
            {
                return Ok(slice);
            }
        }
        Err(format!("RVA {rva:#x}+{length} is outside every section"))
    }

    fn u32_at(&self, rva: u32) -> Result<u32, String> {
        read_u32(self.at(rva, 4)?, 0)
    }
}

fn read_u16(bytes: &[u8], offset: usize) -> Result<u16, String> {
    let end = offset
        .checked_add(2)
        .ok_or_else(|| format!("read past the image at {offset:#x}"))?;
    bytes
        .get(offset..end)
        .map(|word| u16::from_le_bytes([word[0], word[1]]))
        .ok_or_else(|| format!("read past the image at {offset:#x}"))
}

fn read_u32(bytes: &[u8], offset: usize) -> Result<u32, String> {
    let end = offset
        .checked_add(4)
        .ok_or_else(|| format!("read past the image at {offset:#x}"))?;
    bytes
        .get(offset..end)
        .map(|word| u32::from_le_bytes([word[0], word[1], word[2], word[3]]))
        .ok_or_else(|| format!("read past the image at {offset:#x}"))
}

fn sorted_rows(
    pe: &PeView<'_>,
    rva: u32,
    size: u32,
    row_size: u32,
) -> Result<Vec<(u32, u32)>, String> {
    if !size.is_multiple_of(row_size) {
        return Err("exception directory is not a whole number of rows".into());
    }
    let mut rows = Vec::with_capacity((size / row_size) as usize);
    for index in 0..size / row_size {
        let row = index
            .checked_mul(row_size)
            .and_then(|delta| rva.checked_add(delta))
            .ok_or_else(|| "exception directory row RVA overflows".to_owned())?;
        rows.push((row, pe.u32_at(row)?));
    }
    if rows.windows(2).any(|pair| pair[0].1 >= pair[1].1) {
        return Err("exception directory rows are not sorted by function start".into());
    }
    Ok(rows)
}

fn read_x64(pe: &PeView<'_>, rva: u32, size: u32) -> Result<Vec<PeFunctionFrame>, String> {
    let mut frames: Vec<PeFunctionFrame> = Vec::with_capacity((size / 12) as usize);
    let mut previous_end = 0;
    let mut previous_row: Option<(u32, u32, u32)> = None;
    for (row, begin) in sorted_rows(pe, rva, size, 12)? {
        let end_rva = row
            .checked_add(4)
            .ok_or_else(|| format!("x64 row at {begin:#x} overflows RVA"))?;
        let info_rva = row
            .checked_add(8)
            .ok_or_else(|| format!("x64 row at {begin:#x} overflows RVA"))?;
        let end = pe.u32_at(end_rva)?;
        let info = pe.u32_at(info_rva)?;
        if end <= begin || begin < previous_end {
            return Err(format!("x64 row at {begin:#x} is empty or overlaps"));
        }
        previous_end = end;
        let decoded = decode_x64_info(pe, info)?;
        match decoded.parent {
            None => frames.push(PeFunctionFrame {
                begin_rva: begin,
                end_rva: end,
                frame_bytes: decoded.frame_bytes,
                saved: decoded.saved,
                epilogue_offsets: Vec::new(),
            }),
            Some((parent_begin, parent_end, parent_info)) => {
                // A chained row continues the exact immediately preceding
                // RUNTIME_FUNCTION row of the same function.
                let function = frames
                    .last_mut()
                    .filter(|function| {
                        previous_row == Some((parent_begin, parent_end, parent_info))
                            && function.end_rva == parent_end
                            && parent_end == begin
                            && function.begin_rva <= parent_begin
                    })
                    .ok_or_else(|| {
                        format!("x64 chained row at {begin:#x} has no adjacent parent")
                    })?;
                function.end_rva = end;
                function.frame_bytes = function
                    .frame_bytes
                    .checked_add(decoded.frame_bytes)
                    .ok_or_else(|| format!("x64 chained row at {begin:#x} overflows frame size"))?;
                // Later chained rows subtract more stack after parent saves,
                // shifting every parent saved-register offset above post-prologue RSP.
                for (_, offset) in &mut function.saved {
                    *offset = offset.checked_add(decoded.frame_bytes).ok_or_else(|| {
                        format!("x64 chained row at {begin:#x} overflows saved register offset")
                    })?;
                }
                function.saved.extend(decoded.saved);
            }
        }
        previous_row = Some((begin, end, info));
    }
    for frame in &mut frames {
        if sort_and_has_duplicate_register(&mut frame.saved) {
            return Err(format!(
                "x64 function at {:#x} restores one register twice",
                frame.begin_rva
            ));
        }
    }
    Ok(frames)
}

fn sort_and_has_duplicate_register(saved: &mut [(MachineRegister, u64)]) -> bool {
    if saved.len() <= 1 {
        return false;
    }
    let mut unsorted = false;
    for pair in saved.windows(2) {
        if pair[0].0 == pair[1].0 {
            return true;
        }
        if pair[0] > pair[1] {
            unsorted = true;
            break;
        }
    }
    if unsorted {
        saved.sort_unstable();
        return saved.windows(2).any(|pair| pair[0].0 == pair[1].0);
    }
    false
}

struct X64Info {
    frame_bytes: u64,
    saved: Vec<(MachineRegister, u64)>,
    parent: Option<(u32, u32, u32)>,
}

fn decode_x64_info(pe: &PeView<'_>, info: u32) -> Result<X64Info, String> {
    let header = pe.at(info, 4)?;
    let (version, flags) = (header[0] & 7, header[0] >> 3);
    let prolog = header[1];
    let count = usize::from(header[2]);
    if version != 1 || header[3] != 0 || flags & !4 != 0 {
        return Err(format!(
            "x64 UNWIND_INFO at {info:#x} has an unexpected header"
        ));
    }
    let slots_rva = info
        .checked_add(4)
        .ok_or_else(|| format!("x64 UNWIND_INFO at {info:#x} overflows RVA"))?;
    let slots_bytes = pe.at(slots_rva, 2 * count)?;
    let slot =
        |index: usize| u16::from_le_bytes([slots_bytes[2 * index], slots_bytes[2 * index + 1]]);
    let mut frame_bytes = 0_u64;
    let mut saved = Vec::new();
    let mut index = 0;
    let mut previous_offset = u8::MAX;
    while index < count {
        let code = slot(index);
        let offset = code as u8;
        let (operation, operand) = ((code >> 8) as u8 & 15, (code >> 12) as u8);
        if offset > prolog || offset > previous_offset {
            return Err(format!(
                "x64 unwind code at {info:#x} is out of prologue order"
            ));
        }
        previous_offset = offset;
        let extra = |slots: usize| -> Result<u32, String> {
            if index + slots >= count {
                return Err("x64 unwind code runs past its slots".into());
            }
            Ok(if slots == 1 {
                u32::from(slot(index + 1))
            } else {
                u32::from(slot(index + 1)) | u32::from(slot(index + 2)) << 16
            })
        };
        let add_frame = |current: u64, delta: u64| -> Result<u64, String> {
            current
                .checked_add(delta)
                .ok_or_else(|| format!("x64 unwind frame size at {info:#x} overflows"))
        };
        index += match operation {
            0 => {
                saved.push((x64_register(operand)?, frame_bytes));
                frame_bytes = add_frame(frame_bytes, 8)?;
                1
            }
            2 => {
                frame_bytes = add_frame(frame_bytes, u64::from(operand) * 8 + 8)?;
                1
            }
            1 if operand == 0 => {
                frame_bytes = add_frame(frame_bytes, u64::from(extra(1)?) * 8)?;
                2
            }
            1 if operand == 1 => {
                frame_bytes = add_frame(frame_bytes, u64::from(extra(2)?))?;
                3
            }
            4 => {
                let offset = add_frame(frame_bytes, u64::from(extra(1)?) * 8)?;
                saved.push((x64_register(operand)?, offset));
                2
            }
            5 => {
                let offset = add_frame(frame_bytes, u64::from(extra(2)?))?;
                saved.push((x64_register(operand)?, offset));
                3
            }
            8 => {
                let offset = add_frame(frame_bytes, u64::from(extra(1)?) * 16)?;
                saved.push((MachineRegister::X86Xmm(operand), offset));
                2
            }
            9 => {
                let offset = add_frame(frame_bytes, u64::from(extra(2)?))?;
                saved.push((MachineRegister::X86Xmm(operand), offset));
                3
            }
            _ => return Err(format!("x64 unwind operation {operation} is not expected")),
        };
    }
    let parent = if flags & 4 != 0 {
        let parent_offset = 2_u32
            .checked_mul(count.next_multiple_of(2) as u32)
            .and_then(|bytes| slots_rva.checked_add(bytes))
            .ok_or_else(|| format!("x64 chained UNWIND_INFO at {info:#x} overflows RVA"))?;
        let parent_begin = pe.u32_at(parent_offset)?;
        let parent_end = pe.u32_at(
            parent_offset
                .checked_add(4)
                .ok_or_else(|| format!("x64 chained UNWIND_INFO at {info:#x} overflows RVA"))?,
        )?;
        let parent_info = pe.u32_at(
            parent_offset
                .checked_add(8)
                .ok_or_else(|| format!("x64 chained UNWIND_INFO at {info:#x} overflows RVA"))?,
        )?;
        if parent_begin >= parent_end {
            return Err(format!(
                "x64 chained UNWIND_INFO at {info:#x} has invalid parent range {parent_begin:#x}..{parent_end:#x}"
            ));
        }
        Some((parent_begin, parent_end, parent_info))
    } else {
        None
    };
    Ok(X64Info {
        frame_bytes,
        saved,
        parent,
    })
}

fn x64_register(number: u8) -> Result<MachineRegister, String> {
    use MachineRegister as R;
    Ok([
        R::X86Rax,
        R::X86Rcx,
        R::X86Rdx,
        R::X86Rbx,
        R::X86Rsp,
        R::X86Rbp,
        R::X86Rsi,
        R::X86Rdi,
        R::X86R8,
        R::X86R9,
        R::X86R10,
        R::X86R11,
        R::X86R12,
        R::X86R13,
        R::X86R14,
        R::X86R15,
    ]
    .get(usize::from(number))
    .copied()
    .filter(|register| *register != R::X86Rsp)
    .ok_or("x64 unwind code saves the stack pointer")?)
}

fn read_arm64(pe: &PeView<'_>, rva: u32, size: u32) -> Result<Vec<PeFunctionFrame>, String> {
    let mut frames: Vec<PeFunctionFrame> = Vec::with_capacity((size / 8) as usize);
    let mut previous_continuation = false;
    for (row, begin) in sorted_rows(pe, rva, size, 8)? {
        if begin & 3 != 0 {
            return Err(format!("ARM64 row at {begin:#x} is not 4-byte aligned"));
        }
        let data_rva = row
            .checked_add(4)
            .ok_or_else(|| format!("ARM64 row at {begin:#x} overflows RVA"))?;
        let data = pe.u32_at(data_rva)?;
        if data & 3 != 0 {
            return Err(format!("ARM64 row at {begin:#x} uses packed unwind data"));
        }
        let header = pe.u32_at(data)?;
        let length = (header & 0x3_ffff) * 4;
        if length == 0 || (header >> 18) & 3 != 0 || (header >> 20) & 3 != 0 {
            return Err(format!("ARM64 row at {begin:#x} has an unexpected header"));
        }
        let (mut epilogues, mut words) = ((header >> 22) & 31, (header >> 27) & 31);
        let mut cursor = data
            .checked_add(4)
            .ok_or_else(|| format!("ARM64 row at {begin:#x} overflows unwind data RVA"))?;
        if epilogues == 0 && words == 0 {
            let extension = pe.u32_at(cursor)?;
            if extension >> 24 != 0 {
                return Err(format!(
                    "ARM64 row at {begin:#x} sets reserved extended-header bits"
                ));
            }
            epilogues = extension & 0xffff;
            words = (extension >> 16) & 0xff;
            cursor = cursor
                .checked_add(4)
                .ok_or_else(|| format!("ARM64 row at {begin:#x} overflows unwind data RVA"))?;
        }
        let mut scopes = Vec::with_capacity(epilogues as usize);
        let mut previous_offset: Option<u32> = None;
        for _ in 0..epilogues {
            let scope = pe.u32_at(cursor)?;
            if (scope >> 18) & 0xf != 0 {
                return Err(format!(
                    "ARM64 epilogue scope at {begin:#x} sets reserved bits"
                ));
            }
            let offset = (scope & 0x3_ffff) * 4;
            if previous_offset.is_some_and(|previous| offset <= previous) {
                return Err(format!(
                    "ARM64 epilogue scopes at {begin:#x} are not strictly ascending"
                ));
            }
            previous_offset = Some(offset);
            scopes.push((offset, (scope >> 22) as usize));
            cursor = cursor.checked_add(4).ok_or_else(|| {
                format!("ARM64 epilogue scope at {begin:#x} overflows unwind data RVA")
            })?;
        }
        let codes = pe.at(cursor, 4 * words as usize)?;
        let end = begin
            .checked_add(length)
            .ok_or_else(|| format!("ARM64 row at {begin:#x} overflows end RVA"))?;
        if frames
            .last()
            .is_some_and(|previous| previous.end_rva > begin)
        {
            return Err(format!("ARM64 row at {begin:#x} overlaps its neighbor"));
        }
        // A leading end_c denotes a zero-length local prologue. Its
        // phantom codes unwind the frame in force throughout this row.
        let continuation = codes.first() == Some(&0xe5);
        let prologue = arm64_codes(codes, usize::from(continuation))?;
        let mut saved = prologue.saved;
        if sort_and_has_duplicate_register(&mut saved) {
            return Err(format!(
                "ARM64 function at {begin:#x} restores one register twice"
            ));
        }
        let mut epilogue_offsets = Vec::with_capacity(scopes.len());
        for (offset, index) in scopes {
            if offset >= length {
                return Err(format!(
                    "ARM64 epilogue at {offset:#x} lies outside its function"
                ));
            }
            // An epilogue undoes the same frame the prologue built.
            let mut epilogue = arm64_codes(codes, index)?;
            if !epilogue.saved.is_sorted() {
                epilogue.saved.sort_unstable();
            }
            if epilogue.frame_bytes != prologue.frame_bytes || epilogue.saved != saved {
                return Err(format!(
                    "ARM64 epilogue at {:#x} undoes a different frame than the prologue",
                    begin + offset
                ));
            }
            epilogue_offsets.push(offset);
        }
        let begin_rva = if continuation {
            let previous = frames.pop().ok_or("ARM64 continuation without a parent")?;
            check_continuation(
                &previous,
                begin,
                prologue.frame_bytes,
                &saved,
                previous_continuation,
            )?;
            for offset in &mut epilogue_offsets {
                *offset += begin - previous.begin_rva;
            }
            previous.begin_rva
        } else {
            begin
        };
        previous_continuation = continuation;
        frames.push(PeFunctionFrame {
            begin_rva,
            end_rva: end,
            frame_bytes: prologue.frame_bytes,
            saved,
            epilogue_offsets,
        });
    }
    Ok(frames)
}

// Adjacent fragments belong to one function. Each boundary preserves
// all earlier saves at the same addresses relative to the incoming SP.
// Only one instruction (a stack adjustment or a save) can take effect.
fn check_continuation(
    parent: &PeFunctionFrame,
    begin: u32,
    frame_bytes: u64,
    saved: &[(MachineRegister, u64)],
    parent_is_continuation: bool,
) -> Result<(), String> {
    if parent.end_rva != begin || !parent.epilogue_offsets.is_empty() {
        return Err(format!(
            "ARM64 continuation at {begin:#x} has no adjacent open parent"
        ));
    }
    let growth = frame_bytes
        .checked_sub(parent.frame_bytes)
        .ok_or_else(|| format!("ARM64 continuation at {begin:#x} shrinks its parent"))?;
    // The primary row already accounts for its last instruction. The first
    // phantom prologue must start with exactly that completed frame.
    if !parent_is_continuation && (growth != 0 || saved.len() != parent.saved.len()) {
        return Err(format!(
            "ARM64 continuation at {begin:#x} changes the completed prologue"
        ));
    }
    let allowed = if growth == 0 { 2 } else { 0 };
    if saved.len() > parent.saved.len() + allowed
        || parent
            .saved
            .iter()
            .any(|&(register, offset)| saved.binary_search(&(register, offset + growth)).is_err())
    {
        return Err(format!(
            "ARM64 continuation at {begin:#x} disagrees with parent saves"
        ));
    }
    Ok(())
}

struct Arm64Frame {
    frame_bytes: u64,
    saved: Vec<(MachineRegister, u64)>,
}

/// Undo codes from `start` to the next `end`, as the unwinder does from the body.
fn arm64_codes(codes: &[u8], start: usize) -> Result<Arm64Frame, String> {
    let mut frame_bytes = 0_u64;
    let mut saved = Vec::new();
    let mut index = start;
    loop {
        let byte = *codes.get(index).ok_or("ARM64 unwind codes have no end")?;
        let next = |count: usize| -> Result<&[u8], String> {
            index
                .checked_add(1)
                .and_then(|start| start.checked_add(count).map(|end| (start, end)))
                .and_then(|(start, end)| codes.get(start..end))
                .ok_or_else(|| "ARM64 unwind code runs past its words".to_owned())
        };
        index += match byte {
            0x00..=0x1f => {
                frame_bytes += u64::from(byte) * 16;
                1
            }
            0x40..=0x7f => {
                let offset = u64::from(byte & 63) * 8;
                saved.push((MachineRegister::Aarch64X(29), frame_bytes + offset));
                saved.push((MachineRegister::Aarch64X(30), frame_bytes + offset + 8));
                1
            }
            0xc0..=0xc7 => {
                let low = next(1)?[0];
                frame_bytes += (u64::from(byte & 7) << 8 | u64::from(low)) * 16;
                2
            }
            0xc8..=0xcb => {
                let low = next(1)?[0];
                let index = (byte & 3) << 2 | low >> 6;
                if index > 9 {
                    return Err(format!("ARM64 save_regp index {index} is out of range"));
                }
                let offset = u64::from(low & 63) * 8;
                let first = 19 + index;
                saved.push((MachineRegister::Aarch64X(first), frame_bytes + offset));
                saved.push((
                    MachineRegister::Aarch64X(first + 1),
                    frame_bytes + offset + 8,
                ));
                2
            }
            0xd0..=0xd3 | 0xdc..=0xdd => {
                let low = next(1)?[0];
                let offset = u64::from(low & 63) * 8;
                let register = if byte <= 0xd3 {
                    let reg_index = (byte & 3) << 2 | low >> 6;
                    if reg_index > 11 {
                        return Err(format!("ARM64 save_reg index {reg_index} is out of range"));
                    }
                    MachineRegister::Aarch64X(19 + reg_index)
                } else {
                    MachineRegister::Aarch64V(8 + ((byte & 1) << 2 | low >> 6))
                };
                saved.push((register, frame_bytes + offset));
                2
            }
            0xd6..=0xd7 => {
                let low = next(1)?[0];
                let index = (byte & 1) << 2 | low >> 6;
                if index > 5 {
                    return Err(format!("ARM64 save_lrpair index {index} is out of range"));
                }
                let offset = u64::from(low & 63) * 8;
                let first = 19 + 2 * index;
                saved.push((MachineRegister::Aarch64X(first), frame_bytes + offset));
                saved.push((MachineRegister::Aarch64X(30), frame_bytes + offset + 8));
                2
            }
            0xd8..=0xd9 => {
                let low = next(1)?[0];
                let index = (byte & 1) << 2 | low >> 6;
                if index > 6 {
                    return Err(format!("ARM64 save_fregp index {index} is out of range"));
                }
                let offset = u64::from(low & 63) * 8;
                let first = 8 + index;
                saved.push((MachineRegister::Aarch64V(first), frame_bytes + offset));
                saved.push((
                    MachineRegister::Aarch64V(first + 1),
                    frame_bytes + offset + 8,
                ));
                2
            }
            0xe0 => {
                let size = next(3)?;
                frame_bytes +=
                    (u64::from(size[0]) << 16 | u64::from(size[1]) << 8 | u64::from(size[2])) * 16;
                4
            }
            0xe3 => 1,
            0xe4 => break,
            _ => return Err(format!("ARM64 unwind code {byte:#04x} is not expected")),
        };
    }
    Ok(Arm64Frame { frame_bytes, saved })
}
