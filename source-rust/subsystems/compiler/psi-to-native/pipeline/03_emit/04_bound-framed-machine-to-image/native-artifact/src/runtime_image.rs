//! Read root machine layout descriptors from the completed image's initialized
//! data. Only validated addresses and extents enter the interpreter.

use semantic_vocabulary::MachineId;
struct RuntimeImageSections<'image> {
    text_address: u64,
    text: &'image [u8],
    data_address: u64,
    data: &'image [u8],
}

#[derive(Debug)]
pub struct RuntimeCodeLayout {
    pub machine: MachineId,
    pub entry: u64,
    pub regions: Vec<(u64, u64)>,
}

impl crate::RetainedNativeArtifact {
    /// Read linked descriptors from the completed image for machines in this
    /// root. Private object machine indexes belong to their own namespaces.
    pub fn inspect_root_code_layouts(&self) -> Result<Vec<RuntimeCodeLayout>, String> {
        let artifact = self.psi_artifact();
        let descriptions = self
            .inspect_native_code_layouts()
            .map_err(|error| error.to_string())?;
        let output = self.image().output();
        let sections = RuntimeImageSections {
            text_address: output.final_image_layout.text_address,
            text: &output.final_text_bytes,
            data_address: output.final_image_layout.data_address,
            data: &output.final_data_bytes,
        };
        let mut machines = Vec::with_capacity(descriptions.len());
        let mut offsets = Vec::with_capacity(descriptions.len());
        descriptions
            .iter()
            .filter(|row| belongs_to_root(row, artifact.view().identity()))
            .map(|row| {
                if artifact.view().module().machine(row.machine).is_none()
                    || !insert_unique_sorted(&mut machines, row.machine)
                    || !insert_unique_sorted(&mut offsets, row.data_section_offset)
                {
                    return Err(
                        "native layout descriptor has no unique root machine and placement".into(),
                    );
                }
                sections
                    .read_attributed_descriptor(row)
                    .map_err(str::to_owned)
            })
            .collect()
    }
}

fn insert_unique_sorted<T: Ord>(values: &mut Vec<T>, value: T) -> bool {
    if values.last().is_none_or(|last| *last < value) {
        values.push(value);
        return true;
    }
    match values.binary_search(&value) {
        Ok(_) => false,
        Err(index) => {
            values.insert(index, value);
            true
        }
    }
}

fn belongs_to_root(
    row: &image_emission::LinkedNativeCodeLayout,
    root: terminal_psi::TerminalPsiIdentity,
) -> bool {
    row.private_function.is_none() && row.terminal_psi == root
}

impl RuntimeImageSections<'_> {
    fn read_attributed_descriptor(
        &self,
        row: &image_emission::LinkedNativeCodeLayout,
    ) -> Result<RuntimeCodeLayout, &'static str> {
        let decoded = self.read_descriptor(row.machine, row.data_section_offset)?;
        if decoded.entry != row.entry
            || !decoded
                .regions
                .iter()
                .copied()
                .eq(row.regions.iter().map(|r| (r.base, r.length)))
        {
            return Err(
                "completed descriptor differs from its machine's placed instruction attribution",
            );
        }
        Ok(decoded)
    }

    fn read_descriptor(
        &self,
        machine: MachineId,
        offset: usize,
    ) -> Result<RuntimeCodeLayout, &'static str> {
        const INVALID: &str = "completed image has a malformed native layout descriptor";
        fn word(bytes: &mut &[u8]) -> Option<u64> {
            let (value, remaining) = bytes.split_first_chunk::<8>()?;
            *bytes = remaining;
            Some(u64::from_le_bytes(*value))
        }
        if !offset.is_multiple_of(8) {
            return Err(INVALID);
        }
        let mut data = self.data.get(offset..).ok_or(INVALID)?;
        let text_end = self
            .text_address
            .checked_add(u64::try_from(self.text.len()).map_err(|_| INVALID)?)
            .ok_or(INVALID)?;
        let entry = word(&mut data).ok_or(INVALID)?;
        let region_address = word(&mut data).ok_or(INVALID)?;
        let count = usize::try_from(word(&mut data).ok_or(INVALID)?).map_err(|_| INVALID)?;
        let expected_address = self
            .data_address
            .checked_add(u64::try_from(offset).map_err(|_| INVALID)?)
            .and_then(|base| base.checked_add(24))
            .ok_or(INVALID)?;
        if region_address != expected_address
            || entry == 0
            || !(self.text_address..text_end).contains(&entry)
        {
            return Err(INVALID);
        }
        let mut data = data
            .get(..count.checked_mul(16).ok_or(INVALID)?)
            .ok_or(INVALID)?;
        let mut regions = Vec::with_capacity(count);
        let mut previous_end = None;
        let mut includes_entry = false;
        while !data.is_empty() {
            let base = word(&mut data).ok_or(INVALID)?;
            let length = word(&mut data).ok_or(INVALID)?;
            let end = base.checked_add(length).ok_or(INVALID)?;
            if length == 0
                || base == 0
                || base < self.text_address
                || end > text_end
                || previous_end.is_some_and(|previous| base <= previous)
            {
                return Err(INVALID);
            }
            previous_end = Some(end);
            includes_entry |= (base..end).contains(&entry);
            regions.push((base, length));
        }
        if !includes_entry {
            return Err(INVALID);
        }
        Ok(RuntimeCodeLayout {
            machine,
            entry,
            regions,
        })
    }
}

#[cfg(test)]
mod tests;
