// We encode the x86-64 Windows internet auxiliary exports (`inet_makeaddr` and
// `inet_lnaof`) from settled `AdapterOperation` steps and patch their `rel8` label branches.
use super::adapters::encode_operation;
use physical_recipes::windows_internet::{
    Condition, PlannedAuxiliaryExport, Step, WindowsInternetProgram,
};
use target::Architecture;
fn encode(
    program: PlannedAuxiliaryExport,
) -> Result<machine_code::EncodedAuxiliaryExport, &'static str> {
    let (steps, effects) = program.into_parts();
    let model = isa_x86_64::validated_x86_64_physical_register_model();
    let mut bytes = Vec::with_capacity(steps.len() * 6);
    let mut labels = [None; 4];
    let mut inline_fixups = [(0usize, 0usize); 8];
    let mut inline_fixup_count = 0usize;
    let mut overflow_fixups = Vec::new();
    for step in steps {
        match step {
            Step::Instruction(operation) => {
                encode_operation(Architecture::X86_64, model, &operation, &mut bytes)
                    .map_err(|_| "helper instruction encoding failed")?
            }
            Step::Label(label) => {
                let slot = labels.get_mut(label).ok_or("helper label outside roster")?;
                if slot.replace(bytes.len()).is_some() {
                    return Err("duplicate helper label");
                }
            }
            Step::Branch { condition, target } => {
                bytes.push(match condition {
                    Some(Condition::UnsignedGreaterOrEqual) => 0x73,
                    Some(Condition::NotEqual) => 0x75,
                    None => 0xeb,
                });
                let fixup = (bytes.len(), target);
                if inline_fixup_count < inline_fixups.len() {
                    inline_fixups[inline_fixup_count] = fixup;
                    inline_fixup_count += 1;
                } else {
                    overflow_fixups.push(fixup);
                }
                bytes.push(0);
            }
        }
    }
    for &(field, label) in inline_fixups[..inline_fixup_count]
        .iter()
        .chain(overflow_fixups.iter())
    {
        let target = labels
            .get(label)
            .copied()
            .flatten()
            .ok_or("missing helper label")?;
        let displacement = i8::try_from(target as i64 - (field + 1) as i64)
            .map_err(|_| "helper branch exceeds its selected encoding")?;
        bytes[field] = displacement as u8;
    }
    Ok(machine_code::EncodedAuxiliaryExport { bytes, effects })
}
pub fn encode_windows_internet_provider<Origin>(
    program: WindowsInternetProgram<Origin>,
) -> Result<machine_code::WindowsInternetProviderCode, &'static str> {
    let (make_address, local_address) = program.into_exports();
    Ok(machine_code::WindowsInternetProviderCode {
        make_address: encode(make_address)?,
        local_address: encode(local_address)?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    mod fixtures {
        include!("../../../../../../../../tests/fixtures/windows-internet-provider/exports.rs");
    }
    #[test]
    fn internet_export_bytes_and_effects_match_the_published_exports() {
        let encoded = encode_windows_internet_provider(
            entry_planning::test_support::windows_internet::plan_windows_internet_provider(),
        )
        .unwrap();
        for (body, expected) in [
            (&encoded.make_address, fixtures::INET_MAKEADDR),
            (&encoded.local_address, fixtures::INET_LNAOF),
        ] {
            assert_eq!(body.bytes, expected);
            let decoded = isa_x86_64::decode_x86_64_generated_entry(&body.bytes, None).unwrap();
            assert_eq!(body.effects, decoded.effects);
        }
    }
}
