// We validate and publish object-relative relocation fields for
// `EncodedHostedProgramEntry` (`HostedProgramObject`) and
// `EncodedPhysicalEntry` (`PhysicalProgramObject`) via `EncodedForm`.
//
// For hosted entries (`publish_hosted_program`), we verify every fixup is
// sorted, non-overlapping, in-bounds, and carries its expected zeroed
// placeholder word (`0` for x86-64 `rel32`; `0x9400_0000` for AArch64 `bl`,
// `0x9000_0000` masked for `adrp`, and `0x9100_0000` masked for `add` imm12).
// For physical entries (`publish_physical_program`), we validate the
// stack-switch bridge and its non-overlapping zeroed 4-byte fixups, then
// resolve the entry bridge's call field via `entry_layout::resolve_native_entry_bridge`.
use crate::bridge_object::bridge_from_call_field;
use crate::{EncodedForm, RelocationKind, sealed::EncodedFormSealed};
use diagnostics::Diagnostic;
use encoded_body::entries::{EncodedHostedProgramEntry, EncodedPhysicalEntry};
use machine_code::hosted_entry::{EntryFixupKind, EntrySymbol};
use published_object::issuer::OBJECT_PUBLISHER;
use published_object::{HostedProgramObject, PhysicalProgramObject};
use target::Architecture;

impl<Context> EncodedFormSealed for EncodedHostedProgramEntry<Context> {
    type Published = HostedProgramObject<Context>;
    type Error = Diagnostic;

    fn publish_encoded(self) -> Result<Self::Published, Self::Error> {
        publish_hosted_program(self)
    }
}
impl<Context> EncodedForm for EncodedHostedProgramEntry<Context> {}

impl<Context> EncodedFormSealed for EncodedPhysicalEntry<Context> {
    type Published = PhysicalProgramObject<Context>;
    type Error = Diagnostic;

    fn publish_encoded(self) -> Result<Self::Published, Self::Error> {
        publish_physical_program(self)
    }
}
impl<Context> EncodedForm for EncodedPhysicalEntry<Context> {}

fn publish_hosted_program<Context>(
    encoded: EncodedHostedProgramEntry<Context>,
) -> Result<HostedProgramObject<Context>, Diagnostic> {
    let (context, entry, imports) = encoded.into_parts();
    let invalid = || {
        Diagnostic::error("hosted entry has a misaligned, overlapping or unresolved fixup field")
            .with_refusal_kind(diagnostics::NativeRefusalKind::EntryPlanningFailed)
    };
    let mut relocations = Vec::with_capacity(entry.fixups.len());
    let mut previous_end = 0;
    for fixup in &entry.fixups {
        if previous_end > fixup.offset
            || matches!(fixup.destination, EntrySymbol::Import(index) if index >= entry.imports.len())
        {
            return Err(invalid());
        }
        let end = fixup.offset.checked_add(4).ok_or_else(invalid)?;
        let field: [u8; 4] = entry
            .bytes
            .get(fixup.offset..end)
            .and_then(|bytes| bytes.try_into().ok())
            .ok_or_else(invalid)?;
        let word = u32::from_le_bytes(field);
        let (admissible, relocation_kind) = match (entry.target.architecture, fixup.kind) {
            (Architecture::X86_64, EntryFixupKind::X86Relative32) => {
                (word == 0, RelocationKind::X86_64Relative32)
            }
            (Architecture::Aarch64, kind) if (fixup.offset & 3) == 0 => match kind {
                EntryFixupKind::Aarch64Branch26 => {
                    (word == 0x9400_0000, RelocationKind::Aarch64Branch26)
                }
                EntryFixupKind::Aarch64Page21 => {
                    (word & !31 == 0x9000_0000, RelocationKind::Aarch64Page21)
                }
                EntryFixupKind::Aarch64PageOffset12 => (
                    word & !1023 == 0x9100_0000,
                    RelocationKind::Aarch64PageOffset12,
                ),
                EntryFixupKind::X86Relative32 => (false, RelocationKind::X86_64Relative32),
            },
            _ => (false, RelocationKind::X86_64Relative32),
        };
        if !admissible {
            return Err(invalid());
        }
        relocations.push(relocation_kind);
        previous_end = end;
    }
    Ok(HostedProgramObject::issue(
        OBJECT_PUBLISHER,
        context,
        entry,
        imports,
        relocations,
    ))
}

fn publish_physical_program<Context>(
    encoded: EncodedPhysicalEntry<Context>,
) -> Result<PhysicalProgramObject<Context>, Diagnostic> {
    let (context, bridge, switch) = encoded.into_parts();
    switch.validate_bridge(&bridge)?;
    let mut previous_end = 0;
    for (_, fixup) in switch.fixups.iter() {
        let end = fixup.field.checked_add(4).ok_or_else(|| {
            Diagnostic::error("physical stack switch fixup overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::EntryPlanningFailed)
        })?;
        if fixup.field < previous_end || switch.bytes.get(fixup.field..end) != Some(&[0; 4]) {
            return Err(Diagnostic::error(
                "physical stack switch fixup is outside the unresolved instruction field",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::EntryPlanningFailed));
        }
        previous_end = end;
    }
    let (bridge_code, call) =
        crate::entry_layout::resolve_native_entry_bridge(bridge).map_err(|error| {
            Diagnostic::error(error.to_string())
                .with_refusal_kind(diagnostics::NativeRefusalKind::EntryPlanningFailed)
        })?;
    Ok(PhysicalProgramObject::issue(
        OBJECT_PUBLISHER,
        context,
        bridge_from_call_field(bridge_code, call),
        switch,
    ))
}
