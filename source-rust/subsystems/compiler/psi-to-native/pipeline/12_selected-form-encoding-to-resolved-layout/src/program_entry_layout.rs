//! Resolve the layout of each declared entry field before the object assigns its relocation.
use crate::{EncodedForm, sealed::EncodedFormSealed};
use diagnostics::Diagnostic;
use encoded_body::entries::{EncodedHostedProgramEntry, EncodedPhysicalEntry};
use machine_code::hosted_entry::{EntryFixupKind, EntrySymbol};
use resolved_layout::entries::{ResolvedHostedProgram, ResolvedPhysicalProgram};
use resolved_layout_issuer::RESOLVER;
use target::Architecture;

impl<Context> EncodedFormSealed for EncodedHostedProgramEntry<Context> {
    type Resolved = ResolvedHostedProgram<Context>;
    type Error = Diagnostic;

    fn resolve_encoded(self) -> Result<Self::Resolved, Self::Error> {
        resolve_hosted_program(self)
    }
}
impl<Context> EncodedForm for EncodedHostedProgramEntry<Context> {}

impl<Context> EncodedFormSealed for EncodedPhysicalEntry<Context> {
    type Resolved = ResolvedPhysicalProgram<Context>;
    type Error = Diagnostic;

    fn resolve_encoded(self) -> Result<Self::Resolved, Self::Error> {
        resolve_physical_program(self)
    }
}
impl<Context> EncodedForm for EncodedPhysicalEntry<Context> {}

fn resolve_hosted_program<Context>(
    encoded: EncodedHostedProgramEntry<Context>,
) -> Result<ResolvedHostedProgram<Context>, Diagnostic> {
    let (context, entry, imports) = encoded.into_parts();
    let invalid = || {
        Diagnostic::error("hosted entry has a misaligned, overlapping or unresolved fixup field")
            .with_refusal_kind(diagnostics::NativeRefusalKind::EntryPlanningFailed)
    };
    let mut previous_end = 0;
    for fixup in &entry.fixups {
        let end = fixup.offset.checked_add(4).ok_or_else(invalid)?;
        let field: [u8; 4] = entry
            .bytes
            .get(fixup.offset..end)
            .and_then(|bytes| bytes.try_into().ok())
            .ok_or_else(invalid)?;
        let word = u32::from_le_bytes(field);
        let admissible = match (entry.target.architecture, fixup.kind) {
            (Architecture::X86_64, EntryFixupKind::X86Relative32) => word == 0,
            (Architecture::Aarch64, kind) if fixup.offset.is_multiple_of(4) => match kind {
                EntryFixupKind::Aarch64Branch26 => word == 0x9400_0000,
                EntryFixupKind::Aarch64Page21 => word & !31 == 0x9000_0000,
                EntryFixupKind::Aarch64PageOffset12 => word & !1023 == 0x9100_0000,
                EntryFixupKind::X86Relative32 => false,
            },
            _ => false,
        };
        if !admissible
            || previous_end > fixup.offset
            || matches!(fixup.destination, EntrySymbol::Import(index) if index >= entry.imports.len())
        {
            return Err(invalid());
        }
        previous_end = end;
    }
    Ok(ResolvedHostedProgram::from_resolution(
        RESOLVER, context, entry, imports,
    ))
}

fn resolve_physical_program<Context>(
    encoded: EncodedPhysicalEntry<Context>,
) -> Result<ResolvedPhysicalProgram<Context>, Diagnostic> {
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
    let bridge = crate::entry_layout::resolve_native_entry_bridge(bridge).map_err(|error| {
        Diagnostic::error(error.to_string())
            .with_refusal_kind(diagnostics::NativeRefusalKind::EntryPlanningFailed)
    })?;
    Ok(ResolvedPhysicalProgram::from_resolution(
        RESOLVER, context, bridge, switch,
    ))
}
